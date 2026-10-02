use std::{assert_matches, clone, collections::HashMap, ops::Deref};

use crate::llbc::{
    operands::{AssRVal, Operand, Path, Place},
    reorg::{OmegaHole, Reorg, ValueHole},
    state::{Func, Loan, State, Value},
    statements::{FnName, Statement},
    util::Rec,
    variables::Var,
};

use super::{operands::Field, state::EnvVar};

pub struct Interp {
    pub funcs: HashMap<FnName, Func>,
    pub state: State,
    pub loop_fuel: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LoanHaver {
    LoanShr,
    LoanMut,
    BorrowMut,
    BorrowShrRes,
    Any
}

impl Value {
    fn find_loan(&self, loan: Loan, in_what: LoanHaver) -> Option<Rec<ValueHole>> {
        match self {
            Value::LoanShr(lid, _) if loan == *lid && in_what == LoanHaver::LoanShr => {
                Some(Rec::new(ValueHole::Base))
            }
            Value::LoanMut(lid) if loan == *lid && in_what == LoanHaver::LoanMut => {
                Some(Rec::new(ValueHole::Base))
            }
            Value::BorrowMut(lid, _) if loan == *lid && in_what == LoanHaver::BorrowMut => {
                Some(Rec::new(ValueHole::Base))
            }
            Value::BorrowShr(lid) | Value::BorrowRes(lid) if loan == *lid && in_what == LoanHaver::BorrowShrRes => {
                Some(Rec::new(ValueHole::Base))
            }
            Value::BorrowShr(lid) | Value::BorrowRes(lid) | Value::LoanShr(lid, _) | Value::BorrowMut(lid, _) | Value::LoanMut(lid) if loan == *lid && in_what == LoanHaver::Any => {
                Some(Rec::new(ValueHole::Base))
            }

            Value::True
            | Value::False
            | Value::Int(_)
            | Value::Bottom
            | Value::LoanMut(_)
            | Value::BorrowShr(_)
            | Value::BorrowRes(_) => None,
            Value::Left(v) => v
                .find_loan(loan, in_what)
                .map(|x| Rec::new(ValueHole::Left(x))),
            Value::Right(v) => v
                .find_loan(loan, in_what)
                .map(|x| Rec::new(ValueHole::Right(x))),
            Value::BorrowMut(_, v) => v
                .find_loan(loan, in_what)
                .map(|x| Rec::new(ValueHole::BorrowMut(x))),
            Value::LoanShr(_, v) => v
                .find_loan(loan, in_what)
                .map(|x| Rec::new(ValueHole::LoanShr(x))),
            Value::Pair(v1, v2) => v1
                .find_loan(loan, in_what)
                .map(|x| Rec::new(ValueHole::First(x)))
                .or_else(|| {
                    v2.find_loan(loan, in_what)
                        .map(|x| Rec::new(ValueHole::Second(x)))
                }),
        }
    }
}

impl State {
    pub fn find_loan(&self, loan: Loan, in_what: LoanHaver) -> Option<OmegaHole> {
        for (&base, v) in self.env.iter() {
            if let Some(vh) = v.find_loan(loan, in_what) {
                return Some(OmegaHole { base, vh });
            } else {
                continue;
            }
        }
        None
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Mode {
    Imm,
    Mut,
    Mov,
}

impl Value {
    /// Evaluates the `copy` function from the paper.
    /// Removes shared loans, copies first-order values, raises an error when called on anything else.
    pub fn copy(&self) -> Rec<Self> {
        Rec::new(match self {
            Value::True => Value::True,
            Value::False => Value::False,
            Value::Int(x) => Value::Int(*x),
            Value::Left(v) => Value::Left(v.copy()),
            Value::Right(v) => Value::Right(v.copy()),
            Value::Pair(v1, v2) => Value::Pair(v1.copy(), v2.copy()),
            Value::Bottom => unreachable!(),
            Value::LoanMut(_) => unreachable!(),
            Value::BorrowMut(_, _) => unreachable!(),
            Value::LoanShr(_l, v) => return v.copy(),
            Value::BorrowShr(l) => Value::BorrowShr(*l),
            Value::BorrowRes(_) => unreachable!(),
        })
    }

    pub fn can_take_mut_bor(&self) -> bool {
        match self {
            Value::Bottom | Value::LoanMut(_) | Value::LoanShr(_, _) | Value::BorrowRes(_) => false,
            Value::True | Value::False | Value::Int(_) | Value::BorrowShr(_) => true,
            Value::Left(v) | Value::Right(v) | Value::BorrowMut(_, v) => v.can_take_mut_bor(),
            Value::Pair(v1, v2) => v1.can_take_mut_bor() && v2.can_take_mut_bor(),
        }
    }

    pub fn can_end_mut_bor(&self) -> bool {
        match self {
            Value::LoanMut(_) | Value::LoanShr(_, _) | Value::BorrowRes(_) => false,
            Value::Bottom | Value::True | Value::False | Value::Int(_) | Value::BorrowShr(_) => {
                true
            }
            Value::Left(v) | Value::Right(v) | Value::BorrowMut(_, v) => v.can_take_mut_bor(),
            Value::Pair(v1, v2) => v1.can_take_mut_bor() && v2.can_take_mut_bor(),
        }
    }

    pub fn can_take_imm_bor(&self) -> bool {
        match self {
            Value::Bottom | Value::LoanMut(_) | Value::BorrowRes(_) => false,
            Value::True | Value::False | Value::Int(_) | Value::BorrowShr(_) => true,
            Value::Left(v) | Value::Right(v) | Value::BorrowMut(_, v) | Value::LoanShr(_, v) => {
                v.can_take_mut_bor()
            }
            Value::Pair(v1, v2) => v1.can_take_mut_bor() && v2.can_take_mut_bor(),
        }
    }

    pub fn has_outer_loan(&self) -> bool {
        match self {
            Value::LoanMut(_) => true,
            Value::LoanShr(_, _) => true,
            _ => false,
        }
    }
}

impl State {
    pub fn eval_ass_rval(&mut self, rv: &AssRVal) -> Rec<Value> {
        match rv {
            AssRVal::Operand(op) => self.eval_op(op),
            AssRVal::MutBor(place) => {
                let v = self.read(place, Mode::Mut);
                assert!(v.can_take_mut_bor());
                let new_loan = Loan::new_loan();
                self.assign(place, Rec::new(Value::LoanMut(new_loan)), Mode::Mut);
                Rec::new(Value::BorrowMut(new_loan, v))
            }
            AssRVal::ShrBor(place) => {
                let (loano, v) = self.read_loan_aware(place, Mode::Imm);
                assert!(v.can_take_imm_bor());
                let (v_new, l_new) = match *v {
                    _ if loano.is_some() => (v, loano.unwrap()),
                    Value::LoanShr(l, _) => (v, l),
                    _ => {
                        let l_new = Loan::new_loan();
                        (Rec::new(Value::LoanShr(l_new, v)), l_new)
                    }
                };
                self.assign(place, v_new, Mode::Imm);
                Rec::new(Value::BorrowShr(l_new))
            }
            AssRVal::ResBor(place) => {
                let (loano, v) = self.read_loan_aware(place, Mode::Mut);
                assert!(v.can_take_imm_bor());
                let (v_new, l_new) = match *v {
                    _ if loano.is_some() => (v, loano.unwrap()),
                    Value::LoanShr(l, _) => (v, l),
                    _ => {
                        let l_new = Loan::new_loan();
                        (Rec::new(Value::LoanShr(l_new, v)), l_new)
                    }
                };
                self.assign(place, v_new, Mode::Mut);
                Rec::new(Value::BorrowRes(l_new))
            }
            AssRVal::UnOp(un_op, rec) => todo!(),
            AssRVal::BinOp(rec, bin_op, rec1) => todo!(),
        }
    }

    fn eval_op(&mut self, op: &Operand) -> Rec<Value> {
        Rec::new(match op {
            Operand::Move(place) => {
                let v = self.read(place, Mode::Mut);
                assert!(v.can_take_mut_bor());
                self.assign(place, Rec::new(Value::Bottom), Mode::Mov);
                return v;
            }
            Operand::Copy(place) => {
                let v = self.read(place, Mode::Imm);
                let v_new = v.copy();
                return v_new;
            }
            Operand::True => Value::True,
            Operand::False => Value::False,
            Operand::Int(x) => Value::Int(*x),
            Operand::Left(op) => Value::Left(self.eval_op(op)),
            Operand::Right(op) => Value::Right(self.eval_op(op)),
            Operand::UnitV => todo!(),
            Operand::Pair(op1, op2) => Value::Pair(self.eval_op(op1), self.eval_op(op2)),
        })
    }

    fn read_inner(&self, path: &Path, mut v: Rec<Value>, k: Mode, xloan: Option<Loan>) -> (Option<Loan>, Rec<Value>) {
        if let Path::Base = path {
            return (xloan, v);
        };
        if let Mode::Imm = k {
            while let Value::LoanShr(_, ref vv) = *v {
                v = vv.clone();
            }
        }
        match path {
            Path::Base => unreachable!(), // handled above
            Path::Field(path, Field::Fst) => {
                let sv = match *v {
                    Value::Pair(ref v1, _) => v1.clone(),
                    _ => unreachable!(),
                };
                self.read_inner(path, sv, k, None)
            }
            Path::Field(path, Field::Snd) => {
                let sv = match *v {
                    Value::Pair(_, ref v2) => v2.clone(),
                    _ => unreachable!(),
                };
                self.read_inner(path, sv, k, None)
            }
            Path::Field(path, Field::Left) => {
                let sv = match *v {
                    Value::Left(ref vv) => vv.clone(),
                    _ => unreachable!(),
                };
                self.read_inner(path, sv, k, None)
            }
            Path::Field(path, Field::Right) => {
                let sv = match *v {
                    Value::Right(ref vv) => vv.clone(),
                    _ => unreachable!(),
                };
                self.read_inner(path, sv, k, None)
            }
            Path::Deref(path) => {
                let (ll, sv) = match *v {
                    Value::BorrowMut(_, ref vv) if matches!(k, Mode::Imm | Mode::Mut) => (None, vv.clone()),
                    Value::BorrowShr(l) if matches!(k, Mode::Imm) => {
                        let loan_hole = self.find_loan(l, LoanHaver::LoanShr).unwrap();
                        let content = loan_hole.lookup(self);
                        match *content {
                            Value::LoanShr(var, ref rec) if var == l => (Some(var), rec.clone()),
                            _ => unreachable!(),
                        }
                    }
                    _ => unreachable!(),
                };
                self.read_inner(path, sv, k, ll)
            }
        }
    }

    pub fn read_loan_aware(&self, place: &Place, mode: Mode) -> (Option<Loan>, Rec<Value>) {
        let v = self.env.get(&EnvVar::Var(place.var)).unwrap();
        self.read_inner(&place.path, v.clone(), mode, None)
    }

    pub fn read(&self, place: &Place, mode: Mode) -> Rec<Value> {
        self.read_loan_aware(place, mode).1
    }

    /// Returns the modified v_into
    fn assign_inner(
        &mut self,
        path: &Path,
        v_into: &Rec<Value>,
        v: Rec<Value>,
        k: Mode,
    ) -> Rec<Value> {
        if let Path::Base = path {
            return v;
        };
        if let Mode::Imm = k
            && let Value::LoanShr(l, ref v_into_i) = **v_into
        {
            let v_res_i = self.assign_inner(path, v_into_i, v, k);
            return Rec::new(Value::LoanShr(l, v_res_i));
        };

        Rec::new(match path {
            Path::Base => unreachable!(), // handled above
            Path::Field(path, Field::Fst) => match **v_into {
                Value::Pair(ref v1, ref v2) => {
                    Value::Pair(self.assign_inner(path, v1, v, k), v2.clone())
                }
                _ => unreachable!(),
            },
            Path::Field(path, Field::Snd) => match **v_into {
                Value::Pair(ref v1, ref v2) => {
                    Value::Pair(v1.clone(), self.assign_inner(path, v2, v, k))
                }
                _ => unreachable!(),
            },
            Path::Field(path, Field::Left) => match **v_into {
                Value::Left(ref vv) => Value::Left(self.assign_inner(path, vv, v, k)),
                _ => unreachable!(),
            },
            Path::Field(path, Field::Right) => match **v_into {
                Value::Right(ref vv) => Value::Right(self.assign_inner(path, vv, v, k)),
                _ => unreachable!(),
            },
            Path::Deref(path) => match **v_into {
                Value::BorrowShr(loan) if matches!(k, Mode::Imm) => {
                    let hole = self.find_loan(loan, LoanHaver::LoanShr).unwrap();
                    let content = hole.lookup(self);
                    let cv = match *content {
                        Value::LoanShr(var, ref rec) if var == loan => rec,
                        _ => unreachable!(),
                    };
                    let nv = self.assign_inner(path, cv, v, k);
                    let content_after = hole.lookup(self);
                    assert_matches!(*content_after, Value::LoanShr(var, ref _x) if var == loan && *_x == *cv);
                    hole.update(self, Rec::new(Value::LoanShr(loan, nv)));
                    Value::BorrowShr(loan)
                }
                Value::BorrowMut(loan, ref vv) if matches!(k, Mode::Imm | Mode::Mut) => {
                    Value::BorrowMut(loan, self.assign_inner(path, vv, v, k))
                }
                _ => unreachable!(),
            },
        })
    }

    pub fn assign(&mut self, place: &Place, value: Rec<Value>, mode: Mode) {
        let v = self.env.get(&EnvVar::Var(place.var)).unwrap().clone();
        //TODO what if v_new changed here?
        let new_v = self.assign_inner(&place.path, &v, value, mode);
        let v_maybe_changed = self.env.get_mut(&EnvVar::Var(place.var)).unwrap();
        assert_eq!(v, *v_maybe_changed);
        *v_maybe_changed = new_v;
    }
}

#[derive(Debug)]
pub enum ExecResult {
    Ok,
    Return,
    Panic,
    Break(u32),
    Continue(u32),
}

impl Interp {
    pub fn exec_stmt(&mut self, stmt: &Statement) -> ExecResult {
        match stmt {
            Statement::Skip => ExecResult::Ok,
            Statement::Seq(s1, s2) => {
                let res = self.exec_stmt(s1);
                if let ExecResult::Ok = res {
                    self.exec_stmt(s2)
                } else {
                    res
                }
            }
            Statement::If(op, s1, s2) => {
                let v = self.state.eval_op(op);
                let truthiness = match *v {
                    Value::True => true,
                    Value::False => false,
                    Value::LoanShr(_, ref v) => match **v {
                        Value::True => true,
                        Value::False => false,
                        _ => unreachable!(),
                    },
                    _ => unreachable!(),
                };
                self.exec_stmt(if truthiness { s1 } else { s2 })
            }
            Statement::Match(place, s1, s2) => {
                let v = self.state.read(place, Mode::Imm);
                let truthiness = match *v {
                    Value::Left(_) => true,
                    Value::Right(_) => false,
                    Value::LoanShr(_, ref v) => match **v {
                        Value::Left(_) => true,
                        Value::Right(_) => false,
                        _ => unreachable!(),
                    },
                    _ => unreachable!(),
                };
                self.exec_stmt(if truthiness { s1 } else { s2 })
            }
            Statement::Output(place) => {
                let v = self.state.read(place, Mode::Imm).copy();
                println!("Output: {v}");
                ExecResult::Ok
            }
            Statement::Assign(place, rv) => {
                let v = self.state.eval_ass_rval(rv);
                let vp = self.state.read(place, Mode::Mut);
                assert!(!vp.has_outer_loan());
                self.state.assign(place, v, Mode::Mut);
                self.state.env.insert(EnvVar::new_unnamed(), vp);
                ExecResult::Ok
            }
            Statement::Return => ExecResult::Return,
            Statement::Panic => ExecResult::Panic,
            Statement::Loop(s_inner) => {
                let sres = self.exec_stmt(s_inner);
                match sres {
                    ExecResult::Break(0) => ExecResult::Ok,
                    ExecResult::Break(n) => ExecResult::Break(n - 1),
                    ExecResult::Continue(0) => {
                        self.loop_fuel.checked_sub(1).unwrap();
                        self.exec_stmt(stmt)
                    }
                    ExecResult::Continue(n) => ExecResult::Continue(n - 1),
                    ExecResult::Panic => ExecResult::Panic,
                    ExecResult::Return => ExecResult::Return,
                    ExecResult::Ok => unreachable!(),
                }
            }
            Statement::Break(n) => ExecResult::Break(*n),
            Statement::Continue(n) => ExecResult::Continue(*n),
            Statement::Call(place, var, recs) => todo!(),
            Statement::Reorg(r) => {
                self.state.reorganize(r);
                ExecResult::Ok
            }
        }
    }
}
