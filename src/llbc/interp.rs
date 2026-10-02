use std::collections::HashMap;

use crate::llbc::{
    operands::{AssRVal, Operand, Path, Place},
    reorg::{OmegaHole, ValueHole},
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
    Any,
}

trait PeekMut<T> {
    fn peek_mut(self, f: impl FnOnce(&mut T)) -> Self;
}

impl<T> PeekMut<T> for Option<T> {
    fn peek_mut(mut self, f: impl FnOnce(&mut T)) -> Self {
        match &mut self {
            Some(x) => f(x),
            None => (),
        }
        self
    }
}

impl Value {
    fn find_loan_rev(&self, loan: Loan, in_what: LoanHaver) -> Option<Vec<ValueHole>> {
        match self {
            Value::LoanShr(lid, _) if loan == *lid && in_what == LoanHaver::LoanShr => Some(vec![]),
            Value::LoanMut(lid) if loan == *lid && in_what == LoanHaver::LoanMut => Some(vec![]),
            Value::BorrowMut(lid, _) if loan == *lid && in_what == LoanHaver::BorrowMut => {
                Some(vec![])
            }
            Value::BorrowShr(lid) | Value::BorrowRes(lid)
                if loan == *lid && in_what == LoanHaver::BorrowShrRes =>
            {
                Some(vec![])
            }
            Value::BorrowShr(lid)
            | Value::BorrowRes(lid)
            | Value::LoanShr(lid, _)
            | Value::BorrowMut(lid, _)
            | Value::LoanMut(lid)
                if loan == *lid && in_what == LoanHaver::Any =>
            {
                Some(vec![])
            }

            Value::True
            | Value::False
            | Value::Int(_)
            | Value::Bottom
            | Value::LoanMut(_)
            | Value::BorrowShr(_)
            | Value::BorrowRes(_) => None,
            Value::Left(v) => v
                .find_loan_rev(loan, in_what)
                .peek_mut(|x| x.push(ValueHole::Left)),
            Value::Right(v) => v
                .find_loan_rev(loan, in_what)
                .peek_mut(|x| x.push(ValueHole::Right)),
            Value::BorrowMut(_, v) => v
                .find_loan_rev(loan, in_what)
                .peek_mut(|x| x.push(ValueHole::BorrowMut)),
            Value::LoanShr(_, v) => v
                .find_loan_rev(loan, in_what)
                .peek_mut(|x| x.push(ValueHole::LoanShr)),
            Value::Pair(v1, v2) => v1
                .find_loan_rev(loan, in_what)
                .peek_mut(|x| x.push(ValueHole::First))
                .or_else(|| {
                    v2.find_loan_rev(loan, in_what)
                        .peek_mut(|x| x.push(ValueHole::Second))
                }),
        }
    }
}

impl State {
    pub fn find_loan(&self, loan: Loan, in_what: LoanHaver) -> Option<OmegaHole> {
        for (&base, v) in self.env.iter() {
            if let Some(mut vh) = v.find_loan_rev(loan, in_what) {
                vh.reverse();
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
                v.can_take_imm_bor()
            }
            Value::Pair(v1, v2) => v1.can_take_imm_bor() && v2.can_take_imm_bor(),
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
                let (_, ohole) = self.place_to_omegahole(place, Mode::Mut);
                let v = ohole.lookup(self);
                assert!(v.can_take_mut_bor());
                let new_loan = Loan::new_loan();
                ohole.update(self, Rec::new(Value::LoanMut(new_loan)));
                Rec::new(Value::BorrowMut(new_loan, v))
            }
            AssRVal::ShrBor(place) => {
                let (loano, ohole) = self.place_to_omegahole(place, Mode::Imm);
                let v = ohole.lookup(self);
                assert!(v.can_take_imm_bor(), "{v:?} can not take imm bor");
                let (v_new, l_new) = match *v {
                    _ if loano.is_some() => (v, loano.unwrap()),
                    Value::LoanShr(l, _) => (v, l),
                    _ => {
                        let l_new = Loan::new_loan();
                        (Rec::new(Value::LoanShr(l_new, v)), l_new)
                    }
                };
                ohole.update(self, v_new);
                Rec::new(Value::BorrowShr(l_new))
            }
            AssRVal::ResBor(place) => {
                let (loano, ohole) = self.place_to_omegahole(place, Mode::Mut);
                let v = ohole.lookup(self);
                assert!(v.can_take_imm_bor());
                let (v_new, l_new) = match *v {
                    _ if loano.is_some() => (v, loano.unwrap()),
                    Value::LoanShr(l, _) => (v, l),
                    _ => {
                        let l_new = Loan::new_loan();
                        (Rec::new(Value::LoanShr(l_new, v)), l_new)
                    }
                };
                ohole.update(self, v_new);
                Rec::new(Value::BorrowRes(l_new))
            }
            AssRVal::UnOp(_un_op, _rec) => todo!(),
            AssRVal::BinOp(_rec, _bin_op, _rec1) => todo!(),
        }
    }

    fn eval_op(&mut self, op: &Operand) -> Rec<Value> {
        Rec::new(match op {
            Operand::Move(place) => {
                let (_, ohole) = self.place_to_omegahole(place, Mode::Mov);
                let v = ohole.lookup(self);
                assert!(v.can_take_mut_bor());
                ohole.update(self, Rec::new(Value::Bottom));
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

    fn path_to_omegahole(
        &self,
        base_place: Var,
        path: &Path,
        value_at_path: Rec<Value>,
        k: Mode,
    ) -> (Option<Loan>, OmegaHole, Rec<Value>) {
        if let Path::Base = path {
            return (
                None,
                OmegaHole {
                    base: EnvVar::Var(base_place),
                    vh: vec![],
                },
                value_at_path,
            );
        };
        let (ofield, rpath) = match path {
            Path::Base => unreachable!(),
            Path::Deref(rec) => (None, rec),
            Path::Field(rec, field) => (Some(*field), rec),
        };
        let (_, mut ohole, mut val_now) =
            self.path_to_omegahole(base_place, rpath, value_at_path, k);
        let xloan;
        if let Mode::Imm = k {
            while let Value::LoanShr(_, ref v2) = *val_now {
                val_now = v2.clone();
                ohole.vh.push(ValueHole::LoanShr);
            }
        }
        let v = val_now;
        match ofield {
            Some(Field::Fst) => {
                val_now = match *v {
                    Value::Pair(ref v1, _) => v1.clone(),
                    _ => unreachable!(),
                };
                xloan = None;
                ohole.vh.push(ValueHole::First);
            }
            Some(Field::Snd) => {
                val_now = match *v {
                    Value::Pair(_, ref v2) => v2.clone(),
                    _ => unreachable!(),
                };
                xloan = None;
                ohole.vh.push(ValueHole::Second);
            }
            Some(Field::Left) => {
                val_now = match *v {
                    Value::Left(ref vv) => vv.clone(),
                    _ => unreachable!(),
                };
                xloan = None;
                ohole.vh.push(ValueHole::Left);
            }
            Some(Field::Right) => {
                val_now = match *v {
                    Value::Right(ref vv) => vv.clone(),
                    _ => unreachable!(),
                };
                xloan = None;
                ohole.vh.push(ValueHole::Right);
            }
            None => {
                match *v {
                    Value::BorrowMut(_, ref vv) if matches!(k, Mode::Imm | Mode::Mut) => {
                        val_now = vv.clone();
                        xloan = None;
                        ohole.vh.push(ValueHole::BorrowMut);
                    }
                    Value::BorrowShr(l) if matches!(k, Mode::Imm) => {
                        let loan_hole = self.find_loan(l, LoanHaver::LoanShr).unwrap();
                        let content = loan_hole.lookup(self);
                        match *content {
                            Value::LoanShr(var, ref rec) if var == l => {
                                ohole = loan_hole;
                                ohole.vh.push(ValueHole::LoanShr);
                                xloan = Some(var);
                                val_now = rec.clone();
                            }
                            _ => unreachable!(),
                        }
                    }
                    _ => unreachable!("Deref({path:?}) for {v:?}"),
                };
            }
        }

        (xloan, ohole, val_now)
    }

    pub fn place_to_omegahole(&self, place: &Place, mode: Mode) -> (Option<Loan>, OmegaHole) {
        let v = self.env.get(&EnvVar::Var(place.var)).unwrap();
        let (xloan, ohole, _) = self.path_to_omegahole(place.var, &*place.path, v.clone(), mode);
        (xloan, ohole)
    }

    pub fn read_loan_aware(&self, place: &Place, mode: Mode) -> (Option<Loan>, Rec<Value>) {
        let v = self.env.get(&EnvVar::Var(place.var)).unwrap();
        let (xloan, ohole, vv) = self.path_to_omegahole(place.var, &*place.path, v.clone(), mode);
        let v = ohole.lookup(self);
        assert_eq!(v, vv);
        (xloan, vv)
    }

    pub fn read(&self, place: &Place, mode: Mode) -> Rec<Value> {
        self.read_loan_aware(place, mode).1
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
                let (_, vphole) = self.state.place_to_omegahole(place, Mode::Mut);
                let vp = vphole.lookup(&self.state);
                assert!(!vp.has_outer_loan());
                vphole.update(&mut self.state, v);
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
            Statement::Call(_place, _var, _recs) => todo!(),
            Statement::Reorg(r) => {
                self.state.reorganize(r);
                ExecResult::Ok
            }
        }
    }
}
