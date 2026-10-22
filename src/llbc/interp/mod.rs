use core::prelude::v1;
use std::{collections::HashMap, ops::Deref};

use crate::llbc::{
    interp::places::Mode,
    operands::{AssRVal, Operand},
    state::{Func, Loan, State, Value},
    statements::{FnName, Statement},
    util::Rec,
};

pub mod holes;
pub mod loans;
pub mod operators;
pub mod places;
pub mod reorg;

pub struct Interp {
    pub funcs: HashMap<FnName, Func>,
    pub state: State,
    pub loop_fuel: u32,
}

#[derive(Debug)]
pub enum ExecResult {
    Ok,
    Return,
    Panic,
    Break(u32),
    Continue(u32),
}

impl Value {
    /// Evaluates the `copy` function from the paper.
    /// Removes shared loans, copies first-order values, raises an error when called on anything else.
    pub fn copy(&self) -> Rec<Self> {
        Rec::new(match self {
            Value::Unit => Value::Unit,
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

    pub fn strip_one_loan(me: Rec<Self>) -> Rec<Self> {
        match *me {
            Value::LoanShr(_, ref v) => v.clone(),
            _ => me,
        }
    }

    pub fn can_take_mut_bor(&self) -> bool {
        match self {
            Value::Bottom | Value::LoanMut(_) | Value::LoanShr(_, _) | Value::BorrowRes(_) => false,
            Value::Unit | Value::True | Value::False | Value::Int(_) | Value::BorrowShr(_) => true,
            Value::Left(v) | Value::Right(v) | Value::BorrowMut(_, v) => v.can_take_mut_bor(),
            Value::Pair(v1, v2) => v1.can_take_mut_bor() && v2.can_take_mut_bor(),
        }
    }

    pub fn can_end_mut_bor(&self) -> bool {
        match self {
            Value::LoanMut(_) | Value::LoanShr(_, _) | Value::BorrowRes(_) => false,
            Value::Unit
            | Value::Bottom
            | Value::True
            | Value::False
            | Value::Int(_)
            | Value::BorrowShr(_) => true,
            Value::Left(v) | Value::Right(v) | Value::BorrowMut(_, v) => v.can_end_mut_bor(),
            Value::Pair(v1, v2) => v1.can_end_mut_bor() && v2.can_end_mut_bor(),
        }
    }

    pub fn can_take_imm_bor(&self) -> bool {
        match self {
            Value::Bottom | Value::LoanMut(_) | Value::BorrowRes(_) => false,
            Value::Unit | Value::True | Value::False | Value::Int(_) | Value::BorrowShr(_) => true,
            Value::Left(v) | Value::Right(v) | Value::BorrowMut(_, v) | Value::LoanShr(_, v) => {
                v.can_take_imm_bor()
            }
            Value::Pair(v1, v2) => v1.can_take_imm_bor() && v2.can_take_imm_bor(),
        }
    }

    // FIXME: This only checks the top-level constructor and misses outer loans nested inside
    // `Value::Left`, `Value::Right`, or `Value::Pair` (allowing `Assign` to overwrite a tuple/sum
    // whose field is currently borrowed). It should recurse through `Left`, `Right`, and `Pair`
    // while stopping at `BorrowMut`, matching `Val.hasOuterLoan` in `lean-dev/LeanDev/LLBC/Syntax.lean`.
    pub fn has_outer_loan(&self) -> bool {
        match self {
            Value::LoanMut(_) | Value::LoanShr(_, _) => true,
            Value::Left(v) | Value::Right(v) => v.has_outer_loan(),
            Value::Pair(v1, v2) => v1.has_outer_loan() || v2.has_outer_loan(),
            _ => false,
        }
    }
}

impl State {
    pub fn eval_ass_rval(&mut self, rv: &AssRVal) -> Rec<Value> {
        match rv {
            AssRVal::Operand(op) => self.eval_op(op),
            AssRVal::MutBor(place) => {
                let ohole = self.place_to_omegahole(place, Mode::Mut);
                let v = ohole.lookup(self);
                assert!(v.can_take_mut_bor());
                let new_loan = Loan::new_loan();
                ohole.update(self, Rec::new(Value::LoanMut(new_loan)));
                Rec::new(Value::BorrowMut(new_loan, v))
            }
            AssRVal::ShrBor(place) => {
                let ohole = self.place_to_omegahole(place, Mode::Imm);
                let v = ohole.lookup(self);
                assert!(v.can_take_imm_bor(), "{v:?} can not take imm bor");
                let (v_new, l_new) = match *v {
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
                let ohole = self.place_to_omegahole(place, Mode::Mut);
                let v = ohole.lookup(self);
                assert!(v.can_take_imm_bor());
                let (v_new, l_new) = match *v {
                    Value::LoanShr(l, _) => (v, l),
                    _ => {
                        let l_new = Loan::new_loan();
                        (Rec::new(Value::LoanShr(l_new, v)), l_new)
                    }
                };
                ohole.update(self, v_new);
                Rec::new(Value::BorrowRes(l_new))
            }
            AssRVal::UnOp(op, sub) => op.eval(Self::eval_op(self, sub).deref()),
            AssRVal::BinOp(sub1, op, sub2) => {
                op.eval(Self::eval_op(self, sub1).deref(), Self::eval_op(self, sub2).deref())
            }
        }
    }

    fn eval_op(&mut self, op: &Operand) -> Rec<Value> {
        Rec::new(match op {
            Operand::Move(place) => {
                let ohole = self.place_to_omegahole(place, Mode::Mov);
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
            Operand::UnitV => Value::Unit,
            Operand::Pair(op1, op2) => Value::Pair(self.eval_op(op1), self.eval_op(op2)),
        })
    }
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
                // v will never be a loan value since eval_op does not return these.
                let truthiness = match *v {
                    Value::True => true,
                    Value::False => false,
                    _ => unreachable!(),
                };
                self.exec_stmt(if truthiness { s1 } else { s2 })
            }
            Statement::Match(place, s1, s2) => {
                let v = self.state.read(place, Mode::Imm);
                let truthiness = match *Value::strip_one_loan(v) {
                    Value::Left(_) => true,
                    Value::Right(_) => false,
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
                let vphole = self.state.place_to_omegahole(place, Mode::Mut);
                let vp = vphole.lookup(&self.state);
                assert!(!vp.has_outer_loan());
                vphole.update(&mut self.state, v);
                let fresh = self.state.fresh_unnamed();
                self.state.env.insert(fresh, vp);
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
                        self.loop_fuel = self.loop_fuel.checked_sub(1).unwrap();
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
