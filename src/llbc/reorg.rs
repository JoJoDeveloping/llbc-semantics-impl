use std::{assert_matches, ops::Deref};

use crate::llbc::{
    interp::LoanHaver,
    operands::Place,
    state::{EnvVar, Loan, State, Value},
    util::Rec,
};

pub enum Reorg {
    EndMut(OmegaHole),
    EndSharedBorrowAt(OmegaHole),
    EndSharedLoan(OmegaHole),
    ActivateReservedLoan(OmegaHole),
    Seq(Rec<Reorg>, Rec<Reorg>),
    Nop,
}

impl State {
    pub fn reorganize(&mut self, reorg: &Reorg) {
        match reorg {
            Reorg::EndMut(place) => {
                let loan = match *place.lookup(self) {
                    Value::LoanMut(var) => var,
                    Value::BorrowMut(var, _) => var,
                    _ => unreachable!(),
                };
                // println!("Reorganizing loan {loan:?} in state {self}");
                let borrow_hole = self.find_loan(loan, LoanHaver::BorrowMut).unwrap();
                let loan_hole = self.find_loan(loan, LoanHaver::LoanMut).unwrap();
                let borrow_val = borrow_hole.lookup(self);
                let loan_val = loan_hole.lookup(self);
                assert_matches!(*loan_val, Value::LoanMut(l) if l == loan);
                let inner_val = match *borrow_val {
                    Value::BorrowMut(l, ref v) if l == loan => v.clone(),
                    _ => unreachable!(),
                };
                assert!(inner_val.can_end_mut_bor());
                assert!(!borrow_hole.vh.inside_borrowed_value());
                borrow_hole.update(self, Rec::new(Value::Bottom));
                loan_hole.update(self, inner_val);
            }
            Reorg::EndSharedBorrowAt(borrow_hole) => {
                let loan = match *borrow_hole.lookup(self) {
                    Value::BorrowRes(var) => var,
                    Value::BorrowShr(var) => var,
                    _ => unreachable!(),
                };
                let loan_orig = self.find_loan(loan, LoanHaver::LoanShr);
                assert!(loan_orig.is_some());
                assert!(!borrow_hole.vh.inside_borrowed_value());
                borrow_hole.update(self, Rec::new(Value::Bottom));
            }
            Reorg::EndSharedLoan(loan_hole) => {
                let (loan, val) = match *loan_hole.lookup(self) {
                    Value::LoanShr(var, ref val) => (var, val.clone()),
                    _ => unreachable!(),
                };
                let loan_orig = self.find_loan(loan, LoanHaver::BorrowShrRes);
                assert!(loan_orig.is_none());
                loan_hole.update(self, val);
            }
            Reorg::ActivateReservedLoan(place) => {
                let loan = match *place.lookup(self) {
                    Value::LoanShr(var, _) => var,
                    Value::BorrowRes(var) => var,
                    _ => unreachable!(),
                };
                let borrow_hole = self.find_loan(loan, LoanHaver::BorrowShrRes).unwrap();
                let loan_hole = self.find_loan(loan, LoanHaver::LoanShr).unwrap();
                let borrow_val = borrow_hole.lookup(self);
                let loan_val = loan_hole.lookup(self);
                assert_matches!(*borrow_val, Value::BorrowRes(l) if l == loan);
                let inner_val = match *loan_val {
                    Value::LoanShr(l, ref v) if l == loan => v.clone(),
                    _ => unreachable!(),
                };
                assert!(inner_val.can_end_mut_bor());
                assert!(!loan_hole.vh.inside_borrowed_value());
                borrow_hole.update(self, Rec::new(Value::Bottom));
                loan_hole.update(self, inner_val);
                assert!(self.find_loan(loan, LoanHaver::Any).is_none());
            }
            Reorg::Seq(r1, r2) => {
                self.reorganize(r1);
                self.reorganize(r2);
            }
            Reorg::Nop => (),
        }
    }
}

pub enum ValueHole {
    Base,
    First(Rec<ValueHole>),
    Second(Rec<ValueHole>),
    Left(Rec<ValueHole>),
    Right(Rec<ValueHole>),
    BorrowMut(Rec<ValueHole>),
    LoanShr(Rec<ValueHole>),
}

trait MapFirst<T> {
    fn map_first(self, f: impl FnOnce(T) -> T) -> Self;
}

impl<T, U> MapFirst<T> for (T, U) {
    fn map_first(self, f: impl FnOnce(T) -> T) -> Self {
        (f(self.0), self.1)
    }
}

impl ValueHole {
    pub fn lookup(&self, v: &Rec<Value>) -> Rec<Value> {
        match (self, v.deref()) {
            (ValueHole::Base, _) => v.clone(),
            (ValueHole::First(h), Value::Pair(v1, _)) => h.lookup(v1),
            (ValueHole::Second(h), Value::Pair(_, v2)) => h.lookup(v2),
            (ValueHole::Left(h), Value::Left(v)) => h.lookup(v),
            (ValueHole::Right(h), Value::Right(v)) => h.lookup(v),
            (ValueHole::BorrowMut(h), Value::BorrowMut(_, v)) => h.lookup(v),
            (ValueHole::LoanShr(h), Value::LoanShr(_, v)) => h.lookup(v),
            _ => unreachable!(),
        }
    }

    pub fn update(&self, v: &Rec<Value>, v_new: Rec<Value>) -> (Rec<Value>, Rec<Value>) {
        match (self, v.deref()) {
            (ValueHole::Base, _) => (v_new, v.clone()),
            (ValueHole::First(h), Value::Pair(v1, v2)) => h
                .update(v1, v_new)
                .map_first(|v1| Rec::new(Value::Pair(v1, v2.clone()))),
            (ValueHole::Second(h), Value::Pair(v1, v2)) => h
                .update(v2, v_new)
                .map_first(|v2| Rec::new(Value::Pair(v1.clone(), v2))),
            (ValueHole::Left(h), Value::Left(v)) => {
                h.update(v, v_new).map_first(|v1| Rec::new(Value::Left(v1)))
            }
            (ValueHole::Right(h), Value::Right(v)) => h
                .update(v, v_new)
                .map_first(|v1| Rec::new(Value::Right(v1))),
            (ValueHole::BorrowMut(h), Value::BorrowMut(l, v)) => h
                .update(v, v_new)
                .map_first(|v1| Rec::new(Value::BorrowMut(*l, v1))),
            (ValueHole::LoanShr(h), Value::LoanShr(l, v)) => h
                .update(v, v_new)
                .map_first(|v1| Rec::new(Value::LoanShr(*l, v1))),
            _ => unreachable!(),
        }
    }

    pub fn inside_borrowed_value(&self) -> bool {
        match self {
            ValueHole::Base => false,
            ValueHole::First(h)
            | ValueHole::Second(h)
            | ValueHole::Left(h)
            | ValueHole::Right(h)
            | ValueHole::LoanShr(h) => h.inside_borrowed_value(),
            ValueHole::BorrowMut(_) => true,
        }
    }

    pub fn inside_shared_value(&self) -> bool {
        match self {
            ValueHole::Base => false,
            ValueHole::First(h)
            | ValueHole::Second(h)
            | ValueHole::Left(h)
            | ValueHole::Right(h)
            | ValueHole::BorrowMut(h) => h.inside_borrowed_value(),
            ValueHole::LoanShr(_) => true,
        }
    }
}

pub struct OmegaHole {
    pub base: EnvVar,
    pub vh: Rec<ValueHole>,
}

impl OmegaHole {
    pub fn lookup(&self, state: &State) -> Rec<Value> {
        self.vh.lookup(state.env.get(&self.base).unwrap())
    }

    pub fn update(&self, state: &mut State, new: Rec<Value>) -> Rec<Value> {
        let m = state.env.get_mut(&self.base).unwrap();
        let (nv, taken) = self.vh.update(m, new);
        *m = nv;
        taken
    }
}
