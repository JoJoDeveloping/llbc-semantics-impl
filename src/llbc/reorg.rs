use std::{assert_matches, ops::Deref};

use crate::llbc::{
    interp::LoanHaver,
    state::{EnvVar, State, Value},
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
                assert!(!borrow_hole.inside_borrowed_value());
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
                assert!(!borrow_hole.inside_borrowed_value());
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
                assert!(!loan_hole.inside_borrowed_value());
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

#[derive(Debug)]
pub enum ValueHole {
    First,
    Second,
    Left,
    Right,
    BorrowMut,
    LoanShr,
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
    pub fn lookup1<'a>(&self, v: &'a Rec<Value>) -> &'a Rec<Value> {
        match (self, v.deref()) {
            (ValueHole::First, Value::Pair(v1, _)) => v1,
            (ValueHole::Second, Value::Pair(_, v2)) => v2,
            (ValueHole::Left, Value::Left(v)) => v,
            (ValueHole::Right, Value::Right(v)) => v,
            (ValueHole::BorrowMut, Value::BorrowMut(_, v)) => v,
            (ValueHole::LoanShr, Value::LoanShr(_, v)) => v,
            _ => unreachable!(),
        }
    }

    pub fn update(me: &[Self], v: &Rec<Value>, v_new: Rec<Value>) -> (Rec<Value>, Rec<Value>) {
        let Some(([me], me_rest)) = me.split_at_checked(1) else {
            return (v_new, v.clone());
        };
        match (me, v.deref()) {
            (ValueHole::First, Value::Pair(v1, v2)) => Self::update(me_rest, v1, v_new)
                .map_first(|v1| Rec::new(Value::Pair(v1, v2.clone()))),
            (ValueHole::Second, Value::Pair(v1, v2)) => Self::update(me_rest, v2, v_new)
                .map_first(|v2| Rec::new(Value::Pair(v1.clone(), v2))),
            (ValueHole::Left, Value::Left(v)) => {
                Self::update(me_rest, v, v_new).map_first(|v1| Rec::new(Value::Left(v1)))
            }
            (ValueHole::Right, Value::Right(v)) => {
                Self::update(me_rest, v, v_new).map_first(|v1| Rec::new(Value::Right(v1)))
            }
            (ValueHole::BorrowMut, Value::BorrowMut(l, v)) => {
                Self::update(me_rest, v, v_new).map_first(|v1| Rec::new(Value::BorrowMut(*l, v1)))
            }
            (ValueHole::LoanShr, Value::LoanShr(l, v)) => {
                Self::update(me_rest, v, v_new).map_first(|v1| Rec::new(Value::LoanShr(*l, v1)))
            }
            _ => unreachable!(),
        }
    }

    pub fn inside_borrowed_value(&self) -> bool {
        match self {
            ValueHole::BorrowMut => true,
            _ => false,
        }
    }

    pub fn inside_shared_value(&self) -> bool {
        match self {
            ValueHole::LoanShr => true,
            _ => false,
        }
    }
}

pub struct OmegaHole {
    pub base: EnvVar,
    pub vh: Vec<ValueHole>,
}

impl OmegaHole {
    pub fn lookup(&self, state: &State) -> Rec<Value> {
        let mut v = &state.env.get(&self.base).unwrap().clone();
        // println!("Looking up {:?} in {v:?}", self.vh);
        for vh in &self.vh {
            v = vh.lookup1(&v);
        }
        v.clone()
    }

    pub fn update(&self, state: &mut State, new: Rec<Value>) -> Rec<Value> {
        let m = state.env.get_mut(&self.base).unwrap();
        let (nv, taken) = ValueHole::update(self.vh.deref(), m, new);
        *m = nv;
        taken
    }

    pub fn inside_borrowed_value(&self) -> bool {
        self.vh.iter().any(ValueHole::inside_borrowed_value)
    }

    pub fn inside_shared_value(&self) -> bool {
        self.vh.iter().any(ValueHole::inside_shared_value)
    }
}
