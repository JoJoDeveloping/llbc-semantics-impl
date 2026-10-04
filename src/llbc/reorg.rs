use std::{assert_matches, ops::Deref};

use crate::llbc::{
    interp::{holes::OmegaHole, loans::LoanHaver},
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
