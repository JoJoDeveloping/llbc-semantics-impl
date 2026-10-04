use crate::llbc::{
    interp::holes::{OmegaHole, ValueHole},
    state::{Loan, State, Value},
};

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

            Value::Unit
            | Value::True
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
