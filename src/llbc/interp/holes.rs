use std::ops::Deref;

use crate::llbc::{
    state::{EnvVar, State, Value},
    util::Rec,
};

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
