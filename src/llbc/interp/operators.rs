use crate::llbc::{
    operands::{BinOp, UnOp},
    state::Value,
    util::Rec,
};

impl BinOp {
    pub fn eval(&self, left: &Value, right: &Value) -> Rec<Value> {
        Rec::new(match (self, left, right) {
            (BinOp::Add, Value::Int(i1), Value::Int(i2)) => {
                Value::Int(i1.checked_add(*i2).unwrap())
            }
            (BinOp::Sub, Value::Int(i1), Value::Int(i2)) => {
                Value::Int(i1.checked_sub(*i2).unwrap())
            }
            (BinOp::Mul, Value::Int(i1), Value::Int(i2)) => {
                Value::Int(i1.checked_mul(*i2).unwrap())
            }
            (BinOp::Le, Value::Int(i1), Value::Int(i2)) => Value::of_bool(*i1 <= *i2),
            (BinOp::Eq, Value::Int(i1), Value::Int(i2)) => Value::of_bool(*i1 == *i2),
            _ => unreachable!(),
        })
    }
}

impl UnOp {
    pub fn eval(&self, o: &Value) -> Rec<Value> {
        Rec::new(match (self, o) {
            (UnOp::Neg, Value::Int(i)) => Value::Int(i.checked_neg().unwrap()),
            (UnOp::Not, Value::True) => Value::False,
            (UnOp::Not, Value::False) => Value::True,
            _ => unreachable!(),
        })
    }
}
