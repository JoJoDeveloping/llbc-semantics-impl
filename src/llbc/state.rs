use std::{
    collections::{HashMap, HashSet},
    fmt::Display,
};

use crate::llbc::{
    statements::{FnName, Statement},
    types::{Region, Type},
    util::Rec,
    variables::Var,
};

pub type Loan = Var;

type V = Rec<Value>;
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Value {
    Unit,
    True,
    False,
    Int(isize),
    Left(V),
    Right(V),
    Pair(V, V),
    Bottom,
    LoanMut(Loan),
    BorrowMut(Loan, V),
    LoanShr(Loan, V),
    BorrowShr(Loan),
    BorrowRes(Loan),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord, Hash)]
pub enum EnvVar {
    Var(Var),
    Unnamed(usize),
}

pub type Env = HashMap<EnvVar, Rec<Value>>;

#[derive(Debug)]
pub struct State {
    pub env: Env,
    pub stack: Vec<HashSet<Var>>,
}

impl State {
    pub fn fresh_unnamed(&self) -> EnvVar {
        let next = self
            .env
            .keys()
            .filter_map(|k| match k {
                EnvVar::Unnamed(i) => Some(*i),
                EnvVar::Var(_) => None,
            })
            .max()
            .unwrap_or(0)
            + 1;
        EnvVar::Unnamed(next)
    }
}

#[allow(unused)]
#[derive(Debug)]
pub struct Func {
    name: FnName,
    num_tvars: usize,
    bound_regions: HashSet<Region>,
    args: Vec<(Var, Rec<Type>)>,
    locals: Vec<(Var, Rec<Type>)>,
    ret: (Var, Rec<Type>),
    body: Rec<Statement>,
}



impl Value {
    pub fn of_bool(b: bool) -> Self {
        if b { Value::True } else { Value::False }
    }
}

impl Display for Value {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Value::Unit => write!(f, "()"),
            Value::True => write!(f, "true"),
            Value::False => write!(f, "false"),
            Value::Int(n) => write!(f, "{n}"),
            Value::Left(rec) => write!(f, "Left({rec})"),
            Value::Right(rec) => write!(f, "Right({rec})"),
            Value::Pair(rec, rec1) => write!(f, "({rec}, {rec1})"),
            Value::Bottom => write!(f, "⊥"),
            Value::LoanMut(var) => write!(f, "loan^m {var:?}"),
            Value::BorrowMut(var, rec) => write!(f, "borrow^m {var} ({rec})"),
            Value::LoanShr(var, rec) => write!(f, "loan^s {var} ({rec})"),
            Value::BorrowShr(var) => write!(f, "borrow^s {var}"),
            Value::BorrowRes(var) => write!(f, "borrow^r {var}"),
        }
    }
}

impl Display for EnvVar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EnvVar::Var(var) => write!(f, "{var}"),
            EnvVar::Unnamed(x) => write!(f, "_{x}"),
        }
    }
}

impl Display for State {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "State:\n")?;
        for (x, v) in &self.env {
            if let EnvVar::Unnamed(_) = x && let Value::Bottom = **v {
                continue;
            }
            write!(f, "  {x} ↦ {v}\n")?;
        }
        write!(f, "Stack: {:?}", self.stack)
    }
}
