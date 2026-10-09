use crate::llbc::{util::Rec, variables::Var};

#[derive(Debug)]
pub enum AssRVal {
    Operand(OP),
    MutBor(Place),
    ShrBor(Place),
    ResBor(Place),
    UnOp(UnOp, OP),
    BinOp(OP, BinOp, OP),
}

type OP = Rec<Operand>;
#[derive(Debug)]
pub enum Operand {
    Move(Place),
    Copy(Place),
    True,
    False,
    Int(isize),
    Left(OP),
    Right(OP),
    UnitV,
    Pair(OP, OP),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Eq,
    Le,
}

#[derive(Debug)]
pub enum Path {
    Base,
    Deref(Rec<Path>),
    Field(Rec<Path>, Field),
}

#[derive(Debug)]
pub struct Place {
    pub path: Rec<Path>,
    pub var: Var,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    Fst,
    Snd,
    Left,
    Right,
}
