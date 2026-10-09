use crate::llbc::{
    operands::{AssRVal, Operand, Place},
    reorg::Reorg,
    util::Rec,
    variables::Var,
};

pub type FnName = Var;

type S = Rec<Statement>;
#[derive(Debug)]
pub enum Statement {
    Skip,
    Seq(S, S),
    Output(Place),
    Assign(Place, Rec<AssRVal>),
    If(Rec<Operand>, S, S),
    Match(Place, S, S),
    // New(Rec<Operand>)
    // Free(Path),
    Return,
    Panic,
    Loop(S),
    Break(u32),
    Continue(u32),
    Call(Place, FnName, Vec<Rec<Operand>>),
    Reorg(Rec<Reorg>),
}
