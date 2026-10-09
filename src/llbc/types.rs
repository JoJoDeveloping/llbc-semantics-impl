use crate::llbc::{util::Rec, variables::Var};

pub type Region = Var;

#[derive(Debug)]
pub enum Type {
    Bool,
    Int,
    Unit,
    MutRef(Region, Rec<Type>),
    ShrRef(Region, Rec<Type>),
    Sum(Rec<Type>, Rec<Type>),
    Pair(Rec<Type>, Rec<Type>),
    /// De Bruijn numbering
    TVar(usize),
}
