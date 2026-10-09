
use crate::llbc::{
    interp::holes::OmegaHole,
    util::Rec,
};

#[derive(Debug)]
pub enum Reorg {
    EndMut(OmegaHole),
    EndSharedBorrowAt(OmegaHole),
    EndSharedLoan(OmegaHole),
    ActivateReservedLoan(OmegaHole),
    Seq(Rec<Reorg>, Rec<Reorg>),
    Nop,
}
