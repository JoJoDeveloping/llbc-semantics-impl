use crate::llbc::{
    operands::{AssRVal, BinOp, Field, Operand, Path, Place, UnOp}, statements::Statement, util::Rec, variables::Var,
};

pub fn seq<const N: usize>(s: [Statement; N]) -> Statement {
    let mut start = Statement::Skip;
    for s in s {
        start = Statement::Seq(Rec::new(start), Rec::new(s));
    }
    start
}

pub fn skip() -> Statement {
    Statement::Skip
}

pub fn ret() -> Statement {
    Statement::Return
}

pub fn panic() -> Statement {
    Statement::Panic
}

pub fn break_n(x: u32) -> Statement {
    Statement::Break(x)
}

pub fn continue_n(x: u32) -> Statement {
    Statement::Continue(x)
}

pub fn ifthen(cond: Operand, then: Statement, alt: Statement) -> Statement {
    Statement::If(Rec::new(cond), Rec::new(then), Rec::new(alt))
}

pub fn matchon(cond: impl PlaceLike, inl: Statement, inr: Statement) -> Statement {
    Statement::Match(cond.as_place(), Rec::new(inl), Rec::new(inr))
}

pub fn print(x: impl PlaceLike) -> Statement {
    Statement::Output(x.as_place())
}

pub fn looping(x: Statement) -> Statement {
    Statement::Loop(Rec::new(x))
}

#[derive(Clone, Copy)]
pub enum BorrowMode {
    Shr,
    TwoPhase,
    Mut
}
pub use BorrowMode::*;

pub trait PlaceLike: Sized {
    fn deref(self) -> Place {
        let mut place = self.as_place();
        place.path = Rec::new(Path::Deref(place.path));
        place
    }

    fn field(self, f: Field) -> Place {
        let mut place = self.as_place();
        place.path = Rec::new(Path::Field(place.path, f));
        place
    }


    fn assign_to(self, op: impl AssRValLike) -> Statement {
        Statement::Assign(self.as_place(), Rec::new(op.as_ass_r_val()))
    }

    fn moved(self) -> Operand {
        Operand::Move(self.as_place())
    }

    fn copied(self) -> Operand {
        Operand::Copy(self.as_place())
    }

    fn borrowed(self, bm: BorrowMode) -> AssRVal {
        match bm {
            BorrowMode::Shr => AssRVal::ShrBor(self.as_place()),
            BorrowMode::TwoPhase => AssRVal::ResBor(self.as_place()),
            BorrowMode::Mut => AssRVal::MutBor(self.as_place()),
        }
    }

    fn as_place(self) -> Place;
}

impl PlaceLike for Place {
    fn as_place(self) -> Place {
        self
    }
}

impl PlaceLike for Var {
    fn as_place(self) -> Place {
        Place {
            path: Rec::new(Path::Base),
            var: self,
        }
    }
}

pub trait AssRValLike: Sized {
    fn as_ass_r_val(self) -> AssRVal;
}

impl AssRValLike for AssRVal {
    fn as_ass_r_val(self) -> AssRVal {
        self
    }
}

impl AssRValLike for Operand {
    fn as_ass_r_val(self) -> AssRVal {
        AssRVal::Operand(Rec::new(self))
    }
}

pub fn b(b: bool) -> Operand {
    if b {
        Operand::True
    } else {
        Operand::False
    }
}

pub fn i(i: isize) -> Operand {
    Operand::Int(i)
}

pub fn u() -> Operand {
    Operand::UnitV
}

pub fn l(o: Operand) -> Operand {
    Operand::Left(Rec::new(o))
}

pub fn r(o: Operand) -> Operand {
    Operand::Right(Rec::new(o))
}

pub fn p(o1: Operand, o2: Operand) -> Operand {
    Operand::Pair(Rec::new(o1), Rec::new(o2))
}

pub fn minus(me: Operand) -> AssRVal {
    AssRVal::UnOp(UnOp::Neg, Rec::new(me))
}

    pub fn not(me: Operand) -> AssRVal {
        AssRVal::UnOp(UnOp::Not, Rec::new(me))
    }
    
impl Operand {
    pub fn add(self, other: Operand) -> AssRVal {
        AssRVal::BinOp(Rec::new(self), BinOp::Add, Rec::new(other))
    }
    
    pub fn sub(self, other: Operand) -> AssRVal {
        AssRVal::BinOp(Rec::new(self), BinOp::Sub, Rec::new(other))
    }
    
    pub fn mul(self, other: Operand) -> AssRVal {
        AssRVal::BinOp(Rec::new(self), BinOp::Mul, Rec::new(other))
    }
    
    pub fn eq(self, other: Operand) -> AssRVal {
        AssRVal::BinOp(Rec::new(self), BinOp::Eq, Rec::new(other))
    }
    
    pub fn le(self, other: Operand) -> AssRVal {
        AssRVal::BinOp(Rec::new(self), BinOp::Le, Rec::new(other))
    }
}

pub use Field::*;