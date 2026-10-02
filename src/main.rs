use std::collections::HashMap;

use crate::llbc::{
    interp::Interp, operands::{AssRVal, Field, Operand, Path, Place}, reorg::{OmegaHole, Reorg, ValueHole}, state::{Env, EnvVar, State, Value}, statements::Statement, util::Rec, variables::Var,
};

pub mod llbc;

fn seq<const N: usize>(s: [Statement; N]) -> Rec<Statement> {
    let mut start = Rec::new(Statement::Skip);
    for s in s {
        start = Rec::new(Statement::Seq(start, Rec::new(s)));
    }
    start
}

fn example1() {

    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let mut stmt = seq([
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Int(0)))),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: PX,
            },
            Rec::new(AssRVal::MutBor(Place {
                path: Rec::new(Path::Base),
                var: X,
            })),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: PX,
            },
            Rec::new(AssRVal::MutBor(Place {
                path: Rec::new(Path::Deref(Rec::new(Path::Base))),
                var: PX,
            })),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Deref(Rec::new(Path::Base))),
                var: PX,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Int(42)))),
        ),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole { base: EnvVar::Var(PX), vh: Rec::new(ValueHole::Base) }))),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole { base: EnvVar::Var(X), vh: Rec::new(ValueHole::Base) }))),
        Statement::Output(Place {
            path: Rec::new(Path::Base),
            var: X,
        }),
    ]);

    let mut interp = Interp {
        state,
        funcs: HashMap::new(),
        loop_fuel: 0,
    };

    println!("Before:\n{}", interp.state);

    let res = interp.exec_stmt(&stmt);

    println!("After: {res:?}\n{}", interp.state);
}

fn example_nested_bor_1() {


    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let mut stmt = seq([
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Int(0)))),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: PX,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Base),
                var: X,
            })),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: PX,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Deref(Rec::new(Path::Base))),
                var: PX,
            })),
        ),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Var(PX), vh: Rec::new(ValueHole::Base) }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Unnamed(3), vh: Rec::new(ValueHole::Base) }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole { base: EnvVar::Var(X), vh: Rec::new(ValueHole::Base) }))),
        Statement::Output(Place {
            path: Rec::new(Path::Base),
            var: X,
        }),
    ]);

    let mut interp = Interp {
        state,
        funcs: HashMap::new(),
        loop_fuel: 0,
    };

    println!("Before:\n{}", interp.state);

    let res = interp.exec_stmt(&stmt);

    println!("After: {res:?}\n{}", interp.state);
}

fn example_nested_bor_2() {


    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let X = Var::of("x");
    let PX = Var::of("px");
    let PY = Var::of("py");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PY), Rec::new(Value::Bottom));

    let mut stmt = seq([
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Pair(Rec::new(Operand::Int(0)), Rec::new(Operand::Int(1)))))),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: PX,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Base),
                var: X,
            })),
        ),
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: PY,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Deref(Rec::new(Path::Field(Rec::new(Path::Base), Field::Fst)))),
                var: PX,
            })),
        ),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Var(PX), vh: Rec::new(ValueHole::Base) }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole { base: EnvVar::Var(PY), vh: Rec::new(ValueHole::Base) }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole { base: EnvVar::Var(X), vh: Rec::new(ValueHole::LoanShr(Rec::new(ValueHole::First(Rec::new(ValueHole::Base))))) }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole { base: EnvVar::Var(X), vh: Rec::new(ValueHole::Base) }))),
        Statement::Output(Place {
            path: Rec::new(Path::Base),
            var: X,
        }),
    ]);

    let mut interp = Interp {
        state,
        funcs: HashMap::new(),
        loop_fuel: 0,
    };

    println!("Before:\n{}", interp.state);

    let res = interp.exec_stmt(&stmt);

    println!("After: {res:?}\n{}", interp.state);
}

fn main() {
    // example1();
    example_nested_bor_1();
    // example_nested_bor_2();
}
