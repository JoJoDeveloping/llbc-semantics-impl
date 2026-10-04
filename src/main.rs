use std::collections::HashMap;

use crate::llbc::{
    interp::{
        Interp,
        holes::{OmegaHole, ValueHole},
    },
    operands::{AssRVal, Field, Operand, Path, Place},
    reorg::Reorg,
    state::{Env, EnvVar, State, Value},
    statements::Statement,
    util::Rec,
    variables::Var,
};

pub mod llbc;

fn seq<const N: usize>(s: [Statement; N]) -> Rec<Statement> {
    let mut start = Rec::new(Statement::Skip);
    for s in s {
        start = Rec::new(Statement::Seq(start, Rec::new(s)));
    }
    start
}

#[allow(unused, non_snake_case)]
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
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole {
            base: EnvVar::Var(PX),
            vh: vec![],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole {
            base: EnvVar::Var(X),
            vh: vec![],
        }))),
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

#[allow(unused, non_snake_case)]
fn example_nested_bor_1() {
    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let stmt = seq([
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
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole {
            base: EnvVar::Var(PX),
            vh: vec![],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole {
            base: EnvVar::Unnamed(3),
            vh: vec![],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole {
            base: EnvVar::Var(X),
            vh: vec![],
        }))),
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

#[allow(unused, non_snake_case)]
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

    let stmt = seq([
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Pair(
                Rec::new(Operand::Int(0)),
                Rec::new(Operand::Int(1)),
            )))),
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
                path: Rec::new(Path::Field(
                    Rec::new(Path::Deref(Rec::new(Path::Base))),
                    Field::Fst,
                )),
                var: PX,
            })),
        ),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole {
            base: EnvVar::Var(PX),
            vh: vec![],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedBorrowAt(OmegaHole {
            base: EnvVar::Var(PY),
            vh: vec![],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole {
            base: EnvVar::Var(X),
            vh: vec![ValueHole::LoanShr, ValueHole::First],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndSharedLoan(OmegaHole {
            base: EnvVar::Var(X),
            vh: vec![],
        }))),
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

#[allow(unused, non_snake_case)]
fn example_self_ref_bor() {
    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let Y: Var = Var::of("y");
    let X: Var = Var::of("x");
    let XR = Var::of("xr");
    let X11R = Var::of("x11r");
    state.env.insert(EnvVar::Var(Y), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(XR), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(X11R), Rec::new(Value::Bottom));

    let stmt = seq([
        // y = (0,0)
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: Y,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Pair(
                Rec::new(Operand::Int(0)),
                Rec::new(Operand::Int(0)),
            )))),
        ),
        // x = &y
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Base),
                var: Y,
            })),
        ),
        // x = ((1,2),x); // aka x = ((1,2),&y)
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X,
            },
            Rec::new(AssRVal::Operand(Rec::new(Operand::Pair(
                Rec::new(Operand::Pair(
                    Rec::new(Operand::Int(1)),
                    Rec::new(Operand::Int(2)),
                )),
                Rec::new(Operand::Copy(Place {
                    path: Rec::new(Path::Base),
                    var: X,
                })),
            )))),
        ),
        // x.1 = &x.0
        Statement::Assign(
            Place {
                path: Rec::new(Path::Field(Rec::new(Path::Base), Field::Snd)),
                var: X,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Field(Rec::new(Path::Base), Field::Fst)),
                var: X,
            })),
        ),
        // xr = &x
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: XR,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Base),
                var: X,
            })),
        ),
        // x11r = & (*(*xr).1).0
        Statement::Assign(
            Place {
                path: Rec::new(Path::Base),
                var: X11R,
            },
            Rec::new(AssRVal::ShrBor(Place {
                path: Rec::new(Path::Field(
                    Rec::new(Path::Deref(Rec::new(Path::Field(
                        Rec::new(Path::Deref(Rec::new(Path::Base))),
                        Field::Snd,
                    )))),
                    Field::Fst,
                )),
                var: XR,
            })),
        ),
        // print *x11r (prints 1)
        Statement::Output(Place {
            path: Rec::new(Path::Deref(Rec::new(Path::Base))),
            var: X11R,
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
    // example_nested_bor_1();
    example_nested_bor_2();
    // example_self_ref_bor();
}
