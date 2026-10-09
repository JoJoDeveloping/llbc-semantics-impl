use std::collections::HashMap;

use crate::llbc::{
    ergonomics,
    interp::{
        Interp,
        holes::{OmegaHole, ValueHole},
    },
    reorg::Reorg,
    state::{Env, EnvVar, State, Value},
    statements::Statement,
    util::Rec,
    variables::Var,
};

pub mod llbc;

#[allow(unused, non_snake_case)]
fn example1() {
    use ergonomics::*;
    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let mut stmt = seq([
        X.assign_to(i(0)),
        PX.assign_to(X.borrowed(BorrowMode::Mut)),
        PX.assign_to(PX.deref().borrowed(BorrowMode::Mut)),
        PX.deref().assign_to(i(42)),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole {
            base: EnvVar::Var(PX),
            vh: vec![],
        }))),
        Statement::Reorg(Rec::new(Reorg::EndMut(OmegaHole {
            base: EnvVar::Var(X),
            vh: vec![],
        }))),
        print(X),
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
    use ergonomics::*;
    let mut state = State {
        env: Env::new(),
        stack: vec![],
    };
    let X = Var::of("x");
    let PX = Var::of("px");
    state.env.insert(EnvVar::Var(X), Rec::new(Value::Bottom));
    state.env.insert(EnvVar::Var(PX), Rec::new(Value::Bottom));

    let stmt = seq([
        X.assign_to(i(0)),
        PX.assign_to(X.borrowed(Shr)),
        PX.assign_to(PX.deref().borrowed(Shr)),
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
        print(X)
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
    use ergonomics::*;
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
        X.assign_to(p(i(0), i(1))),
        PX.assign_to(X.borrowed(Shr)),
        PY.assign_to(PX.deref().field(Fst).borrowed(Shr)),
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
        print(X)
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
    use ergonomics::*;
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
        Y.assign_to(p(i(0), i(0))),
        // x = &y
        X.assign_to(Y.borrowed(Shr)),
        // x = ((1,2),x); // aka x = ((1,2),&y)
        X.assign_to(p(p(i(1), i(2)), X.copied())),
        // x.1 = &x.0
        X.field(Snd).assign_to(X.field(Fst).borrowed(Shr)),
        // xr = &x
        XR.assign_to(X.borrowed(Shr)),
        // x11r = & (*(*xr).1).0
        X11R.assign_to(XR.deref().field(Snd).deref().field(Fst).borrowed(Shr)),
        // print *x11r (prints 1)
        print(X11R.deref())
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
    example1();
    example_nested_bor_1();
    example_nested_bor_2();
    example_self_ref_bor();
}
