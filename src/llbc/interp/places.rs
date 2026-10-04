use std::ops::Deref;

use crate::llbc::{
    interp::{
        holes::{OmegaHole, ValueHole},
        loans::LoanHaver,
    },
    operands::{Field, Path, Place},
    state::{EnvVar, State, Value},
    util::Rec,
    variables::Var,
};

#[derive(Clone, Copy, Debug)]
pub enum Mode {
    Imm,
    Mut,
    Mov,
}

impl State {
    fn path_to_omegahole(
        &self,
        base_place: Var,
        path: &Path,
        value_at_path: Rec<Value>,
        k: Mode,
    ) -> (OmegaHole, Rec<Value>) {
        if let Path::Base = path {
            return (
                OmegaHole {
                    base: EnvVar::Var(base_place),
                    vh: vec![],
                },
                value_at_path,
            );
        };
        let (ofield, rpath) = match path {
            Path::Base => unreachable!(),
            Path::Deref(rec) => (None, rec),
            Path::Field(rec, field) => (Some(*field), rec),
        };
        let (mut ohole, mut val_now) = self.path_to_omegahole(base_place, rpath, value_at_path, k);
        if let Mode::Imm = k
            && let Value::LoanShr(_, ref v2) = *val_now
        {
            // The on-paper rules allow unwrapping multiple times, but we know
            // that this can never happen.
            val_now = v2.clone();
            ohole.vh.push(ValueHole::LoanShr);
            debug_assert!(!matches!(*val_now, Value::LoanShr(_loan, ref _v)));
        }
        let v = val_now;
        match ofield {
            Some(Field::Fst) => {
                val_now = match *v {
                    Value::Pair(ref v1, _) => v1.clone(),
                    _ => unreachable!(),
                };
                ohole.vh.push(ValueHole::First);
            }
            Some(Field::Snd) => {
                val_now = match *v {
                    Value::Pair(_, ref v2) => v2.clone(),
                    _ => unreachable!(),
                };
                ohole.vh.push(ValueHole::Second);
            }
            Some(Field::Left) => {
                val_now = match *v {
                    Value::Left(ref vv) => vv.clone(),
                    _ => unreachable!(),
                };
                ohole.vh.push(ValueHole::Left);
            }
            Some(Field::Right) => {
                val_now = match *v {
                    Value::Right(ref vv) => vv.clone(),
                    _ => unreachable!(),
                };
                ohole.vh.push(ValueHole::Right);
            }
            None => {
                match *v {
                    Value::BorrowMut(_, ref vv) if matches!(k, Mode::Imm | Mode::Mut) => {
                        val_now = vv.clone();
                        ohole.vh.push(ValueHole::BorrowMut);
                    }
                    Value::BorrowShr(l) if matches!(k, Mode::Imm) => {
                        let loan_hole = self.find_loan(l, LoanHaver::LoanShr).unwrap();
                        let content = loan_hole.lookup(self);
                        match *content {
                            Value::LoanShr(var, ref rec) if var == l => {
                                ohole = loan_hole;
                                val_now = content;
                            }
                            _ => unreachable!(),
                        }
                    }
                    _ => unreachable!("Deref({path:?}) for {v:?}"),
                };
            }
        }

        (ohole, val_now)
    }

    pub fn place_to_omegahole(&self, place: &Place, mode: Mode) -> OmegaHole {
        let v = self.env.get(&EnvVar::Var(place.var)).unwrap();
        let (ohole, _) = self.path_to_omegahole(place.var, &*place.path, v.clone(), mode);
        ohole
    }

    pub fn read(&self, place: &Place, mode: Mode) -> Rec<Value> {
        let v = self.env.get(&EnvVar::Var(place.var)).unwrap();
        let (ohole, vv) = self.path_to_omegahole(place.var, &*place.path, v.clone(), mode);
        let v = ohole.lookup(self);
        assert_eq!(v, vv);
        vv
    }
}
