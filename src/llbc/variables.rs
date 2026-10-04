use std::{
    cell::RefCell,
    collections::HashMap,
    fmt::{Debug, Display},
};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Var(usize);

thread_local! {
    static MAP: RefCell<HashMap<String, usize>> = RefCell::default();
    static BACK_MAP: RefCell<HashMap<usize, &'static str>> = RefCell::default();
}

impl Var {
    pub fn of(x: &str) -> Var {
        // AI-generated
        let mut chars = x.chars();
        assert!(
            chars.next().is_some_and(|c| c.is_alphabetic())
                && chars.all(|c| c.is_alphanumeric() || c == '_'),
            "invalid variable name: {x:?}"
        );
        // no longer AI-generated
        Self::fresh_of(x).unwrap_or_else(|x| x)
    }

    fn fresh_of(x: &str) -> Result<Var, Var> {
        MAP.with(|m| {
            let mut m = m.borrow_mut();
            if let Some(&idx) = m.get(x) {
                return Err(Var(idx));
            };
            BACK_MAP.with(|bm| {
                let mut bm = bm.borrow_mut();
                let idx = bm.len();
                bm.insert(idx, x.to_owned().leak());
                m.insert(x.to_owned(), idx);
                Ok(Var(idx))
            })
        })
    }

    pub fn as_str(self) -> &'static str {
        BACK_MAP.with(|m| *m.borrow().get(&self.0).unwrap())
    }

    /// Creates a new `Var` from `self`. For example, if `self` is "foo",
    /// then it will try "foo0", "foo1", "foo2", ... and return the first *fresh* variable.
    /// If `self` is "foo42" it will first cut of the digits at the end and then try the above thing,
    /// to create e.g. "foo43" (if that is available).
    pub fn rename_disjoint(self) -> Self {
        // AI-generated
        let name = self.as_str().trim_end_matches(|c: char| c.is_ascii_digit());
        assert!(!name.is_empty());
        for i in 0.. {
            if let Ok(v) = Self::fresh_of(&format!("{name}{i}")) {
                return v;
            }
        }
        unreachable!()
    }

    pub fn new_loan() -> Self {
        Self::of("ℓ").rename_disjoint()
    }
}

impl Display for Var {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

impl Debug for Var {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Var")
            .field(&self.0)
            .field(&self.as_str())
            .finish()
    }
}
