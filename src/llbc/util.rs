use std::{
    fmt::{Debug, Display},
    ops::Deref,
    rc::Rc,
};

#[derive(Clone, PartialEq, Eq)]
#[repr(transparent)]
pub struct Rec<T>(Rc<T>);

impl<T> Rec<T> {
    pub fn new(t: T) -> Self {
        Self(Rc::new(t))
    }

    pub fn into_owned(self) -> T
    where
        T: Clone,
    {
        self.0.deref().clone()
    }
}

impl<T> Deref for Rec<T> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        self.0.deref()
    }
}

impl<T: Debug> Debug for Rec<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.deref().fmt(f)
    }
}

impl<T: Display> Display for Rec<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.deref().fmt(f)
    }
}
