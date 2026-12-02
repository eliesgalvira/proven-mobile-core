/// `o!(lines, "fmt", args...)` appends one formatted line; `o!(lines)` an empty one.
macro_rules! o {
    ($l:expr) => {
        $l.push(String::new())
    };
    ($l:expr, $($fmt:tt)+) => {
        $l.push(format!($($fmt)+))
    };
}

pub mod extract;
pub mod gen;
pub mod model;
mod proofs;
pub mod schema;
mod show;
