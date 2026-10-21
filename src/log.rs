//! Leveled logging to stderr, controlled by `-v`.

use std::sync::atomic::{AtomicI32, Ordering};

static LEVEL: AtomicI32 = AtomicI32::new(0);

pub fn set_level(l: i32) {
    LEVEL.store(l, Ordering::Relaxed);
}

#[inline]
pub fn should_log(l: i32) -> bool {
    l <= LEVEL.load(Ordering::Relaxed)
}

/// `log!(level, "format", args...)` prints to stderr if the verbosity is at
/// least `level`.
#[macro_export]
macro_rules! log {
    ($lvl:expr, $($arg:tt)*) => {
        if $crate::log::should_log($lvl) {
            eprintln!($($arg)*);
        }
    };
}

/// Prints an error and exits with euforia's fatal exit code.
#[macro_export]
macro_rules! fatal {
    ($($arg:tt)*) => {{
        eprintln!("euforia: fatal error at {}:{}: {}", file!(), line!(), format!($($arg)*));
        std::process::exit($crate::FATAL_EXIT_CODE)
    }};
}
