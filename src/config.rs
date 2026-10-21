//! Run-time configuration, set from the command line.

#[derive(Clone, Debug, Default)]
pub struct Config {
    pub no_check: bool,
    pub verify_invariant: bool,
    pub no_abstract_arrays: bool,
    pub abstract_array_select_fresh: bool,
    pub sort_cubes: bool,
    pub use_only_bmc_refinement: bool,
    pub use_osbmc_slicing: bool,
    pub check_for_redundant_lemmas: bool,
}
