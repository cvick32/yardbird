pub mod api;
mod capture;
pub(crate) mod check;
#[cfg(feature = "cvc5-backend")]
mod cvc5;
#[cfg(feature = "cvc5-backend")]
mod cvc5_array_defaults;
#[cfg(feature = "cvc5-backend")]
pub(crate) use cvc5_array_defaults::prepare_model as prepare_cvc5_model;
mod z3;
mod z3_ext;
mod z3_var_context;

use crate::SolverBackend;

#[cfg(feature = "cvc5-backend")]
use self::cvc5::Cvc5SolverBackend;
use self::z3::Z3SolverBackend;
pub use api::{PropertyCheckMode, SolverCheckResult, YardbirdSolver};
pub use capture::{
    CaptureArtifacts, SolverCapture, SolverSessionCheckIndex, SolverSessionIndex,
    SolverSessionManifest,
};

pub fn new_solver_backend(
    backend: SolverBackend,
    logic: &str,
    capture: Option<SolverCapture>,
) -> anyhow::Result<Box<dyn YardbirdSolver>> {
    // Streaming callers can submit a native constant-array term at any time.
    new_solver_backend_for_input(backend, logic, capture, None::<std::vec::IntoIter<_>>)
}

pub(crate) fn new_solver_backend_for_input(
    backend: SolverBackend,
    logic: &str,
    capture: Option<SolverCapture>,
    _commands: Option<impl Iterator<Item = smt2parser::concrete::Command>>,
) -> anyhow::Result<Box<dyn YardbirdSolver>> {
    let solver: Box<dyn YardbirdSolver> = match backend {
        SolverBackend::Z3 => Box::new(Z3SolverBackend::new(logic)?),
        #[cfg(feature = "cvc5-backend")]
        SolverBackend::Cvc5 => {
            // With arrays-exp, cvc5 1.4 MBQI can reassert a constant-array
            // model value containing an internal uninterpreted-sort value.
            // Keep the prior settings for other sessions: arrays-exp also
            // enables bounded quantifier handling (fmf-bound) in cvc5.
            let arrays_exp =
                _commands.is_none_or(cvc5_array_defaults::mbqi_uses_experimental_arrays);
            Box::new(Cvc5SolverBackend::new(logic, arrays_exp)?)
        }
        #[cfg(not(feature = "cvc5-backend"))]
        SolverBackend::Cvc5 => {
            anyhow::bail!("yardbird was built without the cvc5-backend Cargo feature")
        }
    };
    Ok(match capture {
        Some(capture) => capture.wrap(solver, logic),
        None => solver,
    })
}
