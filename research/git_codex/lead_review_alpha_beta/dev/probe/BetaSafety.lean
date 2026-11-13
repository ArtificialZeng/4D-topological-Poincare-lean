import ActualBetaCommonQuotientTarget
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`ActualBetaDecomposition,`ActualBetaRecognitionTarget,`ActualBetaCommonQuotientTarget]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut names : Array Name := #[]
  let mut found : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if modules.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      names := names ++ env.header.moduleData[i]!.constNames
  unless modules.all found.contains do throwError "Missing beta module"
  for n in names do
    let some ci := env.find? n | throwError "Missing {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard dependencies {n}: {axs}"
  let ns := `Poincare4D.ActualBetaDesign
  for short in #[`betaCollarSeparationTarget,`actualBetaRecognitionTarget,`betaSphereControlTarget,
      `actualBetaDesignIdentificationTarget,`actualBetaToCommonQuotientTarget] do
    let some (.defnInfo ci) := env.find? (ns ++ short) | throwError "Target is not a definition {short}"
    logInfo m!"BETA_TARGET {short}\nTYPE {ci.type}\nVALUE {ci.value}"
  for short in #[`quotient_q,`q_eq_iff,`singleton_off_support,`q_eq_iff_of_mem_support,
      `compact_frontier_singleton,`sphere_infty_singleton] do
    let n := ns ++ `BetaPresentation ++ short
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard sanity {n}"
    logInfo m!"BETA_SANITY {n} AXIOMS {axs}"
  logInfo m!"BETA_OWNED_SAFE_STD3 {names.size}"
  logInfo m!"LEAN_VERSION {Lean.versionString}"
