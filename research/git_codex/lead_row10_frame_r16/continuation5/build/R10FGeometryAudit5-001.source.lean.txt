import R10FAudit5
import R10FNonVacuity5
import R10FUpperNeighborhoodsR42
import R10FFiniteInteriorR42
import R10FBetaCountableR42
import R10FFrontierSlicesR42
import Lean

set_option autoImplicit false

namespace Poincare4D.R10F.Audit5

open Lean Elab Command R42

run_cmd do
  let env := (← getEnv).setExporting false
  let inputs := #[(``unary_next_ports_nonempty,`R10FNonVacuity5),
    (``unary_positive_finite_nonempty,`R10FNonVacuity5),
    (``unary_closed_design_embedding,`R10FNonVacuity5),
    (``four_dimensional_dilation_moves,`R10FNonVacuity5),
    (``exists_protected_upper_neighborhoods,`R10FUpperNeighborhoodsR42),
    (``regular_chunk_germ,`R10FRegularGermsR42),
    (``retained_interior_away_from_negative,`R10FFiniteInteriorR42),
    (``beta_sphere_singular_countable,`R10FBetaCountableR42),
    (``frontierSlice_bottom_nonempty,`R10FFrontierSlicesR42)]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (n,m) in inputs do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Wrong theorem origin for {n}"
    let some ci := env.find? n | throwError "Missing theorem {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
  logInfo m!"R10F_GEOMETRY_AUDIT5_PASS inputs={inputs.size}"

end Poincare4D.R10F.Audit5
