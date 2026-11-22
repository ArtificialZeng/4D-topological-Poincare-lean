import B2CExteriorBornR3b
import B2CSeparatedIsolationSupplyR3b
import B2CPhysicalEndGermR3b
import Lean

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.ExteriorModel
open ProperCobordism Section10Skeleton StandaloneR3b

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem exterior_model_physical_endsR3b : B2CPhysicalEndGermSupplyR3b admissible := by
  refine ⟨?_,?_⟩
  · rintro x ⟨(⟨z,rfl⟩ | ⟨z,rfl⟩),hZ⟩
    · left
      change (0 : ℝ) < 1/8
      norm_num
    · right
      change (7/8 : ℝ) < 1
      norm_num
  · intro x hx hm
    have he : frontier triad.carrier = ∅ := carrier_clopen.frontier_eq
    exact (Set.notMem_empty _ (he ▸ hx.2)).elim

/-- The fixed supplier fails even with the intrinsic physical-end germ
available on the model. The compactness obstruction is on the ambient strip. -/
theorem exterior_model_no_supported_zero_oneR3b :
    ¬ B2CSupportedZeroOneIsolationR3b admissible :=
  fun h => exterior_model_no_prepared_zero_oneR3b (prepared_zero_one_of_supported_isolationR3b h)

theorem exterior_model_no_separated_zero_oneR3b :
    ¬ B2CSeparatedZeroOneIsolationSupplyR3b admissible :=
  fun h => exterior_model_no_supported_zero_oneR3b (supported_zero_one_isolation_of_separated_heightR3b h)

end Poincare4D.B2S.ExteriorModel

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[`Poincare4D.B2S.ExteriorModel.exterior_model_no_prepared_zero_oneR3b,
    `Poincare4D.B2S.ExteriorModel.exterior_model_no_separated_zero_oneR3b]
  for n in roots do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Unexpected exterior-model axioms for {n}: {axs}"
    logInfo m!"Checked {n}. Axioms {axs}"
