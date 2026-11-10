import Section10ActionR3
/-! EXPECTED REJECTION of trace erasure and pre-phase normalization; original theorem INCOMPLETE. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.OriginalCountableMorseDecomposition
open Poincare4D.Section10Skeleton Poincare4D.Section10SkeletonR3
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
def eraseTraces {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {B : BlueprintR3 E} (T : RawMiddleR3 B) : RawMiddleR3 B :=
  {T with BhandleTrace := fun _ _ => ∅}
-- Same proof as the reviewer, now against RAW T, before the separate pass phase.
theorem nonsingular_from_passes {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {B : BlueprintR3 E}
    (T : RawMiddleR3 B) (i : ℕ) : (T.unverifiedCoefficients i).Nonsingular := by
  constructor
  · intro v w he
    apply (T.passBasis i).symm.injective
    funext k
    have hv := T.pass_delta i ((T.passBasis i).symm v) (T.passMatching i k)
    have hw := T.pass_delta i ((T.passBasis i).symm w) (T.passMatching i k)
    simp only [LinearEquiv.apply_symm_apply, Equiv.symm_apply_apply] at hv hw
    exact hv.symm.trans ((congrFun he (T.passMatching i k)).trans hw)
  · intro v
    refine ⟨T.passBasis i (fun k => v (T.passMatching i k)), ?_⟩
    funext a
    simpa using T.pass_delta i (fun k => v (T.passMatching i k)) a
