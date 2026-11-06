import NativeWhitneySignedBoundaryWindingTarget

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySignedBoundaryWinding
open ActualNormalQuotientBundle (NormalTotal)
open ActualWholeWhitneyBoundarySection (complexLens circleFrontier_continuous)
open ActualIntegerFramingObstruction
  (Punctured diskTrivialization_baseSet diskTrivialization_linear integerLoopTarget_holds
    integerWinding realArgument realArgument_phase realArgument_endpoint)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)
open ActualWhitneyBoundaryExtension (boundaryExtensionObstructionTarget_holds)

theorem nativeWhitneySignedBoundaryWindingTarget_holds : nativeWhitneySignedBoundaryWindingTarget := by
  intro X _ _ _ _ β hβ B e he v c loop unitLoop E p Q τ hQ hNZ hC hLoop
  let σ : ActualBoundarySection β complexLens E := {
    value := fun u => Submodule.Quotient.mk (v (p u))
    continuous_value := hQ.comp (circleFrontier_continuous e he)
    nonzero := fun u => hNZ (p u) }
  have hRead (u : Circle) :
      (loop u).val = (τ ⟨boundaryBase E u,σ.value u⟩).2 :=
    (congrArg Subtype.val (hLoop u).1).trans (hC (p u))
  have hCriterion := boundaryExtensionObstructionTarget_holds β complexLens E τ
    (diskTrivialization_baseSet B) (diskTrivialization_linear B) σ
  have hByLoop : HasNonzeroExtension σ ↔ loop.Nullhomotopic := by
    constructor
    · intro h
      obtain ⟨other,hOther,hNull⟩ := hCriterion.mp h
      have hSame : other = loop := by
        apply ContinuousMap.ext
        intro u
        apply Subtype.ext
        exact (hOther u).trans (hRead u).symm
      exact hSame ▸ hNull
    · intro h
      exact hCriterion.mpr ⟨loop,hRead,h⟩
  obtain ⟨W⟩ := integerLoopTarget_holds loop
  have hW : W.value = integerWinding loop := by
    have hDis := W.lift_independent (realArgument loop) (realArgument_phase loop)
    rw [realArgument_endpoint,W.endpoint] at hDis
    have hFactor : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    exact_mod_cast (mul_left_cancel₀ hFactor hDis.symm)
  exact ⟨σ,W,fun u => ⟨rfl,hRead u,(hLoop u).2⟩,hW,hByLoop.trans W.null_iff⟩

end Poincare4D.ActualNativeWhitneySignedBoundaryWinding
#print axioms Poincare4D.ActualNativeWhitneySignedBoundaryWinding.nativeWhitneySignedBoundaryWindingTarget_holds
