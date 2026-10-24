import NativeFiniteAvoidanceMain

/-! Review probe (no receipt) of root 87965154a.
1. The cached `blockTopology` IS the canonical quotient topology (definitional), so no alternate topology is used.
2. Nonvacuity / minimal inputs: with `U := univ` the REAL producer clears ANY finite compact smooth original arc family
   off the WHOLE native band, using only the arc data. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.NativeClearingReviewProbe
open Set unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)

example {n : ℕ} (sign : Fin n → Bool) :
    ActualFiniteChartRelativeAvoidance.blockTopology sign =
      (inferInstance : TopologicalSpace (FiniteKinkPlumbing.Space sign)) := rfl

theorem clears_with_univ {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (r s : I)
    (hr : 0 < (r : ℝ)) (hrs : r < s) (hs : (s : ℝ) < 1)
    (ι : Type) [Finite ι] (c : ι → ChartIndex n) (D : ι → Set ℝ) (f : ι → ℝ → Ambient)
    (hD : ∀ j, IsCompact (D j)) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hfs : ∀ j, f j '' D j ⊆ sourceSet (c j)) :
    ∃ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
      H 0 = Homeomorph.refl _ ∧
      (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → H t x = x ∧ (H t).symm x = x) ∧
      Disjoint (H 1 '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))))
        (range (nativeBand sign k r s)) := by
  obtain ⟨H, K, -, -, h0, -, -, -, -, -, hbd, hdis⟩ :=
    ActualNativeFiniteAvoidance.nativeFiniteAvoidanceTarget_holds n sign k r s hr hrs hs ι c D f univ
      hD hf hfs isOpen_univ (subset_univ _)
  exact ⟨H, h0, hbd, hdis⟩

end Poincare4D.NativeClearingReviewProbe

#print axioms Poincare4D.NativeClearingReviewProbe.clears_with_univ
