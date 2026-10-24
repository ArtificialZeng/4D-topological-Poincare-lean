import NativeCoreStep
import FiniteNativeBandCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeMultibandAvoidance
open ActualNativeFiniteAvoidance
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualTerminalCompactChartCover (nativeBand)

/-- Simultaneous original finite arc/multi-annulus clearing in any allowed open region, without
an input cover, successful local moves or a supplied general-position output. -/
def nativeMultibandAvoidanceTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (κ : Type) [Finite κ] (k : κ → Fin n) (r s : κ → I),
    (∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1) →
    ∀ (ι : Type) [Finite ι] (c : ι → ChartIndex n)
      (D : ι → Set ℝ) (f : ι → ℝ → Ambient)
      (U : Set (FiniteKinkPlumbing.Space sign)),
      (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, f j '' D j ⊆ sourceSet (c j)) → IsOpen U →
      ((⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∩
        (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ⊆ U) →
      ∃ (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign)
        (K : Set (FiniteKinkPlumbing.Space sign)),
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => H p.1 p.2) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
        (∀ t, 1 ≤ t → H t = H 1) ∧ IsCompact K ∧ K ⊆ U ∧
        (∀ t x, x ∉ K → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t, closure {x | H t x ≠ x} ⊆ K) ∧
        (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → H t x = x ∧ (H t).symm x = x) ∧
        Disjoint
          (H 1 '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))))
          (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ∧
        CurveImage sign (H 1 '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))))

end Poincare4D.ActualNativeMultibandAvoidance
