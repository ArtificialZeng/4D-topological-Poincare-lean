import FiniteChartRegularMain
import AnnulusOneChartLocalization

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualChartTargetCoreClearing
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)
open ActualTerminalCompactChartCover (nativeBand)

/-- Clear the FIXED target core against ALL current arc points. No successful
intersection localization or exclusion of incoming shell points is assumed. -/
def targetCoreClearingTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (ι : Type) [Finite ι] (c : ι → ChartIndex n)
      (D : ι → Set ℝ) (f : ι → ℝ → Ambient)
      (i : ChartIndex n) (z : Ambient) (a b R ε : ℝ)
      (P : Set (FiniteKinkPlumbing.Space sign × FiniteKinkPlumbing.Space sign)),
      (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, f j '' D j ⊆ sourceSet (c j)) →
      0 < a → a < b → b < R → 0 < ε → closedBall z R ⊆ sourceSet i →
      IsCompact P → (∀ p ∈ P, p.1 ≠ p.2) →
      ∃ (ρ : Ambient → ℝ) (v : Ambient) (h : ℝ → Ambient ≃ₜ Ambient)
        (hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i)
        (hmem' : ∀ t (p : sourceSet i), (h t).symm (p : Ambient) ∈ sourceSet i)
        (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
        Cutoff ρ (closedBall z b) (ball z R) ∧ ‖v‖ < min ε (b-a) ∧
        IsotopyControl ρ (closedBall z b) (ball z R) v h ∧
        (∀ t p, H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient),hmem t p⟩) ∧
        (∀ t p, (H t).symm (chartMap sign i p) = chartMap sign i ⟨(h t).symm (p : Ambient),hmem' t p⟩) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => H p.1 p.2) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
        (∀ t, 1 ≤ t → H t = H 1) ∧
        IsCompact (chartMap sign i '' (Subtype.val ⁻¹' closedBall z R)) ∧
        (∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' closedBall z R) → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t, closure {x | H t x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' closedBall z R)) ∧
        (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t p, p ∈ P → H t p.1 ≠ p.2 ∧ (H t).symm p.1 ≠ p.2) ∧
        SmoothChartTransport sign H ∧
        (∀ t x, dist (h t x) x < min ε (b-a) ∧ dist ((h t).symm x) x < min ε (b-a)) ∧
        Disjoint
          (H 1 '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))))
          (range (nativeBand sign k r s) ∩ chartMap sign i '' (Subtype.val ⁻¹' closedBall z a))

end Poincare4D.ActualChartTargetCoreClearing
