import FiniteChartRelativeMain

noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualFiniteChartRelativeAvoidance
attribute [local instance] blockTopology
open scoped ContDiff
open Set Metric
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy

/-- A smooth actual chart piece remains a finite union of smooth chart pieces
under the SAME all-time isotopy, without reparameterizing its source points. -/
def SmoothChartTransport {n : ℕ} (sign : Fin n → Bool)
    (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ChartIndex n) (D : Set E) (f : E → Ambient),
    IsCompact D → ContDiff ℝ ∞ f → f '' D ⊆ sourceSet j →
    ∃ (c : Bool → ChartIndex n) (A : Bool → Set E) (g : Bool → ℝ × E → Ambient),
      (⋃ b, A b) = D ∧ ∀ b, IsCompact (A b) ∧ ContDiff ℝ ∞ (g b) ∧
        ∀ (t : ℝ) (x : E), x ∈ A b →
          ∃ (hj : f x ∈ sourceSet j) (hc : g b (t,x) ∈ sourceSet (c b)),
            H t (chartMap sign j ⟨f x,hj⟩) = chartMap sign (c b) ⟨g b (t,x),hc⟩

def finiteChartRegularAvoidanceTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n)
    (ι κ : Type u) [Finite ι] [Finite κ]
    (a : ι → ℝ → Ambient) (I : ι → Set ℝ)
    (b : κ → ℝ × ℝ → Ambient) (J : κ → Set (ℝ × ℝ))
    (c : Ambient) (r R ε : ℝ)
    (P : Set (FiniteKinkPlumbing.Space sign × FiniteKinkPlumbing.Space sign)),
    IsCompact P → (∀ p ∈ P, p.1 ≠ p.2) → 0 < r → r < R → 0 < ε →
    closedBall c R ⊆ sourceSet i →
    (∀ j, IsCompact (I j)) → (∀ k, IsCompact (J k)) →
    (∀ j, DifferentiableOn ℝ (a j) (I j)) → (∀ k, DifferentiableOn ℝ (b k) (J k)) →
    (∀ j, a j '' I j ⊆ sourceSet i) → (∀ k, b k '' J k ⊆ sourceSet i) →
    (⋃ j, a j '' I j) ∩ (⋃ k, b k '' J k) ⊆ ball c r →
    ∃ (ρ : Ambient → ℝ) (v : Ambient) (h : ℝ → Ambient ≃ₜ Ambient)
      (hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i)
      (hmem' : ∀ t (p : sourceSet i), (h t).symm (p : Ambient) ∈ sourceSet i)
      (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
      Cutoff ρ (closedBall c r) (ball c R) ∧ ‖v‖ < ε ∧
      IsotopyControl ρ (closedBall c r) (ball c R) v h ∧
      (∀ t p, H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient),hmem t p⟩) ∧
      (∀ t p, (H t).symm (chartMap sign i p) = chartMap sign i ⟨(h t).symm (p : Ambient),hmem' t p⟩) ∧
      Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => H p.1 p.2) ∧
      Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (H p.1).symm p.2) ∧
      H 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
      (∀ t, 1 ≤ t → H t = H 1) ∧
      IsCompact (chartMap sign i '' (Subtype.val ⁻¹' closedBall c R)) ∧
      (∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' closedBall c R) → H t x = x ∧ (H t).symm x = x) ∧
      (∀ t, closure {x | H t x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' closedBall c R)) ∧
      (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → H t x = x ∧ (H t).symm x = x) ∧
      (∀ t (A : Set Ambient), A ⊆ sourceSet i →
        H t '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h t '' A))) ∧
      (∀ t p, p ∈ P → H t p.1 ≠ p.2 ∧ (H t).symm p.1 ≠ p.2) ∧
      SmoothChartTransport sign H ∧
      (∀ j k, Disjoint (H 1 '' (chartMap sign i '' (Subtype.val ⁻¹' (a j '' I j))))
        (chartMap sign i '' (Subtype.val ⁻¹' (b k '' J k))))
end Poincare4D.ActualFiniteChartRelativeAvoidance
