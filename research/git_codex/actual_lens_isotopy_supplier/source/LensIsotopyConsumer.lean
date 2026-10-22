import LensIsotopySupplier
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology Manifold
open scoped Manifold ContDiff
namespace Poincare4D.ActualLensIsotopySupplier
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

def actualCompactChartIsotopyTarget : Prop :=
  ∀ {n : ℕ}
    (φ₀ φ₁ : PartialDiffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞)
    {ρ : ℝ} (hρ : 0 < ρ)
    (h₀ : closedBall (0 : Euc n) ρ ⊆ φ₀.source)
    (h₁ : closedBall (0 : Euc n) ρ ⊆ φ₁.source)
    {V : Set (Euc n)} (hV : IsOpen V)
    (hV₀ : φ₀ '' closedBall (0 : Euc n) ρ ⊆ V)
    (hV₁ : φ₁ '' closedBall (0 : Euc n) ρ ⊆ V)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • φ₀ 0 + t • φ₁ 0 ∈ V)
    (hori : 0 < (fderiv ℝ (φ₀ : Euc n → Euc n) 0).det *
      (fderiv ℝ (φ₁ : Euc n → Euc n) 0).det),
    ∃ J : ℝ → Diffeomorph 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (Euc n) (Euc n) ∞,
      ContDiff ℝ ∞ (fun q : ℝ × Euc n => J q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × Euc n => (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl 𝓘(ℝ, Euc n) (Euc n) ∞ ∧
      (∀ x ∈ closedBall (0 : Euc n) ρ, J 1 (φ₀ x) = φ₁ x) ∧
      ∃ K : Set (Euc n), IsCompact K ∧ K ⊆ V ∧
        ∀ t y, y ∉ K → J t y = y ∧ (J t).symm y = y

theorem exact_original_radius_consumer : actualCompactChartIsotopyTarget := by
  intro n φ₀ φ₁ ρ hρ h₀ h₁ V hV hV₀ hV₁ hseg hori
  exact DifferentialGeometry.Topology.Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius
    φ₀ φ₁ hρ h₀ h₁ hV hV₀ hV₁ hseg hori

end Poincare4D.ActualLensIsotopySupplier
#print axioms Poincare4D.ActualLensIsotopySupplier.exact_original_radius_consumer
