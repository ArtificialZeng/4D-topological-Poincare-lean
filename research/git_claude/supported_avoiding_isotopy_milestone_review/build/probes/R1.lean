import FiniteChartAvoidanceMain

/-! Review probe (no receipt). Two concrete doubts on root `9fa54d4a3`:
1. The norm the consumer uses on `Ambient = ℂ × ℂ` is the product sup norm, and `Ambient` has no
   `InnerProductSpace ℝ` instance (so no invalid inner-product product norm is involved).
2. The frozen consumer states only `H 0 = refl`. Check that `∀ t ≤ 0, H t = refl` FOLLOWS from its
   other outputs (marking + support) and the local `IsotopyControl` clause. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.SupportedAvoidingIsotopyReviewProbe
open Set Metric
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy ActualFiniteChartAvoidingIsotopy

example : Ambient = (ℂ × ℂ) := rfl

example (p : Ambient) : ‖p‖ = max ‖p.1‖ ‖p.2‖ := Prod.norm_def p

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let ty ← Term.elabType (← `(InnerProductSpace ℝ Ambient))
  match ← synthInstance? ty with
  | some _ => throwError "UNEXPECTED: InnerProductSpace ℝ Ambient instance found"
  | none => logInfo "NO_INNER_PRODUCT_INSTANCE_ON_AMBIENT"

/-- Nonpositive-time identity of the quotient isotopy, from marking + support + local identity. -/
theorem nonpos_refl {n : ℕ} {sign : Fin n → Bool} {i : ChartIndex n} {K : Set Ambient}
    {h : ℝ → Ambient ≃ₜ Ambient} {hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i}
    {H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign}
    (hmark : ∀ t p, H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient), hmem t p⟩)
    (hfix : ∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H t x = x ∧ (H t).symm x = x)
    (hzero : ∀ t ≤ 0, h t = Homeomorph.refl Ambient) :
    ∀ t ≤ 0, H t = Homeomorph.refl (FiniteKinkPlumbing.Space sign) := by
  intro t ht
  ext x
  by_cases hx : x ∈ range (chartMap sign i)
  · obtain ⟨p, rfl⟩ := hx
    rw [hmark t p]
    change chartMap sign i ⟨h t (p : Ambient), hmem t p⟩ = chartMap sign i p
    congr 1
    apply Subtype.ext
    change h t (p : Ambient) = (p : Ambient)
    rw [hzero t ht]
    rfl
  · exact (hfix t x (fun hx' => hx (image_subset_range _ _ hx'))).1

/-- Applied to the REAL producer: the produced quotient isotopy is the identity for all `t ≤ 0`. -/
theorem produced_nonpos_refl : ∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n)
    (ι κ : Type) [Finite ι] [Finite κ]
    (a : ι → ℝ → Ambient) (I : ι → Set ℝ) (b : κ → ℝ × ℝ → Ambient) (J : κ → Set (ℝ × ℝ))
    (c : Ambient) (r R ε : ℝ), 0 < r → r < R → 0 < ε →
    closedBall c R ⊆ sourceSet i →
    (∀ j, IsCompact (I j)) → (∀ k, IsCompact (J k)) →
    (∀ j, DifferentiableOn ℝ (a j) (I j)) → (∀ k, DifferentiableOn ℝ (b k) (J k)) →
    (∀ j, a j '' I j ⊆ sourceSet i) → (∀ k, b k '' J k ⊆ sourceSet i) →
    (⋃ j, a j '' I j) ∩ (⋃ k, b k '' J k) ⊆ ball c r →
    ∃ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
      (∀ t ≤ 0, H t = Homeomorph.refl _) ∧ (∀ t, 1 ≤ t → H t = H 1) ∧
      ∀ j k, Disjoint (H 1 '' (chartMap sign i '' (Subtype.val ⁻¹' (a j '' I j))))
        (chartMap sign i '' (Subtype.val ⁻¹' (b k '' J k))) := by
  intro n sign i ι κ _ _ a I b J c r R ε hr hR hε hball hI hJ ha hb hAs hBs hloc
  obtain ⟨ρ, v, h, hmem, hmem', H, hρ, hv, hiso, hmark, hmark', hcont, hcont', hzero, htail, hcomp,
    hfix, hclosure, hbd, himage, hdis⟩ :=
    finiteChartAvoidanceTarget_holds.{0} n sign i ι κ a I b J c r R ε hr hR hε hball hI hJ ha hb
      hAs hBs hloc
  exact ⟨H, nonpos_refl hmark hfix hiso.2.1, htail, hdis⟩

end Poincare4D.SupportedAvoidingIsotopyReviewProbe

#print axioms Poincare4D.SupportedAvoidingIsotopyReviewProbe.produced_nonpos_refl
