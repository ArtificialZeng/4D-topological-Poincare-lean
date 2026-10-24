import CreaseRankCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SmoothCreaseRank
open Function

theorem creaseRankTarget_holds : creaseRankTarget := by
  refine ⟨?_, actualAffine_derivative_injective, ?_⟩
  · intro B y ha hk hB
    exact ⟨creaseMap_differentiableAt hB, creaseMap_derivative_injective ha hk hB⟩
  · intro B x ht0 ht1 hB
    exact actualCrease_differentiable_injective ht0 ht1 hB

/-- Literal raw consumer: both the original explicit map and affine-source
specialization retain only the frozen primitive hypotheses. -/
theorem creaseRank_raw :
    (∀ (B : ℝ × ℝ → ℝ) (y : ℝ × ℝ),
      y.1 ≠ 0 → 2 - 8 * y.1 ≠ 0 → DifferentiableAt ℝ B y →
      DifferentiableAt ℝ (creaseMap B) y ∧
        Injective (fderiv ℝ (creaseMap B) y)) ∧
    (∀ x : ℝ × ℝ, Injective (fderiv ℝ actualAffine x)) ∧
    (∀ (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ),
      (1 / 16 : ℝ) < x.1 → x.1 < 3 / 16 →
      DifferentiableAt ℝ B (actualAffine x) →
      DifferentiableAt ℝ (creaseMap B ∘ actualAffine) x ∧
        Injective (fderiv ℝ (creaseMap B ∘ actualAffine) x)) :=
  creaseRankTarget_holds

/-- A genuine instance at the original rectangle's center, with B identically zero. -/
theorem center_rank_witness :
    DifferentiableAt ℝ (creaseMap (fun _ => 0) ∘ actualAffine) (1/8,1/8) ∧
      Injective (fderiv ℝ (creaseMap (fun _ => 0) ∘ actualAffine) (1/8,1/8)) :=
  creaseRankTarget_holds.2.2 (fun _ => 0) (1/8,1/8)
    (by norm_num) (by norm_num) (differentiableAt_const 0)

end Poincare4D.ActualC3SmoothCreaseRank
#print axioms Poincare4D.ActualC3SmoothCreaseRank.creaseRankTarget_holds
#print axioms Poincare4D.ActualC3SmoothCreaseRank.creaseRank_raw
#print axioms Poincare4D.ActualC3SmoothCreaseRank.center_rank_witness
