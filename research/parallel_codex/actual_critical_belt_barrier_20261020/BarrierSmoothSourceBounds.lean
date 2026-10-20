import OriginalChartBallBarrier

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalBeltBarrier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres ActualCriticalSurgeryComplement

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- The entire compact model carrier is strictly inside the ORIGINAL smooth
chart ball; the sup norm and Euclidean Morse norm are related by an inequality. -/
theorem barrier_model_subset_smoothBall (D : MorseChart n k hk c I f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D) :
    modelClosedBall n (barrierRadius D ρ) ⊆ ball (0 : MorseModel n) D.smoothRadius := by
  intro y hy
  rw [mem_ball,dist_zero_right]
  exact ((supNorm_le_morseNorm y).trans hy).trans_lt
    (barrierRadius_lt_chart_radii D hρ hρr).2

theorem barrier_carrier_subset_smooth_image (D : MorseChart n k hk c I f) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < handleRadius D) :
    closedChartBall D (barrierRadius D ρ) ⊆ D.χ '' ball (0 : MorseModel n) D.smoothRadius :=
  image_mono (barrier_model_subset_smoothBall D hρ hρr)

theorem barrier_carrier_nonempty (D : MorseChart n k hk c I f) (ρ : ℝ) :
    (closedChartBall D (barrierRadius D ρ)).Nonempty := by
  refine ⟨D.χ 0,0,?_,rfl⟩
  change morseNorm n 0 ≤ barrierRadius D ρ
  simpa [morseNorm] using (barrierRadius_pos D ρ).le

/-- The original attaching circle is genuinely resident inside the barrier
carrier, with the SAME original attaching energy and zero-section map. -/
theorem attachingSphere_range_subset_barrierCarrier (D : MorseChart n k hk c I f) (ρ : ℝ) :
    range (fun v : CellBoundary k => (attachingSphereAt D v).val) ⊆
      closedChartBall D (barrierRadius D ρ) := by
  rintro _ ⟨v,rfl⟩
  change (attachingSphereAt D v).val ∈ closedChartBall D (barrierRadius D ρ)
  refine ⟨attachingModelPoint hk (attachingNormalScale D) 0 v,?_,
    congrArg Subtype.val (attachingTube_zero_section D v)⟩
  change morseNorm n (attachingModelPoint hk (attachingNormalScale D) 0 v) ≤ barrierRadius D ρ
  have hn := attachingModelPoint_norm_sq hk (attachingNormalScale D) 0 v
  rw [attachingNormalScale_sq,norm_zero] at hn
  have hs := barrierRadius_sq D ρ
  have hpos := barrierRadius_pos D ρ
  have hnonneg : 0 ≤ morseNorm n (attachingModelPoint hk (attachingNormalScale D) 0 v) := norm_nonneg _
  nlinarith [sq_nonneg ρ]

end Poincare4D.ActualCriticalBeltBarrier
