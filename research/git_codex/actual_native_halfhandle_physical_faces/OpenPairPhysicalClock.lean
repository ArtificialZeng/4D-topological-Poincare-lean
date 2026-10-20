import PhysicalClockFaces
import ActualOpenHalfhandleFootPairChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeHalfhandlePhysicalFaces
open ProperCobordism NativeSmoothEndCollar NativeArcNormalLift
  ActualOpenHalfhandleFootPairChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}
  {old : PartialDiffeomorph arcEndModel endModel ArcEndParameters
    (CappedCylinder (U : Set P)) ∞}
  {A : Set (CappedCylinder (U : Set P))} {r c : ℝ}

/-- An actual old target restriction is retained by composition with the
true inverse coordinate chart on the whole new open source. -/
theorem neighborhood_on_pair (O : Set (CappedCylinder (U : Set P)))
    (hO : ∀ z ∈ old.source, old z ∈ O)
    (B : OpenFootPairChart old A r c) (z : ArcEndParameters) (hz : z ∈ B.chart.source) :
    B.chart z ∈ O := by
  have hz' : z ∈ (B.coordinates.symm.trans old).source := by
    rwa [← B.chart_eq]
  have hin : B.coordinates.symm z ∈ old.source :=
    B.source_old (B.coordinates.map_target hz'.1)
  rw [B.chart_eq]
  exact hO _ hin

namespace Bottom

/-- The unchanged inverse native label transfers the exact original W-clock. -/
theorem clock_on_pair {κ : ℝ}
    (hclock : ∀ z : ArcEndParameters, ((old z).val.2 : ℝ) = κ * (z.2 : ℝ))
    (B : OpenFootPairChart old A r c) (z : ArcEndParameters) (hz : z ∈ B.chart.source) :
    ((B.chart z).val.2 : ℝ) = κ * (z.2 : ℝ) := by
  have hz' : z ∈ (B.coordinates.symm.trans old).source := by
    rwa [← B.chart_eq]
  rw [B.chart_eq]
  change ((old (B.coordinates.symm z)).val.2 : ℝ) = κ * (z.2 : ℝ)
  rw [hclock, (B.inverse_labels z hz'.1).2]

/-- The actual physical bottom face is exactly native clock zero, and the
opposite physical top is absent throughout the true open chart source. -/
theorem faces_on_pair {κ : ℝ} (hκpos : 0 < κ) (hκone : κ < 1)
    (hclock : ∀ z : ArcEndParameters, ((old z).val.2 : ℝ) = κ * (z.2 : ℝ))
    (B : OpenFootPairChart old A r c) (z : ArcEndParameters) (hz : z ∈ B.chart.source) :
    (B.chart z ∈ range (bottom (U : Set P)) ↔ z.2 = 0) ∧
      B.chart z ∉ range (top (U : Set P)) := by
  have ht := clock_on_pair hclock B z hz
  have hsmall : κ * (z.2 : ℝ) < 1 :=
    (mul_le_of_le_one_right hκpos.le z.2.property.2).trans_lt hκone
  constructor
  · rw [mem_bottom_iff_clock_zero, ht]
    constructor
    · intro h
      apply Subtype.ext
      exact (mul_eq_zero.mp h).resolve_left hκpos.ne'
    · intro h
      rw [h]
      exact mul_zero _
  · rw [mem_top_iff_clock_one, ht]
    exact ne_of_lt hsmall

end Bottom

namespace Top

theorem clock_on_pair {κ : ℝ}
    (hclock : ∀ z : ArcEndParameters, ((old z).val.2 : ℝ) = 1 - κ * (z.2 : ℝ))
    (B : OpenFootPairChart old A r c) (z : ArcEndParameters) (hz : z ∈ B.chart.source) :
    ((B.chart z).val.2 : ℝ) = 1 - κ * (z.2 : ℝ) := by
  have hz' : z ∈ (B.coordinates.symm.trans old).source := by
    rwa [← B.chart_eq]
  rw [B.chart_eq]
  change ((old (B.coordinates.symm z)).val.2 : ℝ) = 1 - κ * (z.2 : ℝ)
  rw [hclock, (B.inverse_labels z hz'.1).2]

/-- The actual physical top face is exactly native clock zero, and no point
of the new whole open source reaches the opposite physical bottom. -/
theorem faces_on_pair {κ : ℝ} (hκpos : 0 < κ) (hκone : κ < 1)
    (hclock : ∀ z : ArcEndParameters, ((old z).val.2 : ℝ) = 1 - κ * (z.2 : ℝ))
    (B : OpenFootPairChart old A r c) (z : ArcEndParameters) (hz : z ∈ B.chart.source) :
    (B.chart z ∈ range (top (U : Set P)) ↔ z.2 = 0) ∧
      B.chart z ∉ range (bottom (U : Set P)) := by
  have ht := clock_on_pair hclock B z hz
  have hsmall : κ * (z.2 : ℝ) < 1 :=
    (mul_le_of_le_one_right hκpos.le z.2.property.2).trans_lt hκone
  constructor
  · rw [mem_top_iff_clock_one, ht]
    constructor
    · intro h
      apply Subtype.ext
      exact (mul_eq_zero.mp (show κ * (z.2 : ℝ) = 0 by linarith)).resolve_left hκpos.ne'
    · intro h
      rw [h]
      norm_num
  · rw [mem_bottom_iff_clock_zero, ht]
    exact ne_of_gt (by linarith : 0 < 1 - κ * (z.2 : ℝ))

end Top
end Poincare4D.ActualNativeHalfhandlePhysicalFaces
