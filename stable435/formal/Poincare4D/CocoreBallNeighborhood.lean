import Poincare4D.CocoreHemisphereChart
import Poincare4D.CocoreBall

/-! A whole Euclidean ambient ball chart for each actual cut co-core foot.
The same sphereCocore is obtained on the complete closed unit ball, and the
open ball and boundary sphere have their actual ambient meanings in S3. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreBallNeighborhood
open Set Metric Topology
abbrev E3 := CocoreBall.E3
abbrev S3 := CocoreSphereChart.S3

def ambientCoordinates : E3 ≃ₜ (ℝ × ℂ) :=
  CocoreBall.ambientHomeomorph.symm.trans CocoreBall.linearCoordinates.symm

def chartHomeomorph (negative b : Bool) : E3 ≃ₜ CocoreSphereChart.targetHemisphere negative b :=
  ambientCoordinates.trans (CocoreSphereChart.chartHomeomorph negative b)

def ambientChart (negative b : Bool) (x : E3) : S3 := chartHomeomorph negative b x

theorem ambientChart_eq (negative b : Bool) (x : E3) :
    ambientChart negative b x = CocoreSphereChart.chart negative b (ambientCoordinates x) := rfl

theorem isOpenEmbedding_ambientChart (negative b : Bool) : IsOpenEmbedding (ambientChart negative b) :=
  (CocoreSphereChart.isOpenEmbedding_chart negative b).comp ambientCoordinates.isOpenEmbedding

theorem range_ambientChart (negative b : Bool) :
    range (ambientChart negative b) = CocoreSphereChart.targetHemisphere negative b := by
  rw [show ambientChart negative b = CocoreSphereChart.chart negative b ∘ ambientCoordinates from rfl,
    range_comp,ambientCoordinates.surjective.range_eq,image_univ,CocoreSphereChart.range_chart]

theorem coordinates_parameterization (x : closedBall (0:E3) 1) :
    ambientCoordinates (x:E3) =
      (((CocoreBall.parameterization x).1:ℝ),((CocoreBall.parameterization x).2:ℂ)) := by
  have h := congrArg (fun p : closedBall (0:E3) 1 => (p:E3)) (CocoreBall.homeomorph_parameterization x)
  change CocoreBall.ambientHomeomorph
    (CocoreBall.linearCoordinates (((CocoreBall.parameterization x).1:ℝ),
      ((CocoreBall.parameterization x).2:ℂ))) = (x:E3) at h
  have he := congrArg ambientCoordinates h
  change CocoreBall.linearCoordinates.symm (CocoreBall.ambientHomeomorph.symm
    (CocoreBall.ambientHomeomorph (CocoreBall.linearCoordinates _))) = ambientCoordinates (x:E3) at he
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at he
  exact he.symm

/-- The entire closed ball, with the same canonical foot parameterization. -/
theorem ambientChart_restrict (negative b : Bool) (x : closedBall (0:E3) 1) :
    ambientChart negative b (x:E3) =
      CutParentCocore.sphereCocore negative b (CocoreBall.parameterization x) := by
  rw [ambientChart_eq,coordinates_parameterization,CocoreSphereChart.chart_restrict_cocore]

def foot (negative b : Bool) : Set S3 := range (CutParentCocore.sphereCocore negative b)

theorem image_closedBall (negative b : Bool) :
    ambientChart negative b '' closedBall (0:E3) 1 = foot negative b := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨CocoreBall.parameterization ⟨x,hx⟩,(ambientChart_restrict negative b ⟨x,hx⟩).symm⟩
  · rintro ⟨q,rfl⟩
    refine ⟨(CocoreBall.homeomorph q:E3),(CocoreBall.homeomorph q).property,?_⟩
    rw [ambientChart_restrict,CocoreBall.parameterization_homeomorph]

theorem isCompact_foot (negative b : Bool) : IsCompact (foot negative b) := by
  rw [← image_closedBall]
  exact (isCompact_closedBall (0:E3) 1).image
    (isOpenEmbedding_ambientChart negative b).continuous

theorem isClosed_foot (negative b : Bool) : IsClosed (foot negative b) :=
  (isCompact_foot negative b).isClosed

theorem preimage_foot (negative b : Bool) :
    ambientChart negative b ⁻¹' foot negative b = closedBall (0:E3) 1 := by
  rw [← image_closedBall,(isOpenEmbedding_ambientChart negative b).injective.preimage_image]

theorem preimage_interior_foot (negative b : Bool) :
    ambientChart negative b ⁻¹' interior (foot negative b) = ball (0:E3) 1 := by
  rw [(isOpenEmbedding_ambientChart negative b).isOpenMap.preimage_interior_eq_interior_preimage
      (isOpenEmbedding_ambientChart negative b).continuous,
    preimage_foot,interior_closedBall (0:E3) (by norm_num : (1:ℝ) ≠ 0)]

/-- This interior is in the whole S3, not merely in the chart range. -/
theorem image_openBall (negative b : Bool) :
    ambientChart negative b '' ball (0:E3) 1 = interior (foot negative b) := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hm : x ∈ ambientChart negative b ⁻¹' interior (foot negative b) := by
      rw [preimage_interior_foot]
      exact hx
    exact hm
  · intro hp
    obtain ⟨x,hx,hxp⟩ := (show p ∈ ambientChart negative b '' closedBall (0:E3) 1 from
      (image_closedBall negative b).symm ▸ interior_subset hp)
    refine ⟨x,?_,hxp⟩
    have hm : x ∈ ambientChart negative b ⁻¹' interior (foot negative b) := by
      change ambientChart negative b x ∈ interior (foot negative b)
      rw [hxp]
      exact hp
    rw [preimage_interior_foot] at hm
    exact hm

/-- Compactness of the complete closed image excludes additional frontier
points at the boundary of the open hemisphere range. -/
theorem image_sphere (negative b : Bool) :
    ambientChart negative b '' sphere (0:E3) 1 = frontier (foot negative b) := by
  rw [← closedBall_sdiff_ball,image_sdiff (isOpenEmbedding_ambientChart negative b).injective,
    image_closedBall,image_openBall,(isClosed_foot negative b).frontier_eq]

theorem preimage_frontier_foot (negative b : Bool) :
    ambientChart negative b ⁻¹' frontier (foot negative b) = sphere (0:E3) 1 := by
  rw [← image_sphere,(isOpenEmbedding_ambientChart negative b).injective.preimage_image]

end Poincare4D.CocoreBallNeighborhood
