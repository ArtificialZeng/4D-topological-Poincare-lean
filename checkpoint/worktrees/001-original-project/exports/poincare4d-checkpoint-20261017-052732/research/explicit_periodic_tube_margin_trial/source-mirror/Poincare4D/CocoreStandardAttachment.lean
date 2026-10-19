import Poincare4D.CocorePuncturedChart
import Poincare4D.SphereDiskExtension
import Poincare4D.FlatFaceSphereChart
import Poincare4D.CocoreCylinderCoordinates

/-! Straightening the actual entire attaching disk to the complete upper
face, retaining every complex normal parameter. All chart and extension
premises are discharged by the actual constructions. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreStandardAttachment
open Set Metric Topology unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge
abbrev Disk (negative:Bool) := closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)
abbrev Ball := closedBall (0:CocoreBall.E3) 1

theorem exists_ballComparison (negative:Bool) :
    ∃J:Ball ≃ₜ Ball, ∀w:Disk negative,
      J (CocoreBall.homeomorph (tubeCutDisk negative w)) =
        CocoreBall.homeomorph (CocoreFlatFaceChart.upperFace
          (ExplicitPeriodicTube.radius_pos negative) w).val := by
  let hδ := ExplicitPeriodicTube.radius_pos negative
  obtain ⟨J,hJ,_⟩ := SphereDiskExtension.exists_ball_homeomorph_between_charts
    CocorePuncturedChart.pole CocoreFlatFaceChart.lowerPole
    CocorePuncturedChart.chart (CocoreFlatFaceChart.chart hδ) hδ
    (CocorePuncturedChart.closedBall_subset_source negative)
    (CocoreFlatFaceChart.closedBall_subset_chart_source hδ)
    (by
      intro x hx h
      exact CocorePuncturedChart.pole_not_mem_image_closedBall negative ⟨x,hx,h⟩)
    (by
      intro x _ h
      exact CocoreFlatFaceChart.sphereChart_ne_lowerPole hδ x
        ((CocoreFlatFaceChart.chart_apply hδ x).symm.trans h))
  refine ⟨J,?_⟩
  intro w
  let x := CocorePuncturedChart.coordinates (w:Plane)
  have hx : x ∈ closedBall (0:CocorePuncturedChart.E2) (ExplicitPeriodicTube.radius negative) := by
    rw [mem_closedBall_zero_iff,CocorePuncturedChart.coordinates.norm_map]
    exact mem_closedBall_zero_iff.mp w.property
  have he : (⟨CocorePuncturedChart.chart x,
      sphere_subset_closedBall (CocorePuncturedChart.chart x).property⟩:Ball) =
      CocoreBall.homeomorph (tubeCutDisk negative w) :=
    Subtype.ext (CocorePuncturedChart.chart_disk negative w)
  have hf : (⟨CocoreFlatFaceChart.chart hδ x,
      sphere_subset_closedBall (CocoreFlatFaceChart.chart hδ x).property⟩:Ball) =
      CocoreBall.homeomorph (CocoreFlatFaceChart.upperFace hδ w).val := by
    apply Subtype.ext
    have h := CocoreFlatFaceChart.chart_closedDisk hδ w
    exact congrArg (fun p:CocoreFlatFaceChart.S2 => (p:CocoreBall.E3)) h
  exact (congrArg J he).symm.trans ((hJ x hx).trans hf)

def ballComparison (negative:Bool) : Ball ≃ₜ Ball :=
  Classical.choose (exists_ballComparison negative)

theorem ballComparison_disk (negative:Bool) (w:Disk negative) :
    ballComparison negative (CocoreBall.homeomorph (tubeCutDisk negative w)) =
      CocoreBall.homeomorph (CocoreFlatFaceChart.upperFace
        (ExplicitPeriodicTube.radius_pos negative) w).val :=
  Classical.choose_spec (exists_ballComparison negative) w

/-- Actual whole co-core self-homeomorphism, with its attaching disk
mapped to the entire upper face with the original parameter unchanged. -/
def straighten (negative:Bool) : Cocore ≃ₜ Cocore :=
  (CocoreBall.homeomorph.trans (ballComparison negative)).trans CocoreBall.parameterization

theorem straighten_disk (negative:Bool) (w:Disk negative) :
    straighten negative (tubeCutDisk negative w) =
      (CocoreFlatFaceChart.upperFace (ExplicitPeriodicTube.radius_pos negative) w).val := by
  change CocoreBall.parameterization
    (ballComparison negative (CocoreBall.homeomorph (tubeCutDisk negative w))) = _
  rw [ballComparison_disk,CocoreBall.parameterization_homeomorph]

/-- Complete cylinder coordinates for the actual marked attaching pair. -/
def normalized (negative:Bool) : Cocore ≃ₜ I × Disk negative :=
  (straighten negative).trans
    (CocoreCylinderCoordinates.homeomorph (ExplicitPeriodicTube.radius_pos negative))

theorem normalized_disk (negative:Bool) (w:Disk negative) :
    normalized negative (tubeCutDisk negative w) = (1,w) := by
  change CocoreCylinderCoordinates.homeomorph (ExplicitPeriodicTube.radius_pos negative)
    (straighten negative (tubeCutDisk negative w)) = (1,w)
  apply (CocoreCylinderCoordinates.homeomorph (ExplicitPeriodicTube.radius_pos negative)).symm.injective
  rw [Homeomorph.symm_apply_apply,straighten_disk]
  apply Prod.ext
  · apply Subtype.ext
    exact (CocoreCylinderCoordinates.homeomorph_symm_upper_height
      (ExplicitPeriodicTube.radius_pos negative) w).symm
  · apply Subtype.ext
    rfl

theorem normalized_symm_upper (negative:Bool) (w:Disk negative) :
    (normalized negative).symm (1,w) = tubeCutDisk negative w := by
  rw [←normalized_disk,Homeomorph.symm_apply_apply]

theorem normalized_mem_upper_iff (negative:Bool) (p:Cocore) :
    (normalized negative p).1 = 1 ↔ p ∈ range (tubeCutDisk negative) := by
  constructor
  · intro hp
    refine ⟨(normalized negative p).2,?_⟩
    apply (normalized negative).injective
    rw [normalized_disk]
    exact Prod.ext hp.symm rfl
  · rintro ⟨w,rfl⟩
    rw [normalized_disk]

theorem image_attaching_disk (negative:Bool) :
    normalized negative '' range (tubeCutDisk negative) =
      {p:I × Disk negative | p.1 = 1} := by
  ext p
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    rw [normalized_disk]
    rfl
  · intro hp
    exact ⟨tubeCutDisk negative p.2,mem_range_self p.2,
      (normalized_disk negative p.2).trans (Prod.ext hp.symm rfl)⟩

end Poincare4D.CocoreStandardAttachment
