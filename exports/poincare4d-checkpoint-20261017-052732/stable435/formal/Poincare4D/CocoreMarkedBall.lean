import Poincare4D.CocorePuncturedChart
import Poincare4D.SphereDiskExtension

/-! A genuine marked three-ball parameterization of the actual co-core.
Every original closed cut-tube disk parameter is retained pointwise. All
extension hypotheses are discharged by the actual omitted-pole chart. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreMarkedBall
open Set Metric Topology ContinuousMap
open GlobalSelfPlumbing ActualParentKirbyBridge

abbrev Ball := closedBall (0:CocoreBall.E3) 1
abbrev Disk (negative : Bool) := closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)

/-- The source disk uses one fixed actual stereographic pole and the same
ordered complex linear isometry as the actual target chart. -/
def standardSphereDisk (negative : Bool) : C(Disk negative,CocorePuncturedChart.S2) :=
  ⟨fun w => (SphereDiskExtension.chart CocorePuncturedChart.pole).symm
      (CocorePuncturedChart.coordinates (w:Plane)),
    (SphereDiskExtension.isOpenEmbedding_inverse CocorePuncturedChart.pole).continuous.comp
      (CocorePuncturedChart.coordinates.continuous.comp continuous_subtype_val)⟩

def standardDisk (negative : Bool) : C(Disk negative,Ball) :=
  ⟨fun w => ⟨standardSphereDisk negative w,
      sphere_subset_closedBall (standardSphereDisk negative w).property⟩,
    (continuous_subtype_val.comp (standardSphereDisk negative).continuous).subtype_mk _⟩

@[simp] theorem standardDisk_coe (negative : Bool) (w : Disk negative) :
    (standardDisk negative w : CocoreBall.E3) = (standardSphereDisk negative w : CocoreBall.E3) := rfl

theorem standardDisk_mem_sphere (negative : Bool) (w : Disk negative) :
    (standardDisk negative w : CocoreBall.E3) ∈ sphere (0:CocoreBall.E3) 1 :=
  (standardSphereDisk negative w).property

theorem isClosedEmbedding_standardDisk (negative : Bool) : IsClosedEmbedding (standardDisk negative) := by
  apply (standardDisk negative).continuous.isClosedEmbedding
  intro w v h
  apply Subtype.ext
  apply CocorePuncturedChart.coordinates.injective
  apply (SphereDiskExtension.isOpenEmbedding_inverse CocorePuncturedChart.pole).injective
  exact Subtype.ext (congrArg (fun p : Ball => (p:CocoreBall.E3)) h)

/-- No chart, source, avoidance or comparison homeomorphism is supplied as
an input: each is obtained from the actual preceding construction. -/
theorem exists_ballComparison (negative : Bool) :
    ∃J:Ball ≃ₜ Ball,
      ∀w:Disk negative, J (standardDisk negative w) = CocoreBall.homeomorph (tubeCutDisk negative w) := by
  obtain ⟨J,hJ,_⟩ := SphereDiskExtension.exists_ball_homeomorph
    CocorePuncturedChart.pole CocorePuncturedChart.pole CocorePuncturedChart.chart
    (ExplicitPeriodicTube.radius_pos negative)
    (CocorePuncturedChart.closedBall_subset_source negative) (by
      intro x hx h
      exact CocorePuncturedChart.pole_not_mem_image_closedBall negative ⟨x,hx,h⟩)
  refine ⟨J,?_⟩
  intro w
  have hx : CocorePuncturedChart.coordinates (w:Plane) ∈
      closedBall (0:CocorePuncturedChart.E2) (ExplicitPeriodicTube.radius negative) := by
    rw [mem_closedBall_zero_iff,CocorePuncturedChart.coordinates.norm_map]
    exact mem_closedBall_zero_iff.mp w.property
  exact (hJ (CocorePuncturedChart.coordinates (w:Plane)) hx).trans
    (Subtype.ext (CocorePuncturedChart.chart_disk negative w))

def ballComparison (negative : Bool) : Ball ≃ₜ Ball :=
  Classical.choose (exists_ballComparison negative)

theorem ballComparison_disk (negative : Bool) (w : Disk negative) :
    ballComparison negative (standardDisk negative w) = CocoreBall.homeomorph (tubeCutDisk negative w) :=
  Classical.choose_spec (exists_ballComparison negative) w

theorem ballComparison_symm_disk (negative : Bool) (w : Disk negative) :
    (ballComparison negative).symm (CocoreBall.homeomorph (tubeCutDisk negative w)) = standardDisk negative w := by
  rw [←ballComparison_disk,Homeomorph.symm_apply_apply]

/-- A fully marked actual co-core ball, not just an equality of disk images. -/
def markedBall (negative : Bool) : Ball ≃ₜ Cocore :=
  (ballComparison negative).trans CocoreBall.parameterization

theorem markedBall_disk (negative : Bool) (w : Disk negative) :
    markedBall negative (standardDisk negative w) = tubeCutDisk negative w := by
  change CocoreBall.parameterization (ballComparison negative (standardDisk negative w)) = _
  rw [ballComparison_disk,CocoreBall.parameterization_homeomorph]

theorem markedBall_symm_disk (negative : Bool) (w : Disk negative) :
    (markedBall negative).symm (tubeCutDisk negative w) = standardDisk negative w := by
  rw [←markedBall_disk,Homeomorph.symm_apply_apply]

theorem image_standardDisk (negative : Bool) :
    markedBall negative '' range (standardDisk negative) = range (tubeCutDisk negative) := by
  ext p
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,(markedBall_disk negative w).symm⟩
  · rintro ⟨w,rfl⟩
    exact ⟨standardDisk negative w,mem_range_self w,markedBall_disk negative w⟩

theorem preimage_tubeCutDisk (negative : Bool) :
    markedBall negative ⁻¹' range (tubeCutDisk negative) = range (standardDisk negative) := by
  ext p
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(markedBall negative).injective ((markedBall_disk negative w).trans hw)⟩
  · rintro ⟨w,rfl⟩
    exact ⟨w,(markedBall_disk negative w).symm⟩

theorem markedBall_disk_mem_boundary (negative : Bool) (w : Disk negative) :
    markedBall negative (standardDisk negative w) ∈ CocoreBall.boundarySet := by
  rw [markedBall_disk]
  exact CocoreBall.tubeCutDisk_boundary negative w

theorem range_standardDisk_subset_sphere (negative : Bool) :
    range (standardDisk negative) ⊆ {p:Ball | (p:CocoreBall.E3) ∈ sphere (0:CocoreBall.E3) 1} := by
  rintro _ ⟨w,rfl⟩
  exact standardDisk_mem_sphere negative w

theorem image_standardDisk_subset_boundary (negative : Bool) :
    markedBall negative '' range (standardDisk negative) ⊆ CocoreBall.boundarySet := by
  rw [image_standardDisk]
  exact CocoreBall.range_tubeCutDisk_subset_boundary negative

end Poincare4D.CocoreMarkedBall
