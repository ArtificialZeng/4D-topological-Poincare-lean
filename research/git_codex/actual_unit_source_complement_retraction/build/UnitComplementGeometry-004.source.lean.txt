import UnitComplementTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourceComplementRetraction
open Set Function Filter Metric Topology
open scoped Classical
lemma rectangle_eq : rectangle=ActualThreeSideFrameExtension.Rectangle := rfl
namespace HP
open ActualLensSourceComplementRetraction
lemma point_mem_rectangle (q : HalfPlane) (hq : q.val∈rectangle) :
    halfPoint q∈rectangle := by
  rw [rectangle_eq] at hq ⊢
  rw [halfPoint,ite_eq_left hq]
  exact ActualThreeSideFrameExtension.retractPoint_mem ⟨q.val,hq⟩
lemma point_nonnegative (q : HalfPlane) : 0≤(halfPoint q).2 := by
  by_cases hq : q.val∈rectangle
  · exact (point_mem_rectangle q hq).2.1
  · simp only [halfPoint,show q.val∉ActualThreeSideFrameExtension.Rectangle from hq,ite_false]
    exact q.property
end HP
open ActualLensSourceComplementRetraction
variable (P : OpenPartialHomeomorph Plane ℂ)
  (hrect : rectangle⊆P.source)
  (hside : ∀ q∈P.source,P q∈UnitDisk ↔ 0≤q.2)

abbrev SourceDisk : Set UnitDisk := {z | z.val∈P.target}
def halfInverse (z : SourceDisk P) : HalfPlane :=
  ⟨P.symm z.val.val,(hside _ (P.map_target z.property)).mp (by
    rw [P.right_inv z.property];exact z.val.property)⟩
lemma continuous_halfInverse : Continuous (halfInverse P hside) := by
  apply Continuous.subtype_mk
  exact P.symm.continuousOn.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun z=>z.property)
include hrect in
lemma half_source (z : SourceDisk P) : halfPoint (halfInverse P hside z)∈P.source := by
  by_cases hq : (halfInverse P hside z).val∈rectangle
  · exact hrect (HP.point_mem_rectangle _ hq)
  · change (if (halfInverse P hside z).val∈ActualThreeSideFrameExtension.Rectangle then
      innerPoint (halfInverse P hside z).val else (halfInverse P hside z).val)∈P.source
    rw [←rectangle_eq,ite_eq_right hq]
    exact P.map_target z.property
def insidePoint (z : SourceDisk P) : ℂ := P (halfPoint (halfInverse P hside z))
include hrect in
lemma insidePoint_mem (z : SourceDisk P) : insidePoint P hside z∈UnitDisk :=
  (hside _ (half_source P hrect hside z)).mpr (HP.point_nonnegative _)
include hrect in
lemma continuous_insidePoint : Continuous (insidePoint P hside) :=
  P.continuousOn.comp_continuous
    (continuous_halfPoint.comp (continuous_halfInverse P hside)) (half_source P hrect hside)

def physicalPoint (z : UnitDisk) : ℂ :=
  if hz : z.val∈P.target then insidePoint P hside ⟨z,hz⟩ else z.val
include hrect in
lemma physicalPoint_mem (z : UnitDisk) : physicalPoint P hside z∈UnitDisk := by
  unfold physicalPoint
  split_ifs with hz
  · exact insidePoint_mem P hrect hside ⟨z,hz⟩
  · exact z.property
lemma outside_rectangle_fixed (z : UnitDisk) (hz : z.val∉P '' rectangle) :
    physicalPoint P hside z=z.val := by
  unfold physicalPoint
  split_ifs with ht
  · have hq : (halfInverse P hside ⟨z,ht⟩).val∉rectangle := by
      intro hq
      exact hz ⟨_,hq,P.right_inv ht⟩
    change P (halfPoint (halfInverse P hside ⟨z,ht⟩))=z.val
    rw [halfPoint,←rectangle_eq,ite_eq_right hq]
    exact P.right_inv ht
  · rfl
include hrect in
lemma rectangle_image_compact : IsCompact (P '' rectangle) :=
  (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (P.continuousOn.mono hrect)
include hrect in
lemma continuous_physicalPoint : Continuous (physicalPoint P hside) := by
  let A : Set UnitDisk := SourceDisk P
  have hA : IsOpen A := P.open_target.preimage continuous_subtype_val
  have hin : ContinuousOn (physicalPoint P hside) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : A.domRestrict (physicalPoint P hside)=insidePoint P hside := by
      funext z
      exact dite_eq_left (show z.val.val∈P.target from z.property)
    rw [heq]
    exact continuous_insidePoint P hrect hside
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.val∈P.target
  · exact (hin z hz).continuousAt (hA.mem_nhds hz)
  · have hk : z.val∉P '' rectangle := by
      rintro ⟨q,hq,hqz⟩
      exact hz (hqz ▸ P.map_source (hrect hq))
    have hn := ((rectangle_image_compact P hrect).isClosed.isOpen_compl.preimage
      continuous_subtype_val).mem_nhds hk
    apply continuous_subtype_val.continuousAt.congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    exact outside_rectangle_fixed P hside w hw
end Poincare4D.ActualUnitSourceComplementRetraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.continuous_physicalPoint
