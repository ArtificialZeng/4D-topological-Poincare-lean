import UnitComplementGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourceComplementRetraction
open Set Function Filter Metric Topology
open scoped Classical
open ActualLensSourceComplementRetraction
variable (P : OpenPartialHomeomorph Plane ℂ)
  (hrect : rectangle⊆P.source)
  (hside : ∀ q∈P.source,P q∈UnitDisk ↔ 0≤q.2)
lemma patch_in_rectangle : patchInterior⊆rectangle := by
  intro q hq
  exact ⟨⟨hq.1.le,hq.2.1.le⟩,hq.2.2.1,hq.2.2.2.le⟩
include hrect in
lemma physicalPoint_outside (z : UnitDisk) : physicalPoint P hside z∉P '' patchInterior := by
  by_cases ht : z.val∈P.target
  · rintro ⟨q,hq,hqz⟩
    have hqs := hrect (patch_in_rectangle hq)
    have hr := half_source P hrect hside ⟨z,ht⟩
    have hEq : halfPoint (halfInverse P hside ⟨z,ht⟩)=q := by
      apply P.injOn hr hqs
      change insidePoint P hside ⟨z,ht⟩=P q
      simpa only [physicalPoint,ht,dite_eq_left] using hqz.symm
    have ho := halfPoint_outside (halfInverse P hside ⟨z,ht⟩)
    rw [hEq] at ho
    rcases ho with ho | ho | ho
    · exact (not_le.mpr hq.1) ho
    · exact (not_le.mpr hq.2.1) ho
    · exact (not_le.mpr hq.2.2.2) ho
  · intro hz
    obtain ⟨q,hq,hqz⟩ := hz
    have hzq : P q=z.val := by simpa only [physicalPoint,ht,dite_false] using hqz
    exact ht (hzq ▸ P.map_source (hrect (patch_in_rectangle hq)))
lemma physicalPoint_fixed (z : UnitComplement P) : physicalPoint P hside z.val=z.val.val := by
  by_cases ht : z.val.val∈P.target
  · have ho : (halfInverse P hside ⟨z.val,ht⟩).val∈outside := by
      by_contra hn
      change ¬ ((halfInverse P hside ⟨z.val,ht⟩).val.1≤0 ∨
        1≤(halfInverse P hside ⟨z.val,ht⟩).val.1 ∨
        2≤(halfInverse P hside ⟨z.val,ht⟩).val.2) at hn
      push Not at hn
      apply z.property
      exact ⟨_,⟨hn.1,hn.2.1,(halfInverse P hside ⟨z.val,ht⟩).property,hn.2.2⟩,P.right_inv ht⟩
    simp only [physicalPoint,ht,dite_eq_left,insidePoint,halfPoint_fixed _ ho]
    exact P.right_inv ht
  · simp only [physicalPoint,ht,dite_false]
def unitRetract (z : UnitDisk) : UnitComplement P :=
  ⟨⟨physicalPoint P hside z,physicalPoint_mem P hrect hside z⟩,
    physicalPoint_outside P hrect hside z⟩
lemma continuous_unitRetract : Continuous (unitRetract P hrect hside) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact continuous_physicalPoint P hrect hside
lemma unitRetract_fixed (z : UnitComplement P) : unitRetract P hrect hside z.val=z := by
  apply Subtype.ext
  apply Subtype.ext
  exact physicalPoint_fixed P hside z
lemma unitSourceComplementRetractionTarget_holds : unitSourceComplementRetractionTarget := by
  intro P hrect hside
  exact ⟨unitRetract P hrect hside,continuous_unitRetract P hrect hside,
    unitRetract_fixed P hrect hside⟩
end Poincare4D.ActualUnitSourceComplementRetraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.unitSourceComplementRetractionTarget_holds
