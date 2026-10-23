import PlumbingCylinderSigned

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPlumbingMappingCylinder
open Set Metric Topology unitInterval
open GlobalSelfPlumbing

lemma cylinderRealization_not_mem_axes (negative : Bool) (b : ActualBoundary negative)
    (s : I) (hs : 0 < s.val) :
    cylinderRealization negative (b,s) ∉ GlobalPlumbingCore.localAxes negative := by
  let t : PositiveTime := ⟨s.val,hs,s.property.2⟩
  have ht : unitTime t = s := Subtype.ext rfl
  have he := cylinderRealization_positive negative b t
  rw [ht] at he
  rw [he]
  exact (signedPlumbingCylinder negative (b,t)).property

lemma cylinderRealization_positive_injective (negative : Bool)
    (b c : ActualBoundary negative) (s t : I) (hs : 0 < s.val) (ht : 0 < t.val)
    (he : cylinderRealization negative (b,s) = cylinderRealization negative (c,t)) :
    b = c ∧ s = t := by
  let s' : PositiveTime := ⟨s.val,hs,s.property.2⟩
  let t' : PositiveTime := ⟨t.val,ht,t.property.2⟩
  have hs' : unitTime s' = s := Subtype.ext rfl
  have ht' : unitTime t' = t := Subtype.ext rfl
  have hh : signedPlumbingCylinder negative (b,s') = signedPlumbingCylinder negative (c,t') := by
    apply Subtype.ext
    rw [← cylinderRealization_positive,← cylinderRealization_positive,hs',ht']
    exact he
  have hv := (signedPlumbingCylinder negative).injective hh
  refine ⟨(Prod.mk.inj hv).1,?_⟩
  exact Subtype.ext (congrArg (fun z : PositiveTime => z.val) (Prod.mk.inj hv).2)

/-- Complete fiber relation of the actual cylinder, including the endpoint:
only the original projection identifies zero-time points; at positive time
both the boundary point and its time are unique. -/
theorem cylinderRealization_eq_iff (negative : Bool)
    (b c : ActualBoundary negative) (s t : I) :
    cylinderRealization negative (b,s) = cylinderRealization negative (c,t) ↔
      (s = 0 ∧ t = 0 ∧ boundaryProjection negative b = boundaryProjection negative c) ∨
      (b = c ∧ s = t) := by
  constructor
  · intro he
    by_cases hs : s = 0
    · by_cases ht : t = 0
      · exact Or.inl ⟨hs,ht,(cylinderRealization_zero_eq_iff negative b c).mp (by simpa [hs,ht] using he)⟩
      · have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (by
          intro h; exact ht (Subtype.ext h.symm))
        have hnot := cylinderRealization_not_mem_axes negative c t htpos
        have hmem : cylinderRealization negative (b,s) ∈ GlobalPlumbingCore.localAxes negative := by
          rw [hs,cylinderRealization_zero]
          exact (boundaryProjection negative b).property
        exact False.elim (hnot (he ▸ hmem))
    · have hspos : 0 < s.val := lt_of_le_of_ne s.property.1 (by
        intro h; exact hs (Subtype.ext h.symm))
      by_cases ht : t = 0
      · have hnot := cylinderRealization_not_mem_axes negative b s hspos
        have hmem : cylinderRealization negative (c,t) ∈ GlobalPlumbingCore.localAxes negative := by
          rw [ht,cylinderRealization_zero]
          exact (boundaryProjection negative c).property
        exact False.elim (hnot (he.symm ▸ hmem))
      · have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (by
          intro h; exact ht (Subtype.ext h.symm))
        exact Or.inr (cylinderRealization_positive_injective negative b c s t hspos htpos he)
  · rintro (⟨rfl,rfl,h⟩ | ⟨rfl,rfl⟩)
    · exact (cylinderRealization_zero_eq_iff negative b c).mpr h
    · rfl

/-- At the actual full signed port, the local ray agrees with the old
outside ray at every cylinder time, so these two maps descend through the
existing port quotient. -/
theorem actual_port_seam (negative : Bool) (s : I) (p : Ports) :
    localInclusion negative
      (GlobalPlumbingRetraction.localHomotopy negative (unitInterval.symm s,localPorts negative p)) =
    outsideInclusion negative
      (GlobalPlumbingRetraction.outsideHomotopy (unitInterval.symm s,outsidePorts p)) := by
  rw [GlobalPlumbingRetraction.localHomotopy_port,
    GlobalPlumbingRetraction.outsideHomotopy_port]
  exact innerPort_coherence negative (p.1,GlobalPlumbingRetraction.portContraction (unitInterval.symm s) p.2)

end Poincare4D.ActualPlumbingMappingCylinder
