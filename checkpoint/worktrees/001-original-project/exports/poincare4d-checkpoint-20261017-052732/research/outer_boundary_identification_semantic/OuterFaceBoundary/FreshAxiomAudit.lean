import OuterFaceHalfSpace
import Poincare4D.GlobalPlumbingBoundaryDefs

/-! The two actual outer single-face charts identify the whole physical
boundary slice with the zero-normal hyperplane. Statements hold on each
entire actual chart source, not only at its chosen center. -/

noncomputable section

set_option autoImplicit false

open Set Metric Topology

namespace Poincare4D.OuterBoundaryIdentification

open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open PlumbingCorner PlumbingOuterFaces BoundaryPhaseCoordinates OuterFaceHalfSpace

theorem baseFace_boundary_iff (negative : Bool) (c : ℝ) (p : baseFaceDomain) :
    baseFaceChart negative c p ∈ boundarySet negative ↔ (p.1.1 : ℝ) = 0 := by
  let q := baseFaceCoordinates.symm p
  change outsideInclusion negative (baseFaceOutside c q) ∈ _ ↔ _
  rw [outsideInclusion_mem_iff]
  change ¬ (‖(radialWindow 3 1 (by norm_num) c q.1 : ℂ)‖ < 3 ∧
    ‖(q.2 : ℂ)‖ < normalRadius) ↔ _
  rw [norm_radialWindow]
  have hn := mem_ball_zero_iff.mp q.2.property
  have hd : 0 ≤ (p.1.1 : ℝ) := p.1.1.property
  change ¬ (3-(p.1.1 : ℝ) < 3 ∧ ‖(q.2 : ℂ)‖ < normalRadius) ↔ _
  constructor
  · intro h
    by_contra he
    have hpos : 0 < (p.1.1 : ℝ) := lt_of_le_of_ne hd (Ne.symm he)
    exact h ⟨by linarith,hn⟩
  · intro he h
    rw [he] at h
    linarith [h.1]

theorem normalFace_boundary_iff (negative : Bool) (c : ℝ) (p : normalFaceDomain) :
    normalFaceChart negative c p ∈ boundarySet negative ↔ (p.1.1 : ℝ) = 0 := by
  let q := normalFaceCoordinates.symm p
  change outsideInclusion negative (normalFaceOutside c q) ∈ _ ↔ _
  rw [outsideInclusion_mem_iff]
  change ¬ (‖(q.1 : ℂ)‖ < 3 ∧
    ‖(radialWindow normalRadius (normalRadius/2) (by norm_num) c q.2 : ℂ)‖ < normalRadius) ↔ _
  rw [norm_radialWindow]
  have hb : ‖(q.1 : ℂ)‖ < 3 := q.1.property.2
  have hd : 0 ≤ (p.1.1 : ℝ) := p.1.1.property
  change ¬ (‖(q.1 : ℂ)‖ < 3 ∧ normalRadius-(p.1.1 : ℝ) < normalRadius) ↔ _
  constructor
  · intro h
    by_contra he
    have hpos : 0 < (p.1.1 : ℝ) := lt_of_le_of_ne hd (Ne.symm he)
    exact h ⟨hb,by linarith⟩
  · intro he h
    rw [he] at h
    linarith [h.2]

theorem baseFaceChartH4_zero_iff_at_parameter (negative : Bool) (c : ℝ) (p : baseFaceDomain) :
    (baseFaceChartH4 negative c (baseFaceChart negative c p)).val 0 = 0 ↔
      baseFaceChart negative c p ∈ boundarySet negative := by
  rw [baseFaceChartH4_normal,baseFace_boundary_iff]

theorem normalFaceChartH4_zero_iff_at_parameter (negative : Bool) (c : ℝ) (p : normalFaceDomain) :
    (normalFaceChartH4 negative c (normalFaceChart negative c p)).val 0 = 0 ↔
      normalFaceChart negative c p ∈ boundarySet negative := by
  rw [normalFaceChartH4_normal,normalFace_boundary_iff]

/-- The actual base-face chart has the correct boundary equation on its
entire source in the original compact quotient. -/
theorem baseFaceChartH4_normal_zero_iff (negative : Bool) (c : ℝ)
    (x : Space negative) (hx : x ∈ (baseFaceChartH4 negative c).source) :
    (baseFaceChartH4 negative c x).val 0 = 0 ↔ x ∈ boundarySet negative := by
  rw [baseFaceChartH4_source] at hx
  obtain ⟨p,rfl⟩ := hx
  exact baseFaceChartH4_zero_iff_at_parameter negative c p

/-- The actual normal-face chart has the correct boundary equation on its
entire source, including the physical base-radius-two line. -/
theorem normalFaceChartH4_normal_zero_iff (negative : Bool) (c : ℝ)
    (x : Space negative) (hx : x ∈ (normalFaceChartH4 negative c).source) :
    (normalFaceChartH4 negative c x).val 0 = 0 ↔ x ∈ boundarySet negative := by
  rw [normalFaceChartH4_source] at hx
  obtain ⟨p,rfl⟩ := hx
  exact normalFaceChartH4_zero_iff_at_parameter negative c p

def baseFaceBoundaryParameter : baseFaceDomain :=
  baseFaceCoordinates
    ((⟨0,le_rfl,by norm_num⟩,zeroAngle),⟨0,by norm_num [normalRadius]⟩)

@[simp] theorem baseFaceBoundaryParameter_zero : (baseFaceBoundaryParameter.1.1 : ℝ) = 0 := rfl

def normalFaceBoundaryParameter : normalFaceDomain :=
  normalFaceCoordinates
    (⟨(2 : ℂ),by norm_num [PlumbingOuterFaces.baseAnnulus]⟩,
      (⟨0,le_rfl,by norm_num [normalRadius]⟩,zeroAngle))

@[simp] theorem normalFaceBoundaryParameter_zero : (normalFaceBoundaryParameter.1.1 : ℝ) = 0 := rfl

def baseFaceBoundaryPoint (negative : Bool) (c : ℝ) : BoundarySpace negative :=
  ⟨baseFaceChart negative c baseFaceBoundaryParameter,
    (baseFace_boundary_iff negative c _).mpr baseFaceBoundaryParameter_zero⟩

def normalFaceBoundaryPoint (negative : Bool) (c : ℝ) : BoundarySpace negative :=
  ⟨normalFaceChart negative c normalFaceBoundaryParameter,
    (normalFace_boundary_iff negative c _).mpr normalFaceBoundaryParameter_zero⟩

theorem baseFaceBoundaryPoint_mem_source (negative : Bool) (c : ℝ) :
    (baseFaceBoundaryPoint negative c).val ∈ (baseFaceChartH4 negative c).source := by
  rw [baseFaceChartH4_source]
  exact ⟨baseFaceBoundaryParameter,rfl⟩

theorem normalFaceBoundaryPoint_mem_source (negative : Bool) (c : ℝ) :
    (normalFaceBoundaryPoint negative c).val ∈ (normalFaceChartH4 negative c).source := by
  rw [normalFaceChartH4_source]
  exact ⟨normalFaceBoundaryParameter,rfl⟩

theorem baseFace_boundarySource_nonempty (negative : Bool) (c : ℝ) :
    Nonempty (Subtype.val ⁻¹' (baseFaceChartH4 negative c).source : Set (BoundarySpace negative)) :=
  ⟨⟨baseFaceBoundaryPoint negative c,baseFaceBoundaryPoint_mem_source negative c⟩⟩

theorem normalFace_boundarySource_nonempty (negative : Bool) (c : ℝ) :
    Nonempty (Subtype.val ⁻¹' (normalFaceChartH4 negative c).source : Set (BoundarySpace negative)) :=
  ⟨⟨normalFaceBoundaryPoint negative c,normalFaceBoundaryPoint_mem_source negative c⟩⟩

end Poincare4D.OuterBoundaryIdentification

#print axioms Poincare4D.OuterBoundaryIdentification.baseFace_boundary_iff
#print axioms Poincare4D.OuterBoundaryIdentification.normalFace_boundary_iff
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceChartH4_zero_iff_at_parameter
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceChartH4_zero_iff_at_parameter
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceChartH4_normal_zero_iff
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceChartH4_normal_zero_iff
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceBoundaryParameter
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceBoundaryParameter_zero
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceBoundaryParameter
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceBoundaryParameter_zero
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceBoundaryPoint
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceBoundaryPoint
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceBoundaryPoint_mem_source
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceBoundaryPoint_mem_source
#print axioms Poincare4D.OuterBoundaryIdentification.baseFace_boundarySource_nonempty
#print axioms Poincare4D.OuterBoundaryIdentification.normalFace_boundarySource_nonempty
