import Poincare4D.GlobalPlumbingInwardHeight

/-! An exhaustive classification of the actual compact plumbing quotient.
The retained collar's inner radius-two face is included in the outside case. -/

noncomputable section

namespace Poincare4D.CompactPlumbingCover

open Set Metric Topology GlobalSelfPlumbing
open GlobalPlumbingInterior GlobalPlumbingBoundaryDefs GlobalPlumbingInwardHeight

/-- An actual boundary point is either on Side or represented in the retained
outer region, where at least one of the two disk radii is at its endpoint. -/
theorem boundary_cases (negative : Bool) (x : Space negative)
    (hx : x ∈ boundarySet negative) :
    x ∈ sideBoundary negative ∨
      ∃ p : Outside, outsideInclusion negative p = x ∧ 2 ≤ ‖(p.1 : Plane)‖ ∧
        (‖(p.1 : Plane)‖ = 3 ∨ ‖(p.2 : Plane)‖ = normalRadius) := by
  by_cases hc : x ∈ range (GlobalPlumbingCollar.collar negative)
  · right
    obtain ⟨q, hq⟩ := hc
    let p := GlobalPlumbingCollar.collarOutside q
    have he : outsideInclusion negative p = x := hq
    have hc' : outsideInclusion negative p ∈ range (GlobalPlumbingCollar.collar negative) :=
      ⟨q, rfl⟩
    have hb : 2 ≤ ‖(p.1 : Plane)‖ := (outside_mem_collar_iff negative p).mp hc'
    have hboundary : p ∈ outsideBoundary :=
      (GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff negative p).mp (he.symm ▸ hx)
    refine ⟨p, he, hb, ?_⟩
    by_contra hn
    push Not at hn
    have hbase : ‖(p.1 : Plane)‖ < 3 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.property.1) hn.1
    have hnormal : ‖(p.2 : Plane)‖ < normalRadius :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.2.property) hn.2
    exact hboundary ⟨hbase, hnormal⟩
  · exact Or.inl ⟨hx, hc⟩

/-- Every actual point belongs to the existing interior, the whole lateral
Side, or an actual retained outside boundary face. No atlas is assumed. -/
theorem space_cases (negative : Bool) (x : Space negative) :
    x ∈ interiorSet negative ∨ x ∈ sideBoundary negative ∨
      ∃ p : Outside, outsideInclusion negative p = x ∧ 2 ≤ ‖(p.1 : Plane)‖ ∧
        (‖(p.1 : Plane)‖ = 3 ∨ ‖(p.2 : Plane)‖ = normalRadius) := by
  by_cases hi : x ∈ interiorSet negative
  · exact Or.inl hi
  · exact Or.inr (boundary_cases negative x hi)

end Poincare4D.CompactPlumbingCover

#print axioms Poincare4D.CompactPlumbingCover.boundary_cases
#print axioms Poincare4D.CompactPlumbingCover.space_cases
