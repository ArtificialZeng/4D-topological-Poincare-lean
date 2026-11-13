import TriadContractR5Target
import TriadR5Instances
import TriadR5Adapter

/-! Review checks for triad R5 (reviewer: Claude). No sorry. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.RevT5
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3 TriadContractR5

variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
  [ChartedSpace (EuclideanHalfSpace 4) U]

/-- Q1: R5 faces never meet; Freedman's literal ∂⁻/∂⁺ (which meet along Σ³)
can only enter with a side inserted between them. -/
theorem faces_never_meet (T : OneTriad5 A B X L U) :
    T.faces.lower ∩ T.faces.upper = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp T.faces.disjoint

/-- Q1/Q4: every R5 lower face has a nonempty edge: (𝓡∂ 4).boundary L ≠ ∅. -/
theorem lower_edge_nonempty (T : OneTriad5 A B X L U) :
    ((𝓡∂ 4).boundary L).Nonempty := by
  obtain ⟨x,hx⟩ := T.side_nonempty
  let b := (T.sides.product ⟨x,hx⟩).1
  have hb : b.val ∈ range T.lowerCollar.face := by
    rw [T.lowerCollar.range_eq]; exact b.property.2
  obtain ⟨p,hp⟩ := hb
  refine ⟨p,?_⟩
  rw [T.lower_edge]
  change T.lowerCollar.face p ∈ T.sides.side
  rw [hp]; exact b.property.1

/-- Same for the upper face. -/
theorem upper_edge_nonempty (T : OneTriad5 A B X L U) :
    ((𝓡∂ 4).boundary U).Nonempty := by
  obtain ⟨x,hx⟩ := T.side_nonempty
  let q : T.sides.side := T.sides.product.symm ((T.sides.product ⟨x,hx⟩).1,1)
  have hq : q.val ∈ T.faces.upper := (T.sides.upper q).mpr (by
    change (T.sides.product (T.sides.product.symm _)).2 = 1
    rw [Homeomorph.apply_symm_apply])
  rw [← T.upperCollar.range_eq] at hq
  obtain ⟨p,hp⟩ := hq
  refine ⟨p,?_⟩
  rw [T.upper_edge]
  change T.upperCollar.face p ∈ T.sides.side
  rw [hp]; exact q.property

/-- Q4: faces are compact (closed embedding into compact X). -/
theorem lower_compact (T : OneTriad5 A B X L U) : CompactSpace L := by
  have := T.compact
  exact T.lowerCollar.embedding.compactSpace

/-- Q3: the vertical collapse of the side fixes side ∩ lower at every time,
so lower ∪ side deformation retracts to lower (H(lower ∪ side, lower) = 0). -/
def collapse (T : OneTriad5 A B X L U) (s : unitInterval) (x : T.sides.side) : X :=
  (T.sides.product.symm ((T.sides.product x).1,
    ⟨(1 - (s:ℝ)) * ((T.sides.product x).2 : ℝ), by
      have := s.property; have := (T.sides.product x).2.property
      constructor
      · exact mul_nonneg (by linarith [s.property.2]) (by linarith [(T.sides.product x).2.property.1])
      · nlinarith [s.property.1, s.property.2, (T.sides.product x).2.property.1,
          (T.sides.product x).2.property.2]⟩)).val

theorem collapse_fixes_lower (T : OneTriad5 A B X L U) (s : unitInterval)
    (x : T.sides.side) (hx : x.val ∈ T.faces.lower) : collapse T s x = x.val := by
  have h0 : (T.sides.product x).2 = 0 := (T.sides.lower x).mp hx
  unfold collapse
  have : ((T.sides.product x).1,
      (⟨(1 - (s:ℝ)) * ((T.sides.product x).2 : ℝ), by
        have := s.property; have := (T.sides.product x).2.property
        constructor
        · exact mul_nonneg (by linarith [s.property.2]) (by linarith [(T.sides.product x).2.property.1])
        · nlinarith [s.property.1, s.property.2, (T.sides.product x).2.property.1,
            (T.sides.product x).2.property.2]⟩ : unitInterval)) = T.sides.product x := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext; simp [h0]
  rw [this, Homeomorph.symm_apply_apply]

theorem collapse_end_lower (T : OneTriad5 A B X L U) (x : T.sides.side) :
    collapse T 1 x ∈ T.faces.lower := by
  unfold collapse
  set y := T.sides.product.symm ((T.sides.product x).1,
    (⟨(1 - ((1:unitInterval):ℝ)) * ((T.sides.product x).2 : ℝ), _⟩ : unitInterval))
  refine (T.sides.lower y).mpr ?_
  simp [y]

/-- The package's own instance satisfies both edge facts (non-vacuity). -/
example : ((𝓡∂ 4).boundary TriadContractR5.Cylinder.P).Nonempty :=
  lower_edge_nonempty TriadContractR5.Cylinder.noHandles5

end Poincare4D.RevT5

#print axioms Poincare4D.RevT5.lower_edge_nonempty
#print axioms Poincare4D.RevT5.upper_edge_nonempty
#print axioms Poincare4D.RevT5.collapse_fixes_lower
#print axioms Poincare4D.RevT5.collapse_end_lower
#print axioms Poincare4D.RevT5.lower_compact
#print axioms Poincare4D.RevT5.faces_never_meet
