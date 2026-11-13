import TriadR5ProductSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5.ProductTopology
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3
variable {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P]
local notation "X" => P × unitInterval

def sides (S : Set P) (hS : IsClosed S) : Sides (filtration (P := P)) where
  side := side S
  closed := hS.preimage continuous_fst
  product := sideProduct S
  lower := by intro x; rfl
  upper := by intro x; rfl
  initialSide := side S
  middleSide := side S
  initial_closed := hS.preimage continuous_fst
  middle_closed := hS.preimage continuous_fst
  initialProduct := sideProduct S
  middleProduct := sideProduct S
  initial_lower := by intro x; rfl
  initial_upper := by intro x; rfl
  middle_lower := by intro x; rfl
  middle_upper := by intro x; rfl
  two_side := by simp [filtration,layer]
  three_side := by simp [filtration,layer]
  two_attach_interior := by intro q; exact q.1.elim0
  three_attach_interior := by intro q; exact q.1.elim0
  initial_in_side := by intro a h; exact h
  middle_in_side := by intro a h; exact h
  initial_horizontal := by intro a; rfl
  middle_horizontal := by intro a; rfl

variable [ChartedSpace (EuclideanHalfSpace 4) P] [IsManifold (𝓡∂ 4) ∞ P]

def horizontal (S : Set P) (hS : IsClosed S) :
    Horizontal (sides S hS) (regularData (P := P)) where
  initial_side := by intro a h; exact h
  middle_side := by intro a h; exact h
  initial_horizontal := by intro a; rfl
  middle_horizontal := by intro a; rfl
  initial_transport_side := by intro t a h; exact h
  middle_transport_side := by intro t a h; exact h
  initial_transport_horizontal := by intro t a; rfl
  middle_transport_horizontal := by intro t a; rfl

def sideCollars (S : Set P) (hS : IsClosed S)
    (C : CollaredFace X (side S)) : SideCollars (sides S hS) C where
  initial := ⟨C.collar,C.zero_in,C.zero_eq,C.face_iff⟩
  middle := ⟨C.collar,C.zero_in,C.zero_eq,C.face_iff⟩
  two_in_side := by intro a h; exact h
  two_agree := by intro a r h; exact ⟨h,rfl⟩
  three_agree := by intro a r h; exact ⟨h,rfl⟩

theorem intrinsic_boundary : triadModel.boundary X =
    (faces (P := P)).lower ∪ (faces (P := P)).upper ∪ side ((𝓡∂ 4).boundary P) := by
  rw [ModelWithCorners.boundary_prod]
  ext x
  change (True ∧ x.2 ∈ (𝓡∂ 1).boundary unitInterval) ∨
      (x.1 ∈ (𝓡∂ 4).boundary P ∧ True) ↔
    ((x.2 = 0 ∨ x.2 = 1) ∨ x.1 ∈ (𝓡∂ 4).boundary P)
  simp only [boundary_Icc]
  have h0 : (⊥ : unitInterval) = 0 := Subtype.ext rfl
  have h1 : (⊤ : unitInterval) = 1 := Subtype.ext rfl
  simp [h0,h1]

end Poincare4D.TriadContractR5.ProductTopology
