import TriadContractR5Target

/-! Empty-side adapter for the unchanged characteristic/homological data.
This does not silently rechart R4's smooth model. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5
open DifferentialGeometry.Topology CompactTriadInterface TriadContractR3
variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

def emptySideProduct (Y : Type) [TopologicalSpace Y] (F : Set X) :
    (∅ : Set Y) ≃ₜ ((∅ : Set X) ∩ F : Set X) × unitInterval where
  toFun := fun x => False.elim x.property
  invFun := fun x => False.elim x.1.property.1
  left_inv := by intro x; exact False.elim x.property
  right_inv := by intro x; exact False.elim x.1.property.1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := by
    letI : IsEmpty (((∅ : Set X) ∩ F : Set X) × unitInterval) :=
      ⟨fun x => x.1.property.1⟩
    exact continuous_of_discreteTopology

def emptySides {FX : Faces X} (D : Filtration (A := A) (B := B) FX) : Sides D where
  side := ∅
  closed := isClosed_empty
  product := emptySideProduct X FX.lower
  lower := by intro x; exact False.elim x.property
  upper := by intro x; exact False.elim x.property
  initialSide := ∅
  middleSide := ∅
  initial_closed := isClosed_empty
  middle_closed := isClosed_empty
  initialProduct := emptySideProduct A FX.lower
  middleProduct := emptySideProduct B FX.lower
  initial_lower := by intro x; exact False.elim x.property
  initial_upper := by intro x; exact False.elim x.property
  middle_lower := by intro x; exact False.elim x.property
  middle_upper := by intro x; exact False.elim x.property
  two_side := by simp
  three_side := by simp
  two_attach_interior := by intro q; exact Set.notMem_empty _
  three_attach_interior := by intro q; exact Set.notMem_empty _
  initial_in_side := by intro a h; exact False.elim h
  middle_in_side := by intro a h; exact False.elim h
  initial_horizontal := by intro a; exact False.elim a.property
  middle_horizontal := by intro a; exact False.elim a.property

variable [ChartedSpace Corner5 X]

def emptyHorizontal {FX : Faces X} {D : Filtration (A := A) (B := B) FX}
    (R : Regular D) : Horizontal (emptySides D) R where
  initial_side := by intro a h; exact False.elim h
  middle_side := by intro a h; exact False.elim h
  initial_horizontal := by intro a; exact False.elim a.property
  middle_horizontal := by intro a; exact False.elim a.property
  initial_transport_side := by intro t a h; exact False.elim h
  middle_transport_side := by intro t a h; exact False.elim h
  initial_transport_horizontal := by intro t a; exact False.elim a.property
  middle_transport_horizontal := by intro t a; exact False.elim a.property

theorem emptySides_side {FX : Faces X} (D : Filtration (A := A) (B := B) FX) :
    (emptySides D).side = ∅ := rfl

section EmptySideObstruction
variable {L U : Type} [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace (EuclideanHalfSpace 4) L] [ChartedSpace (EuclideanHalfSpace 4) U]

/-- A totalized side collar, applied to the lower resident, forces a side point.
No membership in its partial-homeomorphism source is required for this fact. -/
theorem OneTriad5.side_nonempty (T : OneTriad5 A B X L U) : T.sides.side.Nonempty := by
  let x : X := T.lowerCollar.face T.resident
  exact ⟨(T.sideCollar.collar x).1.val,(T.sideCollar.collar x).1.property⟩

/-- D3 cannot hold for the frozen R5 target with its mandatory empty-side collar. -/
theorem OneTriad5.side_ne_empty (T : OneTriad5 A B X L U) : T.sides.side ≠ ∅ := by
  intro h
  have hn := T.side_nonempty
  rw [h] at hn
  exact Set.not_nonempty_empty hn

theorem no_emptySide_upgrade :
    ¬ ∃ T : OneTriad5 A B X L U, T.sides.side = ∅ := by
  rintro ⟨T,h⟩
  exact T.side_ne_empty h
end EmptySideObstruction

end Poincare4D.TriadContractR5
