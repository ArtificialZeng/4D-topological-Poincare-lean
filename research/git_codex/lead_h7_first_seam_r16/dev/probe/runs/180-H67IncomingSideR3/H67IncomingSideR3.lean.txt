import H67RootedPastingR3

/-! The only incoming-to-incoming agreements that need geometry are
shared sides of distinct first-leg chunks. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

def evenSideEndpointMark (S : ChunkSystem U) (stop : Stops S) (i : FirstLayer)
    (x : (S.Z i.val).side) : P × unitInterval :=
  let edge := ((S.Z i.val).side_chart x).1
  (edge.val.val.1, stop i.val (edgeLower (S.Z i.val) edge))

theorem incomingMark_eq_evenSideEndpoint {S : ChunkSystem U} (stop : Stops S) (j : ℕ)
    (i : FirstLayer) (y : Incoming (S.Z i.val) (S.Z j)) (h : y.val.val ∈ (S.Z i.val).side) :
    rootedIncomingMark S stop j i y = evenSideEndpointMark S stop i ⟨y.val.val,h⟩ := by
  let x : (S.Z i.val).side := ⟨y.val.val,h⟩
  have he := (S.product i.val).side x
  have hr : firstRead (S.product i.val) y = edgeLower (S.Z i.val) ((S.Z i.val).side_chart x).1 :=
    Subtype.ext (congrArg (fun q : W U × unitInterval => q.1) he)
  simp only [rootedIncomingMark, finalStops_even stop i.val i.property, incomingMark]
  change ((firstRead (S.product i.val) y).val.val.1, stop i.val (firstRead (S.product i.val) y)) =
    evenSideEndpointMark S stop i ⟨y.val.val,h⟩
  rw [hr] <;> rfl

def EvenSideEndpointAgreement (S : ChunkSystem U) (stop : Stops S) : Prop :=
  ∀ (i i' : FirstLayer) (x : W U) (hi : x ∈ (S.Z i.val).side) (hi' : x ∈ (S.Z i'.val).side),
    i ≠ i' → x ∈ (S.Z i.val).upper → x ∈ (S.Z i'.val).upper →
    evenSideEndpointMark S stop i ⟨x,hi⟩ = evenSideEndpointMark S stop i' ⟨x,hi'⟩

theorem incomingAgreement_of_evenSides (raw : ChunkSystem U)
    (inc : H7S.R3.ExchangedSeamIncidence raw.Z) (stop : Stops (H7S.R3.flowSystem raw))
    (agree : EvenSideEndpointAgreement (H7S.R3.flowSystem raw) stop) :
    IncomingAgreementLeaf (H7S.R3.flowSystem raw) stop := by
  intro j _ i i' y h h'
  by_cases he : i = i'
  · subst i'
    rfl
  · have hn : i.val ≠ i'.val := fun eq => he (Subtype.ext eq)
    have hc : y.val ∈ (raw.Z i.val).carrier :=
      oriented_carrier H7S.R3.flipEven i.val (raw.Z i.val) ▸ ((H7S.R3.flowSystem raw).Z i.val).upper_in h
    have hc' : y.val ∈ (raw.Z i'.val).carrier :=
      oriented_carrier H7S.R3.flipEven i'.val (raw.Z i'.val) ▸ ((H7S.R3.flowSystem raw).Z i'.val).upper_in h'
    have hs : y.val ∈ (raw.Z i.val).side ∩ (raw.Z i'.val).side := by
      by_contra notSide
      exact (inc i.val i'.val y.val hn hc hc' notSide).1 (i.property.trans i'.property.symm)
    have hsi : y.val ∈ ((H7S.R3.flowSystem raw).Z i.val).side :=
      (oriented_side H7S.R3.flipEven i.val (raw.Z i.val)).symm ▸ hs.1
    have hsi' : y.val ∈ ((H7S.R3.flowSystem raw).Z i'.val).side :=
      (oriented_side H7S.R3.flipEven i'.val (raw.Z i'.val)).symm ▸ hs.2
    exact (incomingMark_eq_evenSideEndpoint stop j i ⟨y,h⟩ hsi).trans
      ((agree i i' y.val hsi hsi' he h h').trans
        (incomingMark_eq_evenSideEndpoint stop j i' ⟨y,h'⟩ hsi').symm)

end Poincare4D.H67.R3
