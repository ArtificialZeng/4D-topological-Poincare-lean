import H67RootedItineraryR3
import H7SModelLeavesR3

/-! The physical-root constructor is tested on the existing populated
three-chunk model, with the same products and both nonempty seams. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3.Model

open Section10Skeleton Section10H6 H7S
open H7S.Model (Base modelU Ambient half zero_half half_one)
open H7S.R3.Model

theorem modelBottomRead : BottomReadLeaf system := by
  intro i x hxc hb
  let z : (system.Z i).carrier := ⟨x,hxc⟩
  let y := ((system.product i).e z).1
  let t := ((system.product i).e z).2
  have hz := (mem_physicalBottom_iff x).mp hb
  have h := (modelReads i z).2.trans hz
  have he : i % 2 = 0 := by
    by_contra ho
    have hh : (half : ℝ) = 1 / 2 := rfl
    have h' := congrArg Subtype.val h
    change (1 - (t : ℝ)) * (modelStart i : ℝ) + (t : ℝ) * (modelStop i : ℝ) = 0 at h'
    simp only [modelStart, modelStop, if_neg ho, Set.Icc.coe_one, hh] at h'
    linarith [t.property.1]
  have ht : t = 0 := by
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change (1 - (t : ℝ)) * (modelStart i : ℝ) + (t : ℝ) * (modelStop i : ℝ) = 0 at h'
    have hh : (half : ℝ) = 1 / 2 := rfl
    simp only [modelStart, modelStop, if_pos he, Set.Icc.coe_zero, hh] at h'
    change (t : ℝ) = 0
    linarith
  have hxy : z = ⟨y.val, (system.Z i).lower_in y.property⟩ := by
    apply (system.product i).e.injective
    rw [(system.product i).lower y]
    exact Prod.ext rfl ht
  have hv := congrArg Subtype.val hxy
  change x = y.val at hv
  rw [hv]
  exact y.property

theorem modelSources : OddRootSourcesLeaf system :=
  fun j hj y => Or.inr (oddLower_incoming j hj y)

theorem modelRootedIncoming (j : ℕ) (hj : j % 2 ≠ 0) (i : FirstLayer)
    (y : Incoming (system.Z i.val) (system.Z j)) :
    rootedIncomingMark system modelStops j i y = modelMarks j y.val := by
  rw [rootedIncomingMark, finalStops_even modelStops i.val i.property]
  exact modelIncoming_eq i j hj y

theorem modelIncomingAgreement : IncomingAgreementLeaf system modelStops :=
  fun j hj i i' y h h' =>
    (modelRootedIncoming j hj i ⟨y,h⟩).trans (modelRootedIncoming j hj i' ⟨y,h'⟩).symm

def bottomPasting : SeamPastingInput system :=
  rootedPasting system modelStops modelBottomRead modelSources modelIncomingAgreement

theorem bottomPasting_marks (A : AllSeamReads system bottomPasting) : A.mark = modelMarks := by
  funext j
  apply ContinuousMap.ext
  intro y
  by_cases hj : j % 2 = 0
  · rw [A.first_eq j hj]
    exact Prod.ext rfl (by change 0 = modelStart j; simp [modelStart, hj])
  · obtain ⟨i,hi⟩ := oddLower_incoming j hj y
    exact (A.piece_eq j hj (some i) ⟨y,hi⟩).trans (modelRootedIncoming j hj i ⟨y,hi⟩)

theorem bottomPasting_stops : finalStops system modelStops = modelStops := by
  funext i
  by_cases h : i % 2 = 0
  · exact finalStops_even modelStops i h
  · rw [finalStops_odd modelStops i h]
    simp [modelStops, modelStop, h]

theorem bottomPasting_remainder (A : AllSeamReads system bottomPasting) :
    ItineraryRemainder system A.mark bottomPasting.stop := by
  have hm := bottomPasting_marks A
  have hs := bottomPasting_stops
  change ItineraryRemainder system A.mark (finalStops system modelStops)
  apply rootedRemainder A
  · intro i hi x hx
    exact (mem_physicalBottom_iff x).mpr (by simpa [modelStart, hi] using lower_time i ⟨x,hx⟩)
  · intro i hi y
    simpa [modelStops, modelStop, hi] using zero_half
  · intro i j _ y
    simpa [modelStops, modelStop, i.property] using half_one
  · intro i _ y h
    exact modelRemainder.forward i y h
  · rw [hm,hs]; exact modelRemainder.side_agree
  · rw [hm,hs]; exact modelRemainder.unique

theorem rooted_model_itinerary :
    Nonempty (Itinerary system) ∧
      ((system.Z 0).upper ∩ (system.Z 1).lower).Nonempty ∧
      ((system.Z 2).upper ∩ (system.Z 1).lower).Nonempty := by
  let A := H7S.R3.chosenSeamReads rawSystem modelIncidence bottomPasting
  exact ⟨⟨itineraryOfSeams A (bottomPasting_remainder A)⟩, both_model_seams⟩

end Poincare4D.H67.R3.Model
