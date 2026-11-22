import H7SModelChainR3
import H7SModelExchange
import H7SItineraryR2

/-! The adapter constructs the itinerary of the entire three-chunk model.
Both incoming parts of the odd lower face are used. The itinerary mark is the
actual ambient (base,time) coordinate. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H7S.R3.Model

open Section10Skeleton Section10H6 ProperCobordism
open Section10H6.Sanity (emptyMap)
open Poincare4D.H7S.Model (Base modelU Ambient half zero_half half_one left right
  bandProd bandProd_reads flipProd_reads)

abbrev system : ChunkSystem modelU := flowSystem rawSystem

def modelStart (i : ℕ) : unitInterval := if i % 2 = 0 then 0 else half
def modelStop (i : ℕ) : unitInterval := if i % 2 = 0 then half else 1

def modelMarks : LowerMarks system := fun i => (physicalBase (system.Z i)).prodMk (.const _ (modelStart i))
def modelStops : Stops system := fun i => .const _ (modelStop i)

theorem flow_side_empty (i : ℕ) : (system.Z i).side = ∅ :=
  (oriented_side flipEven i (rawTriad i)).trans (raw_side_empty i)

theorem flow_lower_small {i : ℕ} (y : (system.Z i).lower) : i < 3 := by
  apply raw_small (x := y.val)
  exact oriented_carrier flipEven i (rawTriad i) ▸ (system.Z i).lower_in y.property

theorem modelReads (i : ℕ) (x : (system.Z i).carrier) :
    ((system.product i).e x).1.val.val.1 = x.val.val.1 ∧
      affineTime (modelStart i) (modelStop i) ((system.product i).e x).2 = x.val.val.2 := by
  have hx : x.val ∈ (rawTriad i).carrier := by
    have h := x.property
    change x.val ∈ (orientedTriad flipEven i (rawTriad i)).carrier at h
    rwa [oriented_carrier] at h
  have hi := raw_small hx
  interval_cases i
  · exact bandProd_reads continuous_inl Sum.inl_injective zero_half x
  · exact flipProd_reads (flipProd_reads (bandProd_reads (Q := Base)
      continuous_id Function.injective_id half_one)) x
  · exact bandProd_reads continuous_inr Sum.inr_injective zero_half x

theorem lower_time (i : ℕ) (y : (system.Z i).lower) : y.val.val.2 = modelStart i := by
  have h := (modelReads i ⟨y.val, (system.Z i).lower_in y.property⟩).2
  rw [(system.product i).lower y, affineTime_zero] at h
  exact h.symm

theorem line_read (i : ℕ) (y : (system.Z i).lower) (t : unitInterval) :
    ((system.product i).e.symm (y, t)).val.val =
      (y.val.val.1, affineTime (modelStart i) (modelStop i) t) := by
  obtain ⟨h₀, h₁⟩ := modelReads i ((system.product i).e.symm (y, t))
  rw [(system.product i).e.apply_symm_apply] at h₀ h₁
  have h : (y.val.val.1, affineTime (modelStart i) (modelStop i) t) =
      ((system.product i).e.symm (y, t)).val.val := Prod.ext h₀ h₁
  exact h.symm

theorem modelMark_eq (i : ℕ) (x : (system.Z i).carrier) :
    system.mark (baseOf modelMarks) (startOf modelMarks) modelStops i x = x.val.val := by
  obtain ⟨h₀, h₁⟩ := modelReads i x
  exact Prod.ext h₀ h₁

theorem oddLower_incoming (j : ℕ) (hj : j % 2 ≠ 0) (y : (system.Z j).lower) :
    ∃ i : FirstLayer, y ∈ Incoming (system.Z i.val) (system.Z j) := by
  have ht : y.val.val.2 = half := by simpa [modelStart, hj] using lower_time j y
  generalize h : y.val.val.1 = p
  cases p with
  | inl p =>
    refine ⟨⟨0, rfl⟩, ?_⟩
    change y.val ∈ (rawTriad 0).upper
    exact (upper0 _).mpr ⟨⟨p, h.symm⟩, ht⟩
  | inr p =>
    refine ⟨⟨2, rfl⟩, ?_⟩
    change y.val ∈ (rawTriad 2).upper
    exact (upper2 _).mpr ⟨⟨p, h.symm⟩, ht⟩

theorem modelIncoming_eq (i : FirstLayer) (j : ℕ) (hj : j % 2 ≠ 0)
    (z : Incoming (system.Z i.val) (system.Z j)) :
    incomingMark (system.product i.val) (baseOf modelMarks i.val) (modelStops i.val) z =
      modelMarks j z.val := by
  have h := line_read i.val (firstRead (system.product i.val) z) 1
  rw [firstRead_ends_at (system.product i.val) z, affineTime_one] at h
  have hp := congrArg Prod.fst h.symm
  change ((firstRead (system.product i.val) z).val.val.1, modelStop i.val) =
    (z.val.val.val.1, modelStart j)
  refine Prod.ext hp ?_
  simp [modelStart, modelStop, i.property, hj]

def modelPasting : SeamPastingInput system where
  first := modelMarks
  stop := modelStops
  otherPiece := fun _ => ∅
  otherMark := fun _ => emptyMap _ _
  otherClosed := fun _ => isClosed_empty
  cover := by
    intro j hj
    apply eq_univ_of_forall
    intro y
    obtain ⟨i, hi⟩ := oddLower_incoming j hj y
    exact mem_iUnion.mpr ⟨some i, hi⟩
  agree := by
    intro j hj k l z hk hl
    cases k with
    | none => exact hk.elim
    | some i =>
      cases l with
      | none => exact hl.elim
      | some l =>
        have h₀ := modelIncoming_eq i j hj ⟨z, hk⟩
        have h₁ := modelIncoming_eq l j hj ⟨z, hl⟩
        exact h₀.trans h₁.symm

theorem modelAdapter_marks (A : AllSeamReads system modelPasting) : A.mark = modelMarks := by
  funext j
  by_cases hj : j % 2 = 0
  · exact A.first_eq j hj
  · apply ContinuousMap.ext
    intro y
    obtain ⟨i, hi⟩ := oddLower_incoming j hj y
    exact (A.piece_eq j hj (some i) ⟨y, hi⟩).trans (modelIncoming_eq i j hj ⟨y, hi⟩)

theorem modelRemainder : ItineraryRemainder system modelMarks modelStops where
  window := by
    intro i y
    change modelStart i < modelStop i
    by_cases h : i % 2 = 0 <;> simp [modelStart, modelStop, h, zero_half, half_one]
  first_start := by intro i y h; change modelStart i = 0; simp [modelStart, h]
  last_stop := by intro i y h; change modelStop i = 1; simp [modelStop, h]
  physical_root := by
    intro i y p
    change y.val = bottom (modelU : Set Base) p ↔ y.val.val.1 = p ∧ modelStart i = 0
    constructor
    · intro h
      have hb := congrArg (fun w : Ambient => w.val.1) h
      have ht := congrArg (fun w : Ambient => w.val.2) h
      exact ⟨hb, (lower_time i y).symm.trans ht⟩
    · rintro ⟨hb, ht⟩
      exact Subtype.ext (Prod.ext hb ((lower_time i y).trans ht))
  bottom_cover := by
    intro p
    cases p with
    | inl p =>
      refine ⟨0, ?_⟩
      change bottom (modelU : Set Base) (left p) ∈ (rawTriad 0).lower
      exact (lower0 _).mpr ⟨mem_range_self _, rfl⟩
    | inr p =>
      refine ⟨2, ?_⟩
      change bottom (modelU : Set Base) (right p) ∈ (rawTriad 2).lower
      exact (lower2 _).mpr ⟨mem_range_self _, rfl⟩
  forward := by
    intro i y h
    change modelStop i < 1 at h
    have hei : i % 2 = 0 := by
      by_contra hn
      simp [modelStop, hn] at h
    refine ⟨1, ?_⟩
    change ((system.product i).e.symm (y, 1)).val ∈ (rawTriad 1).upper
    have ht := congrArg Prod.snd (line_read i y 1)
    exact (upper1 _).mpr (by simpa [modelStop, hei, affineTime_one] using ht)
  backward := by
    intro j y h
    change 0 < modelStart j at h
    have hj : j % 2 ≠ 0 := by intro he; simp [modelStart, he] at h
    obtain ⟨i, hi⟩ := oddLower_incoming j hj y
    exact ⟨i.val, hi⟩
  side_agree := by
    intro i j x hi _
    rw [flow_side_empty] at hi
    exact hi.elim
  unique := by
    intro i j x y h
    rw [modelMark_eq, modelMark_eq] at h
    exact Subtype.ext h

def modelItinerary : Itinerary system := by
  let A := (allSeamsAdapter_holds rawSystem modelIncidence modelPasting).some
  have h : ItineraryRemainder system A.mark modelPasting.stop := by
    rw [modelAdapter_marks A]
    exact modelRemainder
  exact itineraryOfSeams A h

theorem modelItinerary_nonvacuous :
    Nonempty (AllSeamReads system modelPasting) ∧ Nonempty (Itinerary system) ∧
    (∀ i ≥ 3, (system.Z i).carrier = ∅) :=
  ⟨allSeamsAdapter_holds rawSystem modelIncidence modelPasting, ⟨modelItinerary⟩,
    fun i hi => (oriented_carrier flipEven i (rawTriad i)).trans
      (by rw [raw_empty_of_large hi]; rfl)⟩

end Poincare4D.H7S.R3.Model
