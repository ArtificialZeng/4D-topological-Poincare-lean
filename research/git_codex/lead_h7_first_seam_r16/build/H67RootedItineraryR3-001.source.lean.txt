import H67RootedPastingR3

/-! The physical-root construction takes care of the forced clauses.
Only the actual exits, clock inequalities, shared-side marks and global uniqueness are inputs. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 ProperCobordism H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

def EvenLowerPhysicalLeaf (S : ChunkSystem U) : Prop :=
  ∀ i, i % 2 = 0 → (S.Z i).lower ⊆ range (bottom (U : Set P))

def EvenStopPositiveLeaf (S : ChunkSystem U) (stop : Stops S) : Prop :=
  ∀ i, i % 2 = 0 → ∀ y, 0 < stop i y

def IncomingStopBeforeOneLeaf (S : ChunkSystem U) (stop : Stops S) : Prop :=
  ∀ (i : FirstLayer) j, j % 2 ≠ 0 →
    ∀ y : Incoming (S.Z i.val) (S.Z j), stop i.val (firstRead (S.product i.val) y) < 1

def EvenEarlyExitLeaf (S : ChunkSystem U) (stop : Stops S) : Prop :=
  ∀ i, i % 2 = 0 → ∀ y : (S.Z i).lower, stop i y < 1 →
    ∃ j, ((S.product i).e.symm (y,1)).val ∈ (S.Z j).lower

def MarkInjectivityLeaf (S : ChunkSystem U) (M : LowerMarks S) (stop : Stops S) : Prop :=
  ∀ i j (x : (S.Z i).carrier) (y : (S.Z j).carrier),
    S.mark (baseOf M) (startOf M) stop i x =
      S.mark (baseOf M) (startOf M) stop j y → x.val = y.val

variable {S : ChunkSystem U} {stop : Stops S} {read : BottomReadLeaf S}
  {sources : OddRootSourcesLeaf S} {agree : IncomingAgreementLeaf S stop}

theorem mark_eq_on_bottom (A : AllSeamReads S (rootedPasting S stop read sources agree))
    {i : ℕ} (y : (S.Z i).lower) (hb : y ∈ bottomPiece S i) :
    A.mark i y = physicalRootMark S i y := by
  by_cases hi : i % 2 = 0
  · exact congrArg (fun f : C((S.Z i).lower, P × unitInterval) => f y) (A.first_eq i hi)
  · exact A.piece_eq i hi none ⟨y,hb⟩

theorem mark_eq_on_incoming (A : AllSeamReads S (rootedPasting S stop read sources agree))
    {i : FirstLayer} {j : ℕ} (hj : j % 2 ≠ 0) (y : Incoming (S.Z i.val) (S.Z j)) :
    A.mark j y.val =
      ((firstRead (S.product i.val) y).val.val.1, stop i.val (firstRead (S.product i.val) y)) := by
  have h := A.piece_eq j hj (some i) y
  change A.mark j y.val = rootedIncomingMark S stop j i y at h
  simpa [rootedIncomingMark, incomingMark, physicalRootMark_apply, i.property] using h

theorem rooted_bottom_cover (S : ChunkSystem U) (read : BottomReadLeaf S) :
    ∀ p : P, ∃ i, bottom (U : Set P) p ∈ (S.Z i).lower := by
  intro p
  obtain ⟨i,h⟩ := S.cover (bottom (U : Set P) p)
  exact ⟨i, read i _ h (mem_range_self p)⟩

theorem rootedRemainder (A : AllSeamReads S (rootedPasting S stop read sources agree))
    (evenRoot : EvenLowerPhysicalLeaf S)
    (positive : EvenStopPositiveLeaf S stop) (incoming : IncomingStopBeforeOneLeaf S stop)
    (exits : EvenEarlyExitLeaf S stop)
    (sides : NormalizedSideAgreement S A.mark (finalStops S stop))
    (injective : MarkInjectivityLeaf S A.mark (finalStops S stop)) :
    ItineraryRemainder S A.mark (finalStops S stop) := by
  have hroot (i : ℕ) (y : (S.Z i).lower) (hb : y ∈ bottomPiece S i) :
      baseOf A.mark i y = y.val.val.1 ∧ startOf A.mark i y = 0 := by
    have heq := (mark_eq_on_bottom A y hb).trans (physicalRootMark_apply S i y)
    change (A.mark i y).1 = y.val.val.1 ∧ (A.mark i y).2 = 0
    rw [heq]
    exact ⟨rfl,rfl⟩
  have hsource (j : ℕ) (y : (S.Z j).lower) (hb : y ∉ bottomPiece S j) :
      ∃ i : FirstLayer, ∃ hi : y ∈ Incoming (S.Z i.val) (S.Z j),
        startOf A.mark j y = stop i.val (firstRead (S.product i.val) ⟨y,hi⟩) := by
    have hj : j % 2 ≠ 0 := fun h => hb (evenRoot j h y.property)
    obtain ⟨i,hi⟩ := (sources j hj y).resolve_left hb
    exact ⟨i,hi,congrArg Prod.snd (mark_eq_on_incoming A hj ⟨y,hi⟩)⟩
  refine ⟨?_, ?_, ?_, ?_, rooted_bottom_cover S read, ?_, ?_, sides, injective⟩
  · intro i y
    by_cases hi : i % 2 = 0
    · rw [(hroot i y (evenRoot i hi y.property)).2, finalStops_even stop i hi]
      exact positive i hi y
    · rw [finalStops_odd stop i hi]
      change startOf A.mark i y < 1
      by_cases hb : y ∈ bottomPiece S i
      · rw [(hroot i y hb).2]; norm_num
      · obtain ⟨j,hj,hclock⟩ := hsource i y hb
        rw [hclock]
        exact incoming j i hi ⟨y,hj⟩
  · intro i y hi
    exact (hroot i y (evenRoot i hi y.property)).2
  · intro i y hi
    rw [finalStops_odd stop i hi]
    rfl
  · intro i y p
    constructor
    · intro hp
      have hb : y ∈ bottomPiece S i := ⟨p,hp.symm⟩
      exact ⟨(hroot i y hb).1.trans (congrArg (fun x : W U => x.val.1) hp), (hroot i y hb).2⟩
    · rintro ⟨hp,hz⟩
      have hb : y ∈ bottomPiece S i := by
        by_contra hn
        obtain ⟨j,hw,hj⟩ := hsource i y hn
        have hpos := positive j.val j.property (firstRead (S.product j.val) ⟨y,hw⟩)
        rw [← hj, hz] at hpos
        exact (lt_irrefl _) hpos
      apply Subtype.ext
      exact Prod.ext ((hroot i y hb).1.symm.trans hp) ((mem_physicalBottom_iff y.val).mp hb)
  · intro i y ht
    by_cases hi : i % 2 = 0
    · rw [finalStops_even stop i hi] at ht
      exact exits i hi y ht
    · rw [finalStops_odd stop i hi] at ht
      exact ((lt_irrefl (1 : unitInterval)) ht).elim
  · intro j y hy
    have hb : y ∉ bottomPiece S j := by
      intro hmem
      rw [(hroot j y hmem).2] at hy
      exact (lt_irrefl _) hy
    obtain ⟨i,hi,_⟩ := hsource j y hb
    exact ⟨i.val, hi⟩

end Poincare4D.H67.R3
