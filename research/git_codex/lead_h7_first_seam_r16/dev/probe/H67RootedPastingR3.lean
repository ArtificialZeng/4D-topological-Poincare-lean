import H7SFrameR3

/-! Use the physical bottom as the complementary closed piece. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.H67.R3

open Section10Skeleton Section10H6 ProperCobordism H7S

variable {P : Type} [TopologicalSpace P] {U : Opens P}

theorem mem_physicalBottom_iff (x : W U) :
    x ∈ range (bottom (U : Set P)) ↔ x.val.2 = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro h
    exact ⟨x.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩

def physicalRootMark (S : ChunkSystem U) (i : ℕ) : C((S.Z i).lower, P × unitInterval) :=
  ⟨fun y => (y.val.val.1, 0),
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      continuous_const⟩

theorem physicalRootMark_apply (S : ChunkSystem U) (i : ℕ) (y : (S.Z i).lower) :
    physicalRootMark S i y = (y.val.val.1, 0) := rfl

def bottomPiece (S : ChunkSystem U) (i : ℕ) : Set (S.Z i).lower :=
  {y | y.val ∈ range (bottom (U : Set P))}

theorem bottomPiece_closed (S : ChunkSystem U) (i : ℕ) : IsClosed (bottomPiece S i) := by
  change IsClosed {y : (S.Z i).lower | y.val ∈ range (bottom (U : Set P))}
  simp only [mem_physicalBottom_iff]
  exact isClosed_singleton.preimage
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

/-- Actual bottom points on the oriented charts are read as lower points. -/
def BottomReadLeaf (S : ChunkSystem U) : Prop :=
  ∀ i (x : W U), x ∈ (S.Z i).carrier → x ∈ range (bottom (U : Set P)) → x ∈ (S.Z i).lower

/-- The odd lower boundary consists of actual bottom points and even incoming endpoints. -/
def OddRootSourcesLeaf (S : ChunkSystem U) : Prop :=
  ∀ j, j % 2 ≠ 0 → ∀ y : (S.Z j).lower,
    y ∈ bottomPiece S j ∨ ∃ i : FirstLayer, y ∈ Incoming (S.Z i.val) (S.Z j)

def finalStops (S : ChunkSystem U) (stop : Stops S) : Stops S :=
  fun i => if i % 2 = 0 then stop i else .const _ 1

@[simp] theorem finalStops_even {S : ChunkSystem U} (stop : Stops S) (i : ℕ) (hi : i % 2 = 0) :
    finalStops S stop i = stop i := by simp [finalStops, hi]

@[simp] theorem finalStops_odd {S : ChunkSystem U} (stop : Stops S) (i : ℕ) (hi : i % 2 ≠ 0) :
    finalStops S stop i = .const _ 1 := by simp [finalStops, hi]

/-- Read one labelled endpoint on the original first-layer product. -/
def rootedIncomingMark (S : ChunkSystem U) (stop : Stops S) (j : ℕ) (i : FirstLayer) :
    C(Incoming (S.Z i.val) (S.Z j), P × unitInterval) :=
  incomingMark (S.product i.val) (ContinuousMap.fst.comp (physicalRootMark S i.val))
    (finalStops S stop i.val)

/-- Exactly the remaining agreement of different labelled incoming reads. -/
def IncomingAgreementLeaf (S : ChunkSystem U) (stop : Stops S) : Prop :=
  ∀ j, j % 2 ≠ 0 → ∀ (i i' : FirstLayer) (y : (S.Z j).lower)
    (h : y ∈ Incoming (S.Z i.val) (S.Z j)) (h' : y ∈ Incoming (S.Z i'.val) (S.Z j)),
    rootedIncomingMark S stop j i ⟨y,h⟩ = rootedIncomingMark S stop j i' ⟨y,h'⟩

theorem incoming_not_bottom {S : ChunkSystem U} (bottomRead : BottomReadLeaf S)
    {i j : ℕ} {y : (S.Z j).lower} (hy : y ∈ Incoming (S.Z i) (S.Z j)) :
    y ∉ bottomPiece S j := by
  intro hb
  exact disjoint_left.mp (S.certificate i).ends_disjoint
    (bottomRead i y.val ((S.Z i).upper_in hy) hb) hy

def rootedPasting (S : ChunkSystem U) (stop : Stops S)
    (bottomRead : BottomReadLeaf S) (sources : OddRootSourcesLeaf S)
    (agree : IncomingAgreementLeaf S stop) : SeamPastingInput S where
  first := physicalRootMark S
  stop := finalStops S stop
  otherPiece := bottomPiece S
  otherMark := fun j => (physicalRootMark S j).comp ⟨Subtype.val, continuous_subtype_val⟩
  otherClosed := bottomPiece_closed S
  cover := by
    intro j hj
    apply eq_univ_of_forall
    intro y
    rcases sources j hj y with h | ⟨i, h⟩
    · exact mem_iUnion.mpr ⟨none,h⟩
    · exact mem_iUnion.mpr ⟨some i,h⟩
  agree := by
    intro j hj k l y hk hl
    cases k with
    | none =>
      cases l with
      | none => rfl
      | some i => exact (incoming_not_bottom bottomRead hl hk).elim
    | some i =>
      cases l with
      | none => exact (incoming_not_bottom bottomRead hk hl).elim
      | some i' => exact agree j hj i i' y hk hl

end Poincare4D.H67.R3
