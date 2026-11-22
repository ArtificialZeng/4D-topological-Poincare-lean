import R3CB4Initial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (Plane)

def literalCore (Q : LevelTree) (a : PortIndex Q 1) : Set (Complement Q) :=
  Subtype.val ⁻¹' extendedCoreSet Q a

theorem literalCore_isClosed (Q : LevelTree) (a : PortIndex Q 1) :
    IsClosed (literalCore Q a) := by
  unfold literalCore
  rw [extendedCoreSet_read]
  have he : (Subtype.val : Complement Q → Stage Q 2) ⁻¹'
      ((range (extDisk Q a) ∪ range (extCylinder Q a)) \
        lowerSpine (SpinesR3Assembly.finiteSpines Q 2) 1) =
      Subtype.val ⁻¹' (range (extDisk Q a) ∪ range (extCylinder Q a)) := by
    ext x
    exact ⟨And.left,fun hx => ⟨hx,x.property⟩⟩
  rw [he]
  exact ((isCompact_range (extDisk Q a).continuous).union
    (isCompact_range (extCylinder Q a).continuous)).isClosed.preimage continuous_subtype_val

theorem literalCore_pairwise (Q : LevelTree) :
    Pairwise (fun a b : PortIndex Q 1 => Disjoint (literalCore Q a) (literalCore Q b)) :=
  fun _ _ hab => (extendedCoreSet_pairwiseDisjoint Q hab).preimage _

/-- Compact subsets of a finite, disjoint family can be placed in disjoint
windows inside prescribed open regions. -/
theorem finite_disjoint_compact_windows {ι X : Type*} [Finite ι] [TopologicalSpace X] [T2Space X]
    (K O : ι → Set X) (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ K i ⊆ U i ∧ U i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (U i) (U j)) := by
  have sep (i j : ι) (h : i ≠ j) : SeparatedNhds (K i) (K j) :=
    SeparatedNhds.of_isCompact_isCompact_isClosed (hK i) (hK j) (hK j).isClosed (hd h)
  choose V W hV hW hkV hkW hVW using sep
  let U (i : ι) := O i ∩ ⋂ j : {j // i ≠ j}, V i j.val j.property ∩ W j.val i j.property.symm
  refine ⟨U,fun i => ⟨(hO i).inter (isOpen_iInter_of_finite fun j =>
      (hV i j.val j.property).inter (hW j.val i j.property.symm)),
    fun _ h => ⟨hKO i h,mem_iInter.mpr fun j => ⟨hkV i j.val j.property h,hkW j.val i j.property.symm h⟩⟩,
    inter_subset_left⟩,?_⟩
  intro i j h
  exact (hVW i j h).mono (fun _ hp => (mem_iInter.mp hp.2 ⟨j,h⟩).1)
    (fun _ hp => (mem_iInter.mp hp.2 ⟨i,h.symm⟩).2)

/-- The preserved-image checks for a future local smoothing can use windows
that miss every other actual extended core as well as every other window. -/
theorem literalCore_smoothing_windows (Q : LevelTree)
    (K O : PortIndex Q 1 → Set (Complement Q))
    (hK : ∀ a, IsCompact (K a)) (hKC : ∀ a, K a ⊆ literalCore Q a)
    (hO : ∀ a, IsOpen (O a)) (hKO : ∀ a, K a ⊆ O a) :
    ∃ U : PortIndex Q 1 → Set (Complement Q),
      (∀ a, IsOpen (U a) ∧ K a ⊆ U a ∧ U a ⊆ O a) ∧
      Pairwise (fun a b => Disjoint (U a) (U b)) ∧
      ∀ a b, a ≠ b → Disjoint (U a) (literalCore Q b) := by
  let C (a : PortIndex Q 1) : Set (Complement Q) :=
    ⋃ b : {b : PortIndex Q 1 // a ≠ b}, literalCore Q b.val
  let O' (a : PortIndex Q 1) : Set (Complement Q) := O a ∩ (C a)ᶜ
  have hClosed (a : PortIndex Q 1) : IsClosed (C a) := by
    dsimp only [C]
    exact isClosed_iUnion_of_finite (fun (b : {b : PortIndex Q 1 // a ≠ b}) =>
      literalCore_isClosed Q b.val)
  have hO' (a : PortIndex Q 1) : IsOpen (O' a) := (hO a).inter (hClosed a).isOpen_compl
  have hK' (a : PortIndex Q 1) : K a ⊆ O' a := by
    intro x hx
    refine ⟨hKO a hx,fun he => ?_⟩
    change x ∈ ⋃ b : {b : PortIndex Q 1 // a ≠ b}, literalCore Q b.val at he
    obtain ⟨b,hb⟩ := mem_iUnion.mp he
    exact disjoint_left.mp (literalCore_pairwise Q b.property) (hKC a hx) hb
  have hSep : Pairwise (fun a b => Disjoint (K a) (K b)) := by
    intro a b hab
    exact (literalCore_pairwise Q hab).mono (hKC a) (hKC b)
  obtain ⟨U,hU,hdisj⟩ := finite_disjoint_compact_windows K O' hK hO' hK' hSep
  refine ⟨U,fun a => ⟨(hU a).1,(hU a).2.1,?_⟩,hdisj,?_⟩
  · intro x hx
    exact ((hU a).2.2 hx).1
  · intro a b hab
    apply disjoint_left.mpr
    intro x hx hb
    have hu : x ∈ O' a := (hU a).2.2 hx
    have hc : x ∈ C a := by
      change x ∈ ⋃ c : {c : PortIndex Q 1 // a ≠ c}, literalCore Q c.val
      exact mem_iUnion.mpr ⟨⟨b,hab⟩,hb⟩
    exact hu.2 hc

/-- A slice of a local smoothing has off-boundary separated cores provided
its changed portion is read in the protected windows. -/
theorem smoothing_slice_off_boundary_and_disjoint {Q : LevelTree}
    (f : PortIndex Q 1 → C(Plane,Complement Q)) (U : PortIndex Q 1 → Set (Complement Q))
    (hread : ∀ a, range (f a) ⊆ literalCore Q a ∪ U a)
    (hborder : ∀ a ⦃x⦄, x ∈ U a → x.val ∉ physicalBoundary Q 2)
    (hU : Pairwise (fun a b => Disjoint (U a) (U b)))
    (hUL : ∀ a b, a ≠ b → Disjoint (U a) (literalCore Q b)) :
    (∀ a z, (f a z).val ∉ physicalBoundary Q 2) ∧
      Pairwise (fun a b => Disjoint (range (f a)) (range (f b))) := by
  refine ⟨fun a z => ?_,fun a b hab => ?_⟩
  · rcases hread a (mem_range_self z) with hx | hx
    · exact fun hb => disjoint_left.mp (extendedCoreSet_off_physicalBoundary Q a) hx hb
    · exact hborder a hx
  · apply Disjoint.mono (hread a) (hread b)
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨literalCore_pairwise Q hab,(hUL b a hab.symm).symm⟩,hUL a b hab,hU hab⟩

end Poincare4D.Row34R3
