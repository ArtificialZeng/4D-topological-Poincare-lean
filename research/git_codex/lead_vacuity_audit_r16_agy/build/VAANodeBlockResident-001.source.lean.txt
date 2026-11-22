import CorrectedStageR3
import Poincare4D.ExplicitFiniteTubeProtection

/-!
# VAA Node-Block Isolation Helpers

Purely topological isolation lemmas for `nodeBlock Q m v` inside `Handle Q`:
- `nodeBlock_resident`: a depth-`m` block point missing its incoming `correctedMark` and all
  outgoing `explicitAttachMap`s lies in `interior (range (nodeBlock Q m v))` inside `Handle Q`;
- `child_off_correctedMark_not_mem_stageSet`: a depth-`(m+1)` block point missing its incoming
  `correctedMark` lies outside `stageSet Q m`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open Set Topology

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open PlacementContractR3 (Handle Block stageSet blockIn stageSet_mono)
open CassonDesignRealization.ArbitraryTree
  (region nodeEmbedding isClosedEmbedding_nodeEmbedding region_layer_cover region_nested
   disjoint_regions nodeBlock isClosedEmbedding_nodeBlock node_overlap block)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

/-- Incoming `correctedMark` is disjoint from every outgoing `explicitAttachMap` in any block. -/
theorem correctedMark_ne_attach {n : ℕ} (sign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) (a : FiniteKinkPorts.OuterTorus n)
    (b : FiniteKinkPorts.OuterTorus (count k)) :
    FiniteCorrectedOuterMark.correctedMark sign a ≠
      CoreFramedTubeBridge.explicitAttachMap sign count k b := by
  intro h
  have ht : CoreFramedTubeBridge.explicitAttachMap sign count k b ∈
      range (ExplicitFiniteGeneratorTubes.tube sign k) := ⟨_, rfl⟩
  have hc : CoreFramedTubeBridge.explicitAttachMap sign count k b ∈
      range (FiniteChildOuterCollar.collar sign) := by
    rw [← h]
    exact ⟨(FiniteCorrectedOuterMark.markingTwist sign a, 0),
      FiniteChildOuterCollar.collar_zero sign _⟩
  exact Set.disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tube_outerCollar sign k) ht hc

/-- Every point of `Handle Q` belongs either to `stageSet Q m` or to a depth-`(m+1)` region. -/
theorem stage_or_depthSucc (Q : LevelTree) : ∀ (m : ℕ) (x : Handle Q),
    x ∈ stageSet Q m ∨ x ∈ ⋃ w : Vertex Q (m + 1), region Q (m + 1) w
  | 0, x => by
    have hx : x ∈ region Q 0 (rootVertex Q) := ⟨x, rfl⟩
    rw [region_layer_cover] at hx
    rcases hx with ⟨p, rfl⟩ | hx
    · exact Or.inl (blockIn Q 0 0 le_rfl (rootVertex Q) p).property
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨(Q.children 0).symm ⟨rootVertex Q, k⟩, hk⟩)
  | m + 1, x => by
    rcases stage_or_depthSucc Q m x with hx | hx
    · exact Or.inl (stageSet_mono Q (Nat.le_succ m) hx)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hx
      rw [region_layer_cover] at hv
      rcases hv with ⟨p, rfl⟩ | hv
      · exact Or.inl (blockIn Q (m + 1) (m + 1) le_rfl v p).property
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hv
        exact Or.inr (mem_iUnion.mpr ⟨(Q.children (m + 1)).symm ⟨v, k⟩, hk⟩)

/-- A depth-`m` block point missing all outgoing attaching maps misses every depth-`(m+1)` region. -/
theorem misses_depthSucc (Q : LevelTree) (m : ℕ) (v : Vertex Q m) (p : Block (Q.sign m v))
    (hout : ∀ (count : Fin (Q.kinkCount m v) → ℕ) (j : Fin (Q.kinkCount m v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign m v) count j)) :
    nodeBlock Q m v p ∉ ⋃ w : Vertex Q (m + 1), region Q (m + 1) w := by
  intro hp
  obtain ⟨w, hw⟩ := mem_iUnion.mp hp
  by_cases hv : v = (Q.children m w).1
  · subst v
    exact hout _ (Q.children m w).2 ((node_overlap Q m w p).mp hw)
  · exact Set.disjoint_left.mp (disjoint_regions Q m hv)
      ⟨block (Q.sign m v) p, rfl⟩ (region_nested Q m w hw)

private theorem mem_region_ancestor (Q : LevelTree) :
    ∀ (d k : ℕ) (w : Vertex Q (d + k)) (x : Handle Q),
      x ∈ region Q (d + k) w → ∃ u : Vertex Q d, x ∈ region Q d u
  | _d, 0, w, _x, hx => ⟨w, hx⟩
  | d, k + 1, w, x, hx =>
    mem_region_ancestor Q d k (Q.children (d + k) w).1 x (region_nested Q (d + k) w hx)

private theorem nodeBlock_not_mem_grandchild_region (Q : LevelTree) (d : ℕ)
    (v : Vertex Q d) (q : Block (Q.sign d v)) (u : Vertex Q (d + 2)) :
    nodeBlock Q d v q ∉ region Q (d + 2) u := by
  intro hx
  set w : Vertex Q (d + 1) := (Q.children (d + 1) u).1
  have hxw : nodeBlock Q d v q ∈ region Q (d + 1) w := region_nested Q (d + 1) u hx
  by_cases hv : v = (Q.children d w).1
  · subst v
    obtain ⟨t, ht⟩ := (node_overlap Q d w q).mp hxw
    have heq : nodeBlock Q d (Q.children d w).1 q =
        nodeBlock Q (d + 1) w (FiniteCorrectedOuterMark.correctedMark (Q.sign (d + 1) w) t) := by
      rw [← ht]
      exact (adjacent_block_equal_iff Q d w _ _).mpr ⟨t, rfl, rfl⟩
    rw [heq] at hx
    obtain ⟨t', ht'⟩ := (node_overlap Q (d + 1) u
      (FiniteCorrectedOuterMark.correctedMark (Q.sign (d + 1) w) t)).mp hx
    exact correctedMark_ne_attach (Q.sign (d + 1) w)
      (fun _ => Q.kinkCount (d + 2) u)
      (Q.children (d + 1) u).2 t t' ht'.symm
  · exact Set.disjoint_left.mp (disjoint_regions Q d hv)
      ⟨block (Q.sign d v) q, rfl⟩ (region_nested Q d w hxw)

/-- A depth-`m` block point off its incoming `correctedMark` misses every strictly shallower block. -/
theorem misses_shallower (Q : LevelTree) (m : ℕ) (v : Vertex Q m) (p : Block (Q.sign m v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign m v)))
    (d : ℕ) (hd : d < m) (u : Vertex Q d) (q : Block (Q.sign d u)) :
    nodeBlock Q d u q ≠ nodeBlock Q m v p := by
  intro he
  have hmem : nodeBlock Q d u q ∈ region Q m v := by
    rw [he]; exact ⟨block (Q.sign m v) p, rfl⟩
  by_cases hdm : d + 1 = m
  · subst hdm
    by_cases hu : u = (Q.children d v).1
    · subst u
      obtain ⟨t, _, ht⟩ := (adjacent_block_equal_iff Q d v q p).mp he
      exact hin ⟨t, ht.symm⟩
    · exact Set.disjoint_left.mp (disjoint_regions Q d hu)
        ⟨block (Q.sign d u) q, rfl⟩ (region_nested Q d v hmem)
  · have h2 : d + 2 ≤ m := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    subst hk
    obtain ⟨w, hw⟩ := mem_region_ancestor Q (d + 2) k v _ hmem
    exact nodeBlock_not_mem_grandchild_region Q d u q w hw

/-- A depth-`(m+1)` block point off its incoming `correctedMark` lies outside `stageSet Q m`. -/
theorem child_off_correctedMark_not_mem_stageSet (Q : LevelTree) (m : ℕ)
    (w : Vertex Q (m + 1)) (p : Block (Q.sign (m + 1) w))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign (m + 1) w))) :
    nodeBlock Q (m + 1) w p ∉ stageSet Q m := by
  intro hx
  obtain ⟨⟨d, hd⟩, hx⟩ := mem_iUnion.mp hx
  obtain ⟨u, q, he⟩ := mem_iUnion.mp hx
  exact misses_shallower Q (m + 1) w p hin d (by omega) u q he

/-- A depth-`m` block point off its incoming mark and outgoing attaching maps lies in the
interior of `range (nodeBlock Q m v)` inside `Handle Q`. -/
theorem nodeBlock_resident (Q : LevelTree) (m : ℕ) (v : Vertex Q m) (p : Block (Q.sign m v))
    (hin : p ∉ range (FiniteCorrectedOuterMark.correctedMark (Q.sign m v)))
    (hout : ∀ (count : Fin (Q.kinkCount m v) → ℕ) (j : Fin (Q.kinkCount m v)),
      p ∉ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign m v) count j)) :
    nodeBlock Q m v p ∈ interior (range (nodeBlock Q m v)) := by
  let C_low : Set (Handle Q) := ⋃ d : Fin m, ⋃ u : Vertex Q d.val, range (nodeBlock Q d.val u)
  let C_sib : Set (Handle Q) := ⋃ u : Vertex Q m, ⋃ _ : u ≠ v, range (nodeBlock Q m u)
  let C_hi : Set (Handle Q) := ⋃ w : Vertex Q (m + 1), region Q (m + 1) w
  let C := C_low ∪ C_sib ∪ C_hi
  have hC_low : IsClosed C_low :=
    isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun u =>
      (isClosedEmbedding_nodeBlock Q d.val u).isClosed_range
  have hC_sib : IsClosed C_sib :=
    isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ =>
      (isClosedEmbedding_nodeBlock Q m u).isClosed_range
  have hC_hi : IsClosed C_hi :=
    isClosed_iUnion_of_finite fun w =>
      show IsClosed (range (nodeEmbedding Q (m + 1) w)) from
        (isClosedEmbedding_nodeEmbedding Q (m + 1) w).isClosed_range
  have hC : IsClosed C := (hC_low.union hC_sib).union hC_hi
  have hxC : nodeBlock Q m v p ∉ C := by
    rintro ((h | h) | h)
    · obtain ⟨d, hd⟩ := mem_iUnion.mp h
      obtain ⟨u, q, hq⟩ := mem_iUnion.mp hd
      exact misses_shallower Q m v p hin d.val d.isLt u q hq
    · obtain ⟨u, hu⟩ := mem_iUnion.mp h
      obtain ⟨hne, q, hq⟩ := mem_iUnion.mp hu
      exact Set.disjoint_left.mp (disjoint_regions Q m hne)
        ⟨block (Q.sign m u) q, hq⟩ ⟨block (Q.sign m v) p, rfl⟩
    · exact misses_depthSucc Q m v p hout h
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hC.isOpen_compl.mem_nhds hxC) ?_)
  intro y hy
  rcases stage_or_depthSucc Q m y with hst | hhi
  · obtain ⟨⟨d, hd⟩, hy'⟩ := mem_iUnion.mp hst
    obtain ⟨u, q, rfl⟩ := mem_iUnion.mp hy'
    by_cases hdm : d < m
    · exact (hy (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨d, hdm⟩, mem_iUnion.mpr ⟨u, q, rfl⟩⟩)))).elim
    · have heq : d = m := by omega
      subst heq
      by_cases huv : u = v
      · subst huv; exact ⟨q, rfl⟩
      · exact (hy (Or.inl (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨huv, q, rfl⟩⟩)))).elim
  · exact (hy (Or.inr hhi)).elim

end Poincare4D.VAA
