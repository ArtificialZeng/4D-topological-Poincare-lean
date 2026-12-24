/-
Copyright (c) 2026 DeepSeek Lean proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Maps.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Disjoint locally finite corridors around a locally finite closed family

Let `S : ι → Set M` be a locally finite family of pairwise disjoint closed sets in a
paracompact Hausdorff space, and let `W i` be open neighborhoods of `S i`.  We construct
locally finite open sets `U i` with `S i ⊆ U i`, `closure (U i) ⊆ W i`, and pairwise
disjoint closures.

The proof uses paracompactness once, via `precise_refinement`, to expand `S` to a
locally finite open family `G i` with `S i ⊆ G i` and `closure (G i) ⊆ W i`.  The union
of all the other closed sets is closed by restricted local finiteness, so normality
expands `S i` inside `G i ∩ W i ∩ (⋃ j ≠ i, S j)ᶜ` to an open `A i`.  Deleting the
closures of the other `A j` gives pairwise disjoint open `B i` containing `S i`, and one
more normal shrinking puts `S i` inside an open `U i` whose closure lies in `B i`.
-/

open Set Function
open scoped Topology

noncomputable section

variable {M ι : Type*} [TopologicalSpace M]

namespace DisjointCorridors

/-- Disjoint locally finite open corridors. -/
theorem exists_locallyFinite_disjoint_open_thickenings
    [T2Space M] [ParacompactSpace M]
    (S W : ι → Set M)
    (hS : ∀ i, IsClosed (S i)) (hLF : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hW : ∀ i, IsOpen (W i)) (hSW : ∀ i, S i ⊆ W i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U := by
  classical
  by_cases hι : Nonempty ι
  · have : Nonempty ι := hι
    let K : Set M := ⋃ i, S i
    have hKclosed : IsClosed K := hLF.isClosed_iUnion hS
    -- the index of a point of `K`
    have huniq : ∀ x ∈ K, ∃! i, x ∈ S i := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨i, hi⟩
      refine ⟨i, hi, ?_⟩
      intro j hj
      by_contra hji
      exact (Set.disjoint_left.mp (hdisj j i hji)) hj hi
    let pick : (x : M) → x ∈ K → ι := fun x hx => (huniq x hx).choose
    have pick_mem : ∀ (x : M) (hx : x ∈ K), x ∈ S (pick x hx) :=
      fun x hx => (huniq x hx).choose_spec.1
    have pick_eq : ∀ (x : M) (hx : x ∈ K) (j : ι), x ∈ S j → j = pick x hx :=
      fun x hx j hj => (huniq x hx).choose_spec.2 j hj
    -- open neighborhoods of points, controlled with respect to `S` and `W`
    have hN : ∀ x : M, ∃ N : Set M, IsOpen N ∧ x ∈ N ∧
        (∀ hx : x ∈ K, closure N ⊆ W (pick x hx) ∧
          ∀ j, j ≠ pick x hx → Disjoint (closure N) (S j)) ∧
        (∀ _ : x ∉ K, closure N ⊆ Kᶜ) := by
      intro x
      by_cases hx : x ∈ K
      · let i := pick x hx
        have hi : x ∈ S i := pick_mem x hx
        have hxnot : ∀ j : ι, j ≠ i → x ∉ S j := by
          intro j hj hxj
          exact hj (pick_eq x hx j hxj)
        have hA : (⋂ (j) (_ : x ∉ S j), (S j)ᶜ) ∩ W i ∈ 𝓝 x :=
          Filter.inter_mem (hLF.iInter_compl_mem_nhds hS x) ((hW i).mem_nhds (hSW i hi))
        rcases mem_nhds_iff.mp hA with ⟨O, hOA, hOo, hxO⟩
        rcases normal_exists_closure_subset isClosed_singleton hOo
            (singleton_subset_iff.mpr hxO) with ⟨N, hNo, hxN, hNO⟩
        refine ⟨N, hNo, singleton_subset_iff.mp hxN, ?_, ?_⟩
        · intro hx'
          have hWi : W (pick x hx') = W i := by rw [show pick x hx' = i from rfl]
          refine ⟨hWi ▸ Subset.trans hNO (fun y hy => hOA hy |>.2), ?_⟩
          intro j hj
          rw [Set.disjoint_left]
          intro y hyN hySj
          have hyA : y ∈ ⋂ (j) (_ : x ∉ S j), (S j)ᶜ := hOA (hNO hyN) |>.1
          exact (mem_iInter₂.mp hyA j (hxnot j hj)) hySj
        · intro hx'; exact (hx' hx).elim
      · have hKopen : IsOpen (Kᶜ) := hKclosed.isOpen_compl
        rcases normal_exists_closure_subset isClosed_singleton hKopen
            (singleton_subset_iff.mpr hx) with ⟨N, hNo, hxN, hNK⟩
        refine ⟨N, hNo, singleton_subset_iff.mp hxN, ?_, ?_⟩
        · intro hx'; exact (hx hx').elim
        · intro _; exact hNK
    choose N hNo hxN hNcl hNout using hN
    -- the indexed open cover of all of `M`
    have hcover : ⋃ x, N x = univ := by
      apply eq_univ_of_forall
      intro y
      exact mem_iUnion.mpr ⟨y, hxN y⟩
    obtain ⟨Y, hYo, hYcov, hYlf, hYsub⟩ := precise_refinement N hNo hcover
    -- locally finite open expansion of `S`
    let G : ι → Set M := fun i => ⋃ z : {z : M // z ∈ S i}, Y z
    have hGo : ∀ i, IsOpen (G i) := fun i => isOpen_iUnion fun z => hYo z
    have hSsubG : ∀ i, S i ⊆ G i := by
      intro i p hp
      have hpY : p ∈ ⋃ z, Y z := by rw [hYcov]; exact mem_univ p
      rcases mem_iUnion.mp hpY with ⟨z0, hz0⟩
      have hz0S : z0 ∈ S i := by
        by_contra hzi
        by_cases hzK : (z0 : M) ∈ K
        · let j := pick z0 hzK
          have hzj : (z0 : M) ∈ S j := pick_mem z0 hzK
          have hne : i ≠ j := fun h => hzi (h ▸ hzj)
          exact (Set.disjoint_left.mp ((hNcl z0 hzK).2 i hne)) (subset_closure (hYsub z0 hz0)) hp
        · have hpK : p ∈ K := mem_iUnion.mpr ⟨i, hp⟩
          exact (hNout z0 hzK) (subset_closure (hYsub z0 hz0)) hpK
      exact mem_iUnion.mpr ⟨⟨z0, hz0S⟩, hz0⟩
    have hGcl : ∀ i, closure (G i) ⊆ W i := by
      intro i
      change closure (⋃ z, (Y ∘ Subtype.val) z : Set M) ⊆ W i
      rw [(hYlf.comp_injective Subtype.val_injective).closure_iUnion]
      refine iUnion_subset fun z => ?_
      have hzK : (z : M) ∈ K := mem_iUnion.mpr ⟨i, z.2⟩
      have hzi : pick z hzK = i := (pick_eq z hzK i z.2).symm
      exact Subset.trans (closure_mono (hYsub z)) (by simpa only [hzi] using (hNcl z hzK).1)
    have hSG : ∀ i j, i ≠ j → Disjoint (S i) (G j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro p hpSi hpGj
      rcases mem_iUnion.mp hpGj with ⟨z, hz⟩
      have hzK : (z : M) ∈ K := mem_iUnion.mpr ⟨j, z.2⟩
      have hji : pick z hzK = j := (pick_eq z hzK j z.2).symm
      have hne : i ≠ pick z hzK := fun h => hij (h.trans hji)
      exact (Set.disjoint_left.mp ((hNcl z hzK).2 i hne)) (subset_closure (hYsub z hz)) hpSi
    have hGlf : LocallyFinite G := by
      intro x
      rcases hYlf x with ⟨O, hxO, hOfin⟩
      refine ⟨O, hxO, ?_⟩
      have hsub : {i | (G i ∩ O).Nonempty} ⊆
          ⋃ z ∈ {z : M | (Y z ∩ O).Nonempty}, {i | z ∈ S i} := by
        rintro i ⟨y, hyG, hyO⟩
        rcases mem_iUnion.mp hyG with ⟨z, hz⟩
        exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨⟨y, hz, hyO⟩, z.2⟩⟩
      exact (hOfin.biUnion fun z _ => hLF.point_finite z).subset hsub
    -- Step 2: the union of all the other closed sets is closed.  In the open set
    -- `G i ∩ W i` minus this union, normality expands `S i` with controlled closure.
    let R : ι → Set M := fun i => ⋃ j : {j : ι // j ≠ i}, S j
    have hRclosed : ∀ i, IsClosed (R i) := by
      intro i
      exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hS j
    have hSR : ∀ i, S i ⊆ (R i)ᶜ := by
      intro i x hx
      simp only [R, mem_compl_iff, mem_iUnion]
      rintro ⟨j, hxj⟩
      exact (Set.disjoint_left.mp (hdisj i j (fun h => j.2 h.symm))) hx hxj
    have hZo : ∀ i, IsOpen (G i ∩ W i ∩ (R i)ᶜ) := fun i =>
      ((hGo i).inter (hW i)).inter (hRclosed i).isOpen_compl
    have hSZo : ∀ i, S i ⊆ G i ∩ W i ∩ (R i)ᶜ := fun i x hx =>
      ⟨⟨hSsubG i hx, hSW i hx⟩, hSR i hx⟩
    choose A hAo hSA hAcl using fun i =>
      normal_exists_closure_subset (hS i) (hZo i) (hSZo i)
    have hAlf : LocallyFinite A := hGlf.subset fun i x hx =>
      (hAcl i (subset_closure hx)).1.1
    have hAcl_lf : LocallyFinite (fun i => closure (A i)) := hAlf.closure
    -- Step 3: delete from `A i` the closures of all the other `A j`.
    let B : ι → Set M := fun i => A i \ ⋃ j : {j : ι // j ≠ i}, closure (A j)
    have hBclosed : ∀ i, IsClosed (⋃ j : {j : ι // j ≠ i}, closure (A j)) := by
      intro i
      exact (hAcl_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun j => isClosed_closure
    have hBo : ∀ i, IsOpen (B i) := fun i => (hAo i).sdiff (hBclosed i)
    have hSB : ∀ i, S i ⊆ B i := by
      intro i x hx
      refine ⟨hSA i hx, ?_⟩
      simp only [mem_iUnion]
      rintro ⟨j, hxj⟩
      have hxR : x ∈ R j := by
        simp only [R, mem_iUnion]
        exact ⟨⟨i, fun h => j.2 h.symm⟩, hx⟩
      exact (hAcl j hxj).2 hxR
    have hBdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact hxi.2 (mem_iUnion.mpr ⟨⟨j, hij.symm⟩, subset_closure hxj.1⟩)
    have hBA : ∀ i, B i ⊆ A i := fun i => sdiff_subset
    -- Step 4: a final normal shrinking inside the pairwise disjoint open sets `B i`.
    choose U hUo hSU hUcl using fun i =>
      normal_exists_closure_subset (hS i) (hBo i) (hSB i)
    refine ⟨U, hUo, hSU, ?_, ?_, ?_⟩
    · intro i x hx
      exact (hAcl i (subset_closure (hBA i (hUcl i hx)))).1.2
    · intro i j hij
      exact (hBdisj i j hij).mono (hUcl i) (hUcl j)
    · exact hAlf.subset fun i x hx => hBA i (hUcl i (subset_closure hx))
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i, fun x => ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩⟩


/-- Consumer: disjoint locally finite open corridors around an arbitrary locally finite
family of pairwise disjoint closed embedding images, subordinate to prescribed open
neighbourhoods.  This is the form needed for closed proper rays: instantiate `N i` with
the ray and `f i` with its closed embedding into the ambient manifold.  It asserts only
the corridor conclusion, not embeddedness, flatness, or product tube charts. -/
theorem exists_disjoint_corridors_of_isClosedEmbedding
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)]
    (f : ∀ i, N i → M) (hf : ∀ i, Topology.IsClosedEmbedding (f i))
    (hLF : LocallyFinite (fun i => range (f i)))
    (hdisj : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (W : ι → Set M) (hW : ∀ i, IsOpen (W i)) (hSW : ∀ i, range (f i) ⊆ W i) :
    ∃ U : ι → Set M,
      (∀ i, IsOpen (U i)) ∧ (∀ i, range (f i) ⊆ U i) ∧
      (∀ i, closure (U i) ⊆ W i) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U :=
  exists_locallyFinite_disjoint_open_thickenings (fun i => range (f i)) W
    (fun i => (hf i).isClosed_range) hLF hdisj hW hSW

end DisjointCorridors

end
