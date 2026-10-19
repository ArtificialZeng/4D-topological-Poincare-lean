/-
Copyright (c) 2026 DeepSeek Lean proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.PartitionOfUnity

/-!
# Disjoint locally finite corridors around a locally finite closed family

Let `S : ι → Set M` be a locally finite family of pairwise disjoint closed sets in a
paracompact Hausdorff space, and let `W i` be open neighborhoods of `S i`.  We construct
locally finite open sets `U i` with `S i ⊆ U i`, `closure (U i) ⊆ W i`, and pairwise
disjoint closures.

The proof first uses paracompactness to expand `S` to a locally finite open family
`G i` with `S i ⊆ G i` and `closure (G i) ⊆ W i`, while `S i` misses `G j` for `j ≠ i`.
Then a partition of unity subordinate to the locally finite cover
`{G i} ∪ {M \ ⋃ i, S i}` supplies open sets `{x | 1/2 < φ i x}` which are pairwise
disjoint and contain `S i`.  A final normal shrinking puts the closures inside these
open sets.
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
  · haveI : Nonempty ι := hι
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
        · intro hx'; exact (hx hx').elim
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
      have hzi : pick z z.2 = i := (pick_eq z z.2 i z.2).symm
      exact Subset.trans (closure_mono (hYsub z)) (by rw [hzi]; exact (hNcl z z.2).1)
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
        exact mem_biUnion ⟨⟨y, hz, hyO⟩⟩ z.2
      exact (hOfin.biUnion fun z _ => hLF.point_finite z).subset hsub
    -- the cover used for the partition of unity
    let Uo : Option ι → Set M := Option.elim' (Kᶜ) G
    have hUo_open : ∀ j, IsOpen (Uo j) := by
      intro j
      cases j with
      | none => exact hKclosed.isOpen_compl
      | some i => exact hGo i
    have hUo_lf : LocallyFinite Uo := hGlf.option_elim' (Kᶜ)
    have hUo_cov : ⋃ j, Uo j = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ K
      · rcases mem_iUnion.mp hx with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨some i, hSsubG i hi⟩
      · exact mem_iUnion.mpr ⟨none, hx⟩
    obtain ⟨φ, hφsub⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite
      (s := univ) isClosed_univ Uo hUo_open hUo_lf (by rw [hUo_cov])
    have hφsupp : ∀ j, Function.support (fun x => φ j x) ⊆ Uo j :=
      fun j => (subset_tsupport (fun x => φ j x)).trans (hφsub j)
    -- `φ (some i)` equals one on `S i`, and all other functions vanish there
    have hφ_one : ∀ (i : ι) (x : M), x ∈ S i → φ (some i) x = 1 := by
      intro i x hx
      have hzero : ∀ j : Option ι, j ≠ some i → φ j x = 0 := by
        intro j hj
        by_cases hjn : j = none
        · subst hjn
          have hxK : x ∈ K := mem_iUnion.mpr ⟨i, hx⟩
          by_contra hne
          exact (hφsupp none (Function.mem_support.mpr hne)) hxK
        · cases j with
          | none => exact (hjn rfl).elim
          | some j' =>
              have hj' : j' ≠ i := by
                intro h; exact hj (by rw [h])
              have hxG : x ∈ G j' :=
                hφsupp (some j') (Function.mem_support.mpr (by simpa using hj))
              exact (Set.disjoint_left.mp (hSG i j' hj')) hx hxG
      have hsum := φ.sum_eq_one (mem_univ x)
      rw [finsum_eq_single (fun j : Option ι => φ j x) (some i)
        (fun j hj => hzero j hj)] at hsum
      exact hsum
    -- the pairwise disjoint open sets
    let U : ι → Set M := fun i => {x | (1 / 2 : ℝ) < φ (some i) x}
    have hUopen : ∀ i, IsOpen (U i) := fun i =>
      isOpen_Ioi.preimage (φ (some i)).continuous
    have hSU : ∀ i, S i ⊆ U i := fun i x hx => by
      change (1 / 2 : ℝ) < φ (some i) x
      rw [hφ_one i x hx]; norm_num
    have hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      change (1 / 2 : ℝ) < φ (some i) x at hxi
      change (1 / 2 : ℝ) < φ (some j) x at hxj
      have hfin : (Function.support fun k : Option ι => φ k x).Finite := by
        simpa [Function.support] using φ.locallyFinite.point_finite x
      let s : Finset (Option ι) := hfin.toFinset ∪ {some i, some j}
      have hsub : (Function.support fun k : Option ι => φ k x) ⊆ (s : Set (Option ι)) := by
        intro k hk
        simp only [s, Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inl (hfin.mem_toFinset.mpr hk)
      have hsum_eq : (∑ᶠ k, φ k x) = ∑ k ∈ s, φ k x :=
        finsum_eq_sum_of_support_subset _ hsub
      have hpair : ({some i, some j} : Finset (Option ι)) ⊆ s := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_right _ (by simp)
      have hle : φ (some i) x + φ (some j) x ≤ ∑ k ∈ s, φ k x := by
        calc φ (some i) x + φ (some j) x
            = ∑ k ∈ ({some i, some j} : Finset (Option ι)), φ k x := by
              rw [Finset.sum_insert]
              · simp [Finset.sum_singleton]
              · simp [Ne.symm hij]
          _ ≤ ∑ k ∈ s, φ k x :=
              Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => φ.nonneg k x)
      rw [← hsum_eq] at hle
      linarith [φ.sum_le_one x]
    have hUG : ∀ i, U i ⊆ G i := by
      intro i x hx
      exact hφsupp (some i) (Function.mem_support.mpr (by change (1 / 2 : ℝ) < φ (some i) x at hx; linarith))
    -- final shrinking of the pairwise disjoint open sets
    choose V hVo hSV hVU using fun i =>
      normal_exists_closure_subset (hS i) (hUopen i) (hSU i)
    refine ⟨V, hVo, hSV, ?_, ?_, ?_⟩
    · intro i
      exact Subset.trans (hVU i) (Subset.trans (hUG i) (subset_closure.trans (hGcl i)))
    · intro i j hij
      exact (hUdisj i j hij).mono (hVU i) (hVU j)
    · exact hGlf.subset fun i =>
        Subset.trans subset_closure (Subset.trans (hVU i) (hUG i))
  · rw [not_nonempty_iff] at hι
    haveI : IsEmpty ι := hι
    refine ⟨fun i => isEmptyElim i, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · intro x
      exact ⟨univ, univ_mem, by simpa using (Set.finite_empty : (∅ : Set ι).Finite)⟩

end DisjointCorridors

end
