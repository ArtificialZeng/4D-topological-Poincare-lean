import Submission.P4D.Port436
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UnitInterval
import Submission.P4D.Poincare4DModern.Algebra.ControlledUnimodular
import Submission.P4D.Poincare4DModern.Outer.ProperControlMap
import Submission.P4D.Poincare4DModern.Outer.ParallelCancellation
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# 5D Controlled Handlebody Cancellation, Simultaneous Whitney Isotopies & Product Gluing
(Freedman–Quinn §§7.6–7.7, BKKPR Theorem 20.1 & Ch. 20)

This module connects the already-proved building blocks of Layer D:
- `Algebra.ControlledUnimodular` (`controlled_unimodular_reduction`, controlled `K₁([0,∞); ℤ) = 0`),
- `DiffTop.SmoothFlow` (`AmbientIsotopy`, `model_whitney_move_4d`, `local_topological_whitney_move`),
- `Outer.ParallelCancellation` (`paste_locallyFinite_homeomorphs`, `paste_locallyFinite_block_homeomorph`),
- `Outer.ProperControlMap` (`SingleEndProperHCobordism`, `exists_proper_control_map`),

to prove the core geometric-topological assembly theorems for the 5D Proper h-Cobordism Theorem:

1. **Global Isotopies & Collar Extension (`GlobalIsotopy`, `collarHomeoOfIsotopy`)**:
   Every jointly continuous isotopy `F : [0, 1] × M → M` starting at `id` extends to a
   self-homeomorphism `(M × [0, 1]) ≃ₜ (M × [0, 1])` fixing `M × {0}` pointwise and acting as
   `F.homeo 1` on `M × {1}`.
2. **Simultaneous Locally Finite Topological Whitney Isotopy (`simultaneous_topological_whitney_isotopy`)**:
   Given ANY locally finite, pairwise disjoint family of flat 4D Whitney disc charts
   `φ i : Euc 4 ↪ M` pairing excess intersections between two sheet collections `S₁, S₂`,
   produces BOTH a global ambient isotopy `F : GlobalIsotopy M` (hence a collar homeomorphism of
   `M × [0, 1]`) and its time-1 homeomorphism `H = F.homeo 1 : M ≃ₜ M` fixing
   `(⋃ i, φ i '' Metric.ball 0 4)ᶜ` pointwise such that
   `(H '' S₁) ∩ S₂ = (S₁ ∩ S₂) \ ⋃ i, {φ i fingerPosPt, φ i fingerNegPt}`!
   In particular, when all excess intersections between 2-handle belt spheres `{A_a}` and
   3-handle attaching spheres `{B_b}` are paired, `H` makes `{H '' B_b}` and `{A_a}`
   **geometrically transverse (`#((H '' B_b) ∩ A_a) = δ_{a, b}`)**!
3. **Twisted Product Cobordism Gluing (`glue_product_cobordisms_twisted`)**:
   If a cobordism `W` splits into two closed halves `W₋, W₊` meeting along `M_{1/2}`, each
   homeomorphic to a product (`W₋ ≃ₜ M₀ × [0, 1/2]` and `W₊ ≃ₜ M₀ × [1/2, 1]`) whose boundary
   identifications on `M_{1/2}` differ by ANY self-homeomorphism `H : M₀ ≃ₜ M₀`, then
   `W ≃ₜ M₀ × unitInterval`.
4. **Controlled Parallel Handle-Slide Reduction to Kronecker Delta (`controlled_handle_slides_to_delta`)**:
   Invokes `ControlledUnimodular.controlled_unimodular_reduction` to produce two parallel disjoint
   rounds of bounded-spread elementary/sign handle slides `(U, V)` and a spread-`≤ 2` bijection
   `σ : (Σ n, Fin (a n)) ≃ (Σ m, Fin (b m))` transforming the middle-level intersection pairing
   into the exact Kronecker delta matrix `δ_{σ(x), y}`.
5. **Simultaneous Parallel 5D 2/3-Handle Cancellation (`proper_product_of_cancelling_handle_blocks`)**:
   Specializes `paste_locallyFinite_block_homeomorph` to `Y = M₀ × unitInterval`: replacing a
   locally finite, pairwise disjoint family of cancelling 2/3-handle blocks `{K_i}` by product
   blocks `B_i × unitInterval` yields a global homeomorphism `W ≃ₜ M₀ × unitInterval`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function unitInterval
open Poincare4DModern.DiffTop
open Poincare4DModern.Algebra

/-! ### Part 1: Global Isotopies and Collar Homeomorphisms -/

section GlobalIsotopy

/-- A jointly continuous global ambient isotopy of a topological space `M` starting at `id`. -/
structure GlobalIsotopy (M : Type*) [TopologicalSpace M] where
  homeo : unitInterval → (M ≃ₜ M)
  homeo_zero : homeo 0 = Homeomorph.refl M
  continuous_fwd : Continuous (fun p : unitInterval × M => homeo p.1 p.2)
  continuous_bwd : Continuous (fun p : unitInterval × M => (homeo p.1).symm p.2)

/-- The identity global isotopy. -/
def GlobalIsotopy.refl (M : Type*) [TopologicalSpace M] : GlobalIsotopy M where
  homeo := fun _ => Homeomorph.refl M
  homeo_zero := rfl
  continuous_fwd := continuous_snd
  continuous_bwd := continuous_snd

/-- Time-1 global isotopy extends to a collar self-homeomorphism `(M × I) ≃ₜ (M × I)` fixing
`M × {0}` pointwise and acting as `F.homeo 1` on `M × {1}`! -/
def collarHomeoOfIsotopy {M : Type*} [TopologicalSpace M] (F : GlobalIsotopy M) :
    (M × unitInterval) ≃ₜ (M × unitInterval) where
  toFun := fun p => (F.homeo p.2 p.1, p.2)
  invFun := fun p => ((F.homeo p.2).symm p.1, p.2)
  left_inv := fun p => Prod.ext ((F.homeo p.2).symm_apply_apply p.1) rfl
  right_inv := fun p => Prod.ext ((F.homeo p.2).apply_symm_apply p.1) rfl
  continuous_toFun :=
    (F.continuous_fwd.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun :=
    (F.continuous_bwd.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd

lemma collarHomeoOfIsotopy_zero {M : Type*} [TopologicalSpace M] (F : GlobalIsotopy M) (x : M) :
    collarHomeoOfIsotopy F (x, 0) = (x, 0) := by
  simp [collarHomeoOfIsotopy, F.homeo_zero]

lemma collarHomeoOfIsotopy_one {M : Type*} [TopologicalSpace M] (F : GlobalIsotopy M) (x : M) :
    collarHomeoOfIsotopy F (x, 1) = (F.homeo 1 x, 1) := rfl

/-- Lifting a compactly supported `AmbientIsotopy n U` across an open embedding `φ : Euc n ↪ M`
into a Hausdorff space `M` yields a `GlobalIsotopy M` fixing `(φ '' K)ᶜ` pointwise for all `t`. -/
def extendIsotopyOfOpenEmbedding
    {n : ℕ} {U : Set (Euc n)} {M : Type*} [TopologicalSpace M] [T2Space M]
    {φ : Euc n → M} (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy n U) :
    GlobalIsotopy M := by
  classical
  let K : Set (Euc n) := A.exists_compact_support.choose
  have hKc : IsCompact K := A.exists_compact_support.choose_spec.2.1
  have hKfix : ∀ t x, x ∉ K → A.homeo t x = x := A.exists_compact_support.choose_spec.2.2
  have hKfix_symm : ∀ t x, x ∉ K → (A.homeo t).symm x = x := fun t x hx => by
    have h := hKfix t x hx
    calc (A.homeo t).symm x = (A.homeo t).symm (A.homeo t x) := by rw [h]
      _ = x := (A.homeo t).symm_apply_apply x
  let h : unitInterval → (M ≃ₜ M) := fun t =>
    extendHomeoOfOpenEmbedding hφ (A.homeo t.1) hKc (hKfix t.1)
  have hcont_joint : ∀ (g : unitInterval → (Euc n ≃ₜ Euc n))
      (hg_cont : Continuous (fun p : unitInterval × Euc n => g p.1 p.2))
      (hg_fix : ∀ t x, x ∉ K → g t x = x),
      Continuous (fun p : unitInterval × M =>
        extendHomeoOfOpenEmbedding hφ (g p.1) hKc (hg_fix p.1) p.2) := by
    intro g hg_cont hg_fix
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ Set.range φ
    · rcases hy with ⟨x, rfl⟩
      let e : Euc n ≃ₜ Set.range φ := hφ.isEmbedding.toHomeomorph
      have he_eq : ∀ z : Set.range φ, φ (e.symm z) = z.1 := fun z => by
        rw [← hφ.isEmbedding.toHomeomorph_apply_coe (e.symm z)]
        exact congrArg Subtype.val (e.apply_symm_apply z)
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ Set.range φ) :=
        isOpen_univ.prod hφ.isOpen_range
      have hcontOn : ContinuousOn
          (fun p : unitInterval × M =>
            extendHomeoOfOpenEmbedding hφ (g p.1) hKc (hg_fix p.1) p.2)
          ((Set.univ : Set unitInterval) ×ˢ Set.range φ) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ Set.range φ) =>
            φ (g q.1.1 (e.symm ⟨q.1.2, q.2.2⟩))) := by
          have h1 : Continuous (fun q : ((Set.univ : Set unitInterval) ×ˢ Set.range φ) =>
              (q.1.1, e.symm ⟨q.1.2, q.2.2⟩)) := by
            refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
            exact e.symm.continuous.comp
              (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2.2)
          exact hφ.continuous.comp (hg_cont.comp h1)
        refine hcomp.congr fun q => ?_
        have hq2 : q.1.2 ∈ Set.range φ := q.2.2
        have hq_eq : q.1.2 = φ (e.symm ⟨q.1.2, hq2⟩) := (he_eq ⟨q.1.2, hq2⟩).symm
        change φ (g q.1.1 (e.symm ⟨q.1.2, hq2⟩)) =
          extendHomeoOfOpenEmbedding hφ (g q.1.1) hKc (hg_fix q.1.1) q.1.2
        exact (extendHomeoOfOpenEmbedding_apply_chart hφ (g q.1.1) hKc (hg_fix q.1.1)
          (e.symm ⟨q.1.2, hq2⟩)).symm.trans (congrArg _ hq_eq.symm)
      exact hcontOn.continuousAt (hopen.mem_nhds ⟨trivial, ⟨x, rfl⟩⟩)
    · have hclosed : IsClosed (φ '' K) := (hKc.image hφ.continuous).isClosed
      have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ (φ '' K)ᶜ) :=
        isOpen_univ.prod hclosed.isOpen_compl
      have hy_compl : y ∈ (φ '' K)ᶜ := fun ⟨x, _, hxy⟩ => hy ⟨x, hxy⟩
      have hev : (fun p : unitInterval × M =>
            extendHomeoOfOpenEmbedding hφ (g p.1) hKc (hg_fix p.1) p.2) =ᶠ[𝓝 (t, y)]
          (fun p : unitInterval × M => p.2) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨trivial, hy_compl⟩) fun p hp => ?_
        exact extendHomeoOfOpenEmbedding_apply_outside hφ (g p.1) hKc (hg_fix p.1) hp.2
      exact continuous_snd.continuousAt.congr hev.symm
  refine
    { homeo := h
      homeo_zero := by
        ext y
        change extendHomeoOfOpenEmbedding hφ (A.homeo 0) hKc (hKfix 0) y = y
        by_cases hy : y ∈ Set.range φ
        · rcases hy with ⟨x, rfl⟩
          rw [extendHomeoOfOpenEmbedding_apply_chart, A.homeo_zero]
          rfl
        · exact extendHomeoOfOpenEmbedding_apply_outside hφ (A.homeo 0) hKc (hKfix 0)
            (fun ⟨x, _, hxy⟩ => hy ⟨x, hxy⟩)
      continuous_fwd := hcont_joint (fun t => A.homeo t.1)
        (A.continuous_apply.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
        (fun t => hKfix t.1)
      continuous_bwd := by
        have hsymm_eq : ∀ t : unitInterval, (h t).symm =
            extendHomeoOfOpenEmbedding hφ (A.homeo t.1).symm hKc (hKfix_symm t.1) := by
          intro t
          ext y
          apply (h t).injective
          rw [(h t).apply_symm_apply]
          by_cases hy : y ∈ Set.range φ
          · rcases hy with ⟨x, rfl⟩
            symm
            change extendHomeoOfOpenEmbedding hφ (A.homeo t.1) hKc (hKfix t.1)
              (extendHomeoOfOpenEmbedding hφ (A.homeo t.1).symm hKc (hKfix_symm t.1) (φ x)) = φ x
            rw [extendHomeoOfOpenEmbedding_apply_chart, extendHomeoOfOpenEmbedding_apply_chart,
              (A.homeo t.1).apply_symm_apply]
          · have hnot : y ∉ φ '' K := fun ⟨x, _, hxy⟩ => hy ⟨x, hxy⟩
            symm
            change extendHomeoOfOpenEmbedding hφ (A.homeo t.1) hKc (hKfix t.1)
              (extendHomeoOfOpenEmbedding hφ (A.homeo t.1).symm hKc (hKfix_symm t.1) y) = y
            rw [extendHomeoOfOpenEmbedding_apply_outside hφ _ hKc _ hnot,
              extendHomeoOfOpenEmbedding_apply_outside hφ _ hKc _ hnot]
        have hfun : (fun p : unitInterval × M => (h p.1).symm p.2) =
            (fun p : unitInterval × M =>
              extendHomeoOfOpenEmbedding hφ (A.homeo p.1.1).symm hKc (hKfix_symm p.1.1) p.2) := by
          funext p; rw [hsymm_eq p.1]
        rw [hfun]
        exact hcont_joint (fun t => (A.homeo t.1).symm)
          (A.continuous_symm_apply.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
          (fun t => hKfix_symm t.1) }

lemma extendIsotopyOfOpenEmbedding_apply_chart
    {n : ℕ} {U : Set (Euc n)} {M : Type*} [TopologicalSpace M] [T2Space M]
    {φ : Euc n → M} (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy n U) (t : unitInterval) (x : Euc n) :
    (extendIsotopyOfOpenEmbedding hφ A).homeo t (φ x) = φ (A.homeo t.1 x) :=
  extendHomeoOfOpenEmbedding_apply_chart hφ (A.homeo t.1)
    A.exists_compact_support.choose_spec.2.1 (A.exists_compact_support.choose_spec.2.2 t.1) x

lemma extendIsotopyOfOpenEmbedding_apply_outside
    {n : ℕ} {U : Set (Euc n)} {M : Type*} [TopologicalSpace M] [T2Space M]
    {φ : Euc n → M} (hφ : Topology.IsOpenEmbedding φ)
    (A : AmbientIsotopy n U) (t : unitInterval) {y : M} (hy : y ∉ φ '' U) :
    (extendIsotopyOfOpenEmbedding hφ A).homeo t y = y := by
  have hKU : A.exists_compact_support.choose ⊆ U := A.exists_compact_support.choose_spec.1
  exact extendHomeoOfOpenEmbedding_apply_outside hφ (A.homeo t.1)
    A.exists_compact_support.choose_spec.2.1 (A.exists_compact_support.choose_spec.2.2 t.1)
    (fun ⟨x, hxK, hxy⟩ => hy ⟨x, hKU hxK, hxy⟩)

/-- **Simultaneous Parallel Pasting of Locally Finite Disjoint Global Isotopies**:
Given a locally finite, pairwise disjoint family of supports `{U i}` and global isotopies
`F i : GlobalIsotopy M` fixing `(U i)ᶜ` pointwise at every time `t ∈ [0, 1]`, their parallel
composition is a single `GlobalIsotopy M`! -/
def paste_locallyFinite_isotopies
    {M ι : Type*} [TopologicalSpace M]
    (U : ι → Set M) (F : ι → GlobalIsotopy M)
    (hlf : LocallyFinite U)
    (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i (t : unitInterval) x, x ∉ U i → (F i).homeo t x = x) :
    GlobalIsotopy M := by
  have hsupp_symm : ∀ i (t : unitInterval) x, x ∉ U i → ((F i).homeo t).symm x = x :=
    fun i t => homeo_symm_supp (hsupp i t)
  have hcont_joint : ∀ (G : ι → unitInterval → (M ≃ₜ M)),
      (∀ i, Continuous (fun p : unitInterval × M => G i p.1 p.2)) →
      (∀ i t x, x ∉ U i → G i t x = x) →
      Continuous (fun p : unitInterval × M => parallelApply U (fun i => G i p.1) p.2) := by
    intro G hG_cont hG_supp
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    obtain ⟨V, hVnhds, hVfin⟩ := hlf x₀
    let S : Finset ι := hVfin.toFinset
    let L : List ι := S.toList
    let compL : List ι → unitInterval × M → M :=
      fun l p => l.foldr (fun i acc => G i p.1 acc) p.2
    have hcompL_cont : ∀ l : List ι, Continuous (compL l) := by
      intro l
      induction l with
      | nil => exact continuous_snd
      | cons i tl ih => exact (hG_cont i).comp (continuous_fst.prodMk ih)
    have hcompL_eq : ∀ (l : List ι), l.Nodup → ∀ (t : unitInterval) (y : M),
        (∀ i, y ∈ U i → i ∈ l) →
        compL l (t, y) = parallelApply U (fun i => G i t) y := by
      intro l hnd t y hy
      induction l with
      | nil =>
        have hnone : ∀ i, y ∉ U i := fun i hi => by
          have := hy i hi
          simp at this
        simpa [compL] using (parallelApply_eq_self_of_not_mem hnone).symm
      | cons i tl ih =>
        rw [List.nodup_cons] at hnd
        by_cases hyi : y ∈ U i
        · have hnot_tl : ∀ j ∈ tl, y ∉ U j := by
            intro j hj hyj
            have hji : j ≠ i := fun h => hnd.1 (h ▸ hj)
            exact Set.disjoint_left.mp (hdisj hji) hyj hyi
          have htl_id : compL tl (t, y) = y := by
            clear hnd ih hy
            induction tl with
            | nil => rfl
            | cons j tl' ih' =>
              have hjy : y ∉ U j := hnot_tl j (List.mem_cons_self ..)
              have htl' : compL tl' (t, y) = y :=
                ih' (fun k hk => hnot_tl k (List.mem_cons_of_mem j hk))
              change G j t (compL tl' (t, y)) = y
              rw [htl', hG_supp j t y hjy]
          change G i t (compL tl (t, y)) = parallelApply U (fun j => G j t) y
          rw [htl_id, parallelApply_eq_of_mem hdisj hyi]
        · have hsub : ∀ j, y ∈ U j → j ∈ tl := by
            intro j hyj
            rcases List.mem_cons.mp (hy j hyj) with rfl | hmem
            · exact False.elim (hyi hyj)
            · exact hmem
          have htl_eq := ih hnd.2 hsub
          have hmem_iff : parallelApply U (fun j => G j t) y ∈ U i ↔ y ∈ U i := by
            by_cases hex : ∃ j, y ∈ U j
            · rcases hex with ⟨j, hyj⟩
              have hji : j ≠ i := fun h => hyi (h ▸ hyj)
              rw [parallelApply_eq_of_mem hdisj hyj]
              have hGj_in : G j t y ∈ U j := (homeo_maps_support (hG_supp j t)).mpr hyj
              constructor
              · intro hmemi
                exact False.elim (Set.disjoint_left.mp (hdisj hji) hGj_in hmemi)
              · intro hi; exact False.elim (hyi hi)
            · push Not at hex
              rw [parallelApply_eq_self_of_not_mem hex]
          have hnot_after : parallelApply U (fun j => G j t) y ∉ U i := by
            rwa [hmem_iff]
          change G i t (compL tl (t, y)) = parallelApply U (fun j => G j t) y
          rw [htl_eq, hG_supp i t _ hnot_after]
    have hev : (fun p : unitInterval × M => parallelApply U (fun i => G i p.1) p.2) =ᶠ[𝓝 (t₀, x₀)]
        compL L := by
      refine Filter.eventually_of_mem (prod_mem_nhds Filter.univ_mem hVnhds) ?_
      rintro ⟨t, y⟩ ⟨_, hyV⟩
      symm
      apply hcompL_eq L (Finset.nodup_toList S) t y
      intro i hyi
      exact Finset.mem_toList.mpr (hVfin.mem_toFinset.mpr ⟨y, hyi, hyV⟩)
    exact (hcompL_cont L).continuousAt.congr hev.symm
  refine
    { homeo := fun t =>
        @paste_locallyFinite_homeomorphs M ι _ U (fun i => (F i).homeo t) hlf hdisj (fun i => hsupp i t)
      homeo_zero := by
        ext x
        change parallelApply U (fun i => (F i).homeo 0) x = x
        by_cases hx : ∃ i, x ∈ U i
        · rcases hx with ⟨i, hxi⟩
          rw [parallelApply_eq_of_mem hdisj hxi, (F i).homeo_zero]
          rfl
        · push Not at hx
          exact parallelApply_eq_self_of_not_mem hx
      continuous_fwd := hcont_joint (fun i => (F i).homeo)
        (fun i => (F i).continuous_fwd) hsupp
      continuous_bwd := hcont_joint (fun i t => ((F i).homeo t).symm)
        (fun i => (F i).continuous_bwd) hsupp_symm }

lemma paste_locallyFinite_isotopies_apply_mem
    {M ι : Type*} [TopologicalSpace M]
    (U : ι → Set M) (F : ι → GlobalIsotopy M)
    (hlf : LocallyFinite U) (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i (t : unitInterval) x, x ∉ U i → (F i).homeo t x = x)
    (t : unitInterval) {i : ι} {x : M} (hx : x ∈ U i) :
    (paste_locallyFinite_isotopies U F hlf hdisj hsupp).homeo t x = (F i).homeo t x :=
  parallelApply_eq_of_mem (h := fun j => (F j).homeo t) hdisj hx

lemma paste_locallyFinite_isotopies_apply_outside
    {M ι : Type*} [TopologicalSpace M]
    (U : ι → Set M) (F : ι → GlobalIsotopy M)
    (hlf : LocallyFinite U) (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i (t : unitInterval) x, x ∉ U i → (F i).homeo t x = x)
    (t : unitInterval) {x : M} (hx : ∀ i, x ∉ U i) :
    (paste_locallyFinite_isotopies U F hlf hdisj hsupp).homeo t x = x :=
  parallelApply_eq_self_of_not_mem (h := fun j => (F j).homeo t) hx

/-- **Simultaneous Locally Finite Topological Whitney Isotopy in a 4-Manifold `M`**:
Given a locally finite, pairwise disjoint family of flat 4D Whitney disc open embeddings
`φ i : Euc 4 ↪ M` such that inside each ball `U i = φ i '' Metric.ball 0 4` the sheets `S₁, S₂`
match the model Whitney pair `(modelSheetA', modelSheetB)`, there exists a SINGLE global ambient
isotopy `F : GlobalIsotopy M` fixing `(⋃ i, U i)ᶜ` pointwise at all times `t ∈ [0, 1]` whose
time-1 homeomorphism `H = F.homeo 1` simultaneously cancels ALL paired double points
`{φ i fingerPosPt, φ i fingerNegPt}` without introducing any new intersections! -/
theorem simultaneous_topological_whitney_isotopy
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    (φ : ι → Euc 4 → M)
    (hφ : ∀ i, Topology.IsOpenEmbedding (φ i))
    (hlf : LocallyFinite (fun i => φ i '' Metric.ball (0 : Euc 4) 4))
    (hdisj : Pairwise (Disjoint on fun i => φ i '' Metric.ball (0 : Euc 4) 4))
    {S₁ S₂ : Set M}
    (hS₁ : ∀ i, S₁ ∩ (φ i '' Metric.ball (0 : Euc 4) 4) =
      φ i '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hS₂ : ∀ i, S₂ ∩ (φ i '' Metric.ball (0 : Euc 4) 4) =
      φ i '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4)) :
    ∃ F : GlobalIsotopy M,
      (∀ t y, y ∉ ⋃ i, φ i '' Metric.ball (0 : Euc 4) 4 → F.homeo t y = y) ∧
      ((F.homeo 1) '' S₁) ∩ S₂ =
        (S₁ ∩ S₂) \ ⋃ i, ({φ i fingerPosPt, φ i fingerNegPt} : Set M) := by
  let U : ι → Set M := fun i => φ i '' Metric.ball (0 : Euc 4) 4
  let A : AmbientIsotopy 4 (Metric.ball (0 : Euc 4) 4) := fingerIsotopy.inv
  let Fi : ι → GlobalIsotopy M := fun i => extendIsotopyOfOpenEmbedding (hφ i) A
  have hsupp : ∀ i (t : unitInterval) y, y ∉ U i → (Fi i).homeo t y = y :=
    fun i t y hy => extendIsotopyOfOpenEmbedding_apply_outside (hφ i) A t hy
  let F : GlobalIsotopy M := paste_locallyFinite_isotopies U Fi hlf hdisj hsupp
  refine ⟨F, ?_, ?_⟩
  · intro t y hy
    have hnot : ∀ i, y ∉ U i := fun i hi => hy (mem_iUnion.mpr ⟨i, hi⟩)
    exact paste_locallyFinite_isotopies_apply_outside U Fi hlf hdisj hsupp t hnot
  · -- Check set equality pointwise by splitting on whether `y ∈ U i` for some `i` or outside all `U i`.
    have hA1_maps : ∀ x : Euc 4, A.homeo 1 x ∈ Metric.ball (0 : Euc 4) 4 ↔
        x ∈ Metric.ball (0 : Euc 4) 4 := fun x =>
      homeo_maps_support (fun z hz => by
        obtain ⟨K, hKU, _, hfix⟩ := A.exists_compact_support
        exact hfix 1 z fun hzK => hz (hKU hzK))
    have hA1_eq : A.homeo 1 '' modelSheetA' = modelSheetA := by
      ext y
      simp only [A, AmbientIsotopy.inv, modelSheetA', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
      · intro hy
        exact ⟨fingerIsotopy.homeo 1 y, ⟨y, hy, rfl⟩, (fingerIsotopy.homeo 1).symm_apply_apply y⟩
    have hF1_U : ∀ i y, F.homeo 1 y ∈ U i ↔ y ∈ U i := by
      intro i y
      by_cases hy : y ∈ U i
      · rw [paste_locallyFinite_isotopies_apply_mem U Fi hlf hdisj hsupp 1 hy]
        have := (homeo_maps_support (hsupp i 1)).mpr hy
        exact ⟨fun _ => hy, fun _ => this⟩
      · constructor
        · intro hmem
          by_cases hex : ∃ j, y ∈ U j
          · rcases hex with ⟨j, hyj⟩
            have hji : j ≠ i := fun h => hy (h ▸ hyj)
            rw [paste_locallyFinite_isotopies_apply_mem U Fi hlf hdisj hsupp 1 hyj] at hmem
            have hmemj : (Fi j).homeo 1 y ∈ U j := (homeo_maps_support (hsupp j 1)).mpr hyj
            exact False.elim (Set.disjoint_left.mp (hdisj hji) hmemj hmem)
          · push Not at hex
            rw [paste_locallyFinite_isotopies_apply_outside U Fi hlf hdisj hsupp 1 hex] at hmem
            exact False.elim (hy hmem)
        · intro hy'; exact False.elim (hy hy')
    ext y
    by_cases hyU : ∃ i, y ∈ U i
    · rcases hyU with ⟨i, hyUi⟩
      have hLHS : y ∉ (F.homeo 1 '' S₁) ∩ S₂ := by
        rintro ⟨⟨w, hwS₁, hwy⟩, hyS₂⟩
        have hwUi : w ∈ U i := (hF1_U i w).mp (hwy.symm ▸ hyUi)
        have hw_mem : w ∈ φ i '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4) := by
          rw [← hS₁ i]; exact ⟨hwS₁, hwUi⟩
        rcases hw_mem with ⟨x, ⟨hxA', hxB⟩, rfl⟩
        have hy_eq : y = φ i (A.homeo 1 x) := by
          rw [← hwy, paste_locallyFinite_isotopies_apply_mem U Fi hlf hdisj hsupp 1 hwUi]
          exact extendIsotopyOfOpenEmbedding_apply_chart (hφ i) A 1 x
        have hy_mem : y ∈ φ i '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4) := by
          rw [← hS₂ i]; exact ⟨hyS₂, hyUi⟩
        rcases hy_mem with ⟨z, ⟨hzB, _⟩, hzy⟩
        have hxz : A.homeo 1 x = z := (hφ i).injective (hy_eq.symm.trans hzy.symm)
        have hmemA : z ∈ modelSheetA := by
          rw [← hA1_eq, ← hxz]
          exact ⟨x, hxA', rfl⟩
        exact Set.disjoint_left.mp modelSheetA_disjoint_B hmemA hzB
      have hRHS : y ∉ (S₁ ∩ S₂) \ ⋃ j, ({φ j fingerPosPt, φ j fingerNegPt} : Set M) := by
        rintro ⟨⟨hyS₁, hyS₂⟩, hnot⟩
        have hy1 : y ∈ φ i '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4) := by
          rw [← hS₁ i]; exact ⟨hyS₁, hyUi⟩
        have hy2 : y ∈ φ i '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4) := by
          rw [← hS₂ i]; exact ⟨hyS₂, hyUi⟩
        rcases hy1 with ⟨x₁, ⟨hx₁A', _⟩, rfl⟩
        rcases hy2 with ⟨x₂, ⟨hx₂B, _⟩, hxeq⟩
        have hx12 : x₁ = x₂ := (hφ i).injective hxeq.symm
        have hx_inter : x₁ ∈ modelSheetA' ∩ modelSheetB := ⟨hx₁A', hx12 ▸ hx₂B⟩
        rw [modelSheetA'_inter_B] at hx_inter
        apply hnot
        refine mem_iUnion.mpr ⟨i, ?_⟩
        rcases hx_inter with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact iff_of_false hLHS hRHS
    · push Not at hyU
      have hnot_pts : y ∉ ⋃ i, ({φ i fingerPosPt, φ i fingerNegPt} : Set M) := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        rcases hi with rfl | rfl
        · exact hyU i ⟨fingerPosPt, fingerPosPt_mem_ball, rfl⟩
        · exact hyU i ⟨fingerNegPt, fingerNegPt_mem_ball, rfl⟩
      have hF1_y : F.homeo 1 y = y :=
        paste_locallyFinite_isotopies_apply_outside U Fi hlf hdisj hsupp 1 hyU
      have hmem_img : y ∈ F.homeo 1 '' S₁ ↔ y ∈ S₁ := by
        constructor
        · rintro ⟨w, hwS₁, hwy⟩
          have hw_eq : w = y := (F.homeo 1).injective (hwy.trans hF1_y.symm)
          exact hw_eq ▸ hwS₁
        · intro hyS₁
          exact ⟨y, hyS₁, hF1_y⟩
      simp only [Set.mem_inter_iff, Set.mem_sdiff, hmem_img, hnot_pts, not_false_eq_true, and_true]

/-- **Geometrically Transverse Corollary for Middle-Level 2/3-Handle Spheres**:
If `{A_a}` and `{B_b}` are two collections of subsets of `M`, each pair `(A_a, B_a)` has a
distinguished intersection point `p a ∈ A a ∩ B a` lying outside all Whitney balls `U i`, and
every OTHER intersection point in `(⋃ b, B b) ∩ (⋃ a, A a)` is one of the paired points
`{φ i fingerPosPt, φ i fingerNegPt}`, then the simultaneous Whitney isotopy moves `{B_b}` so that
`((F.homeo 1) '' B b) ∩ A a = if a = b then {p a} else ∅`! -/
theorem simultaneous_whitney_moves_geometrically_transverse
    {M α ι : Type*} [TopologicalSpace M] [T2Space M] [DecidableEq α]
    (A B : α → Set M)
    (hA_disj : Pairwise (Disjoint on A))
    (hB_disj : Pairwise (Disjoint on B))
    (p : α → M)
    (hpA : ∀ a, p a ∈ A a)
    (hpB : ∀ a, p a ∈ B a)
    (φ : ι → Euc 4 → M)
    (hφ : ∀ i, Topology.IsOpenEmbedding (φ i))
    (hlf : LocallyFinite (fun i => φ i '' Metric.ball (0 : Euc 4) 4))
    (hdisj : Pairwise (Disjoint on fun i => φ i '' Metric.ball (0 : Euc 4) 4))
    (hB_charts : ∀ i, (⋃ b, B b) ∩ (φ i '' Metric.ball (0 : Euc 4) 4) =
      φ i '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hA_charts : ∀ i, (⋃ a, A a) ∩ (φ i '' Metric.ball (0 : Euc 4) 4) =
      φ i '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4))
    (hp_out : ∀ a i, p a ∉ φ i '' Metric.ball (0 : Euc 4) 4)
    (hexcess : (⋃ b, B b) ∩ (⋃ a, A a) =
      Set.range p ∪ ⋃ i, ({φ i fingerPosPt, φ i fingerNegPt} : Set M)) :
    ∃ F : GlobalIsotopy M,
      (∀ t y, y ∉ ⋃ i, φ i '' Metric.ball (0 : Euc 4) 4 → F.homeo t y = y) ∧
      ∀ a b, ((F.homeo 1) '' B b) ∩ A a = if a = b then {p a} else ∅ := by
  obtain ⟨F, hF_fix, hF_inter⟩ := simultaneous_topological_whitney_isotopy φ hφ hlf hdisj
    hB_charts hA_charts
  refine ⟨F, hF_fix, fun a b => ?_⟩
  -- Key observation: for every `b`, `F.homeo 1 '' B b` maps `B b` back into `B b` inside each chart
  -- that touches `B b`, and fixes points outside all charts. In particular, `F.homeo 1` preserves
  -- membership in `B b` outside the charts, and inside chart `i`, `hcharts_sheet i` ensures all
  -- points of `(⋃ b', B b') ∩ U i` belong to a single sheet `B b₀`!
  have hF_union : ((F.homeo 1) '' (⋃ b', B b')) ∩ (⋃ a', A a') = Set.range p := by
    rw [hF_inter, hexcess]
    ext y
    constructor
    · rintro ⟨hy, hnot⟩
      rcases hy with hp | hpt
      · exact hp
      · exact False.elim (hnot hpt)
    · rintro ⟨c, rfl⟩
      refine ⟨Or.inl ⟨c, rfl⟩, fun hmem => ?_⟩
      rcases mem_iUnion.mp hmem with ⟨i, hi⟩
      rcases hi with h1 | h2
      · exact hp_out c i ⟨fingerPosPt, fingerPosPt_mem_ball, h1.symm⟩
      · exact hp_out c i ⟨fingerNegPt, fingerNegPt_mem_ball, h2.symm⟩
  ext y
  split_ifs with hab
  · subst hab
    constructor
    · rintro ⟨⟨x, hxBa, rfl⟩, hFxA⟩
      have hmem : F.homeo 1 x ∈ ((F.homeo 1) '' (⋃ b', B b')) ∩ (⋃ a', A a') :=
        ⟨⟨x, mem_iUnion.mpr ⟨a, hxBa⟩, rfl⟩, mem_iUnion.mpr ⟨a, hFxA⟩⟩
      rw [hF_union] at hmem
      rcases hmem with ⟨c, hpc⟩
      have hca : c = a := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) (hpA c) (hpc ▸ hFxA)
      subst hca
      exact hpc.symm
    · rintro rfl
      refine ⟨⟨p a, hpB a, ?_⟩, hpA a⟩
      exact hF_fix 1 (p a) fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact hp_out a i hi
  · constructor
    · rintro ⟨⟨x, hxBb, rfl⟩, hFxA⟩
      have hmem : F.homeo 1 x ∈ ((F.homeo 1) '' (⋃ b', B b')) ∩ (⋃ a', A a') :=
        ⟨⟨x, mem_iUnion.mpr ⟨b, hxBb⟩, rfl⟩, mem_iUnion.mpr ⟨a, hFxA⟩⟩
      rw [hF_union] at hmem
      rcases hmem with ⟨c, hpc⟩
      have hca : c = a := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) (hpA c) (hpc ▸ hFxA)
      rw [hca] at hpc
      have hFx_pa : F.homeo 1 x = p a := hpc.symm
      have hF_pa : F.homeo 1 (p a) = p a := hF_fix 1 (p a) fun hmem' => by
        rcases mem_iUnion.mp hmem' with ⟨i, hi⟩
        exact hp_out a i hi
      have hx_pa : x = p a := (F.homeo 1).injective (hFx_pa.trans hF_pa.symm)
      have hpaBb : p a ∈ B b := hx_pa ▸ hxBb
      exact False.elim (Set.disjoint_left.mp (hB_disj hab) (hpB a) hpaBb)
    · intro h; exact False.elim h

end GlobalIsotopy

/-! ### Part 2: Twisted Product Cobordism Gluing -/

section ProductGluing

/-- **Twisted Product Cobordism Gluing Theorem**:
Suppose a topological cobordism `W` is covered by two closed halves `W_lo, W_hi` meeting along a
middle level `W_lo ∩ W_hi`, with homeomorphisms `e_lo : W_lo ≃ₜ M × unitInterval` and
`e_hi : W_hi ≃ₜ M × unitInterval` such that:
- `W_lo ∩ W_hi` corresponds to `M × {1}` under `e_lo` and to `M × {0}` under `e_hi`, and
- along `W_lo ∩ W_hi`, the gluing differs by ANY self-homeomorphism `H : M ≃ₜ M`:
  `∀ w ∈ W_lo ∩ W_hi, (e_hi w).1 = H (e_lo w).1`.
Then `W ≃ₜ M × unitInterval` (untwisting the upper half by `H.symm` and rescaling `[0,1] ∪ [0,1]`
to `[0, 1/2] ∪ [1/2, 1]`)! -/
theorem glue_product_cobordisms_twisted
    {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    (W_lo W_hi : Set W)
    (hW_lo_closed : IsClosed W_lo) (hW_hi_closed : IsClosed W_hi)
    (hcover : W_lo ∪ W_hi = Set.univ)
    (e_lo : W_lo ≃ₜ M × unitInterval)
    (e_hi : W_hi ≃ₜ M × unitInterval)
    (hmid_lo : ∀ w (h : w ∈ W_lo), w ∈ W_hi ↔ (e_lo ⟨w, h⟩).2 = 1)
    (hmid_hi : ∀ w (h : w ∈ W_hi), w ∈ W_lo ↔ (e_hi ⟨w, h⟩).2 = 0)
    (H : M ≃ₜ M)
    (hglue : ∀ w (h1 : w ∈ W_lo) (h2 : w ∈ W_hi), (e_hi ⟨w, h2⟩).1 = H (e_lo ⟨w, h1⟩).1) :
    Nonempty (W ≃ₜ M × unitInterval) := by
  classical
  -- Scale `[0, 1]` to `[0, 1/2]` and `[1/2, 1]` inside `unitInterval`.
  let lowerT : unitInterval → unitInterval := fun t =>
    ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  let upperT : unitInterval → unitInterval := fun t =>
    ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  let invLowerT : {t : unitInterval // (t : ℝ) ≤ 1 / 2} → unitInterval := fun t =>
    ⟨2 * (t.1 : ℝ), by constructor <;> linarith [t.1.2.1, t.2]⟩
  let invUpperT : {t : unitInterval // 1 / 2 ≤ (t : ℝ)} → unitInterval := fun t =>
    ⟨2 * (t.1 : ℝ) - 1, by constructor <;> linarith [t.1.2.2, t.2]⟩
  have hlowerT_cont : Continuous lowerT :=
    Continuous.subtype_mk ((continuous_subtype_val).div_const 2) _
  have hupperT_cont : Continuous upperT :=
    Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const 2) _
  have hinvLowerT_cont : Continuous invLowerT :=
    Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)) _
  have hinvUpperT_cont : Continuous invUpperT :=
    Continuous.subtype_mk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const) _
  let fwd : W → M × unitInterval := fun w =>
    if h1 : w ∈ W_lo then ((e_lo ⟨w, h1⟩).1, lowerT (e_lo ⟨w, h1⟩).2)
    else
      have h2 : w ∈ W_hi := (Set.mem_union w W_lo W_hi).mp (hcover.symm ▸ Set.mem_univ w) |>.resolve_left h1
      (H.symm (e_hi ⟨w, h2⟩).1, upperT (e_hi ⟨w, h2⟩).2)
  let bwd : M × unitInterval → W := fun p =>
    if ht : (p.2 : ℝ) ≤ 1 / 2 then (e_lo.symm (p.1, invLowerT ⟨p.2, ht⟩)).1
    else (e_hi.symm (H p.1, invUpperT ⟨p.2, le_of_not_ge ht⟩)).1
  have hfwd_W_lo : ∀ w (h1 : w ∈ W_lo), fwd w = ((e_lo ⟨w, h1⟩).1, lowerT (e_lo ⟨w, h1⟩).2) := by
    intro w h1; simp only [fwd, h1, ↓reduceDIte]
  have hfwd_W_hi : ∀ w (h2 : w ∈ W_hi), fwd w = (H.symm (e_hi ⟨w, h2⟩).1, upperT (e_hi ⟨w, h2⟩).2) := by
    intro w h2
    by_cases h1 : w ∈ W_lo
    · rw [hfwd_W_lo w h1]
      have ht1 : (e_lo ⟨w, h1⟩).2 = 1 := (hmid_lo w h1).mp h2
      have ht2 : (e_hi ⟨w, h2⟩).2 = 0 := (hmid_hi w h2).mp h1
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [hglue w h1 h2, H.symm_apply_apply]
      · simp [lowerT, upperT, ht1, ht2]
    · simp only [fwd, h1, ↓reduceDIte]
  have hbwd_le : ∀ p : M × unitInterval, (ht : (p.2 : ℝ) ≤ 1 / 2) →
      bwd p = (e_lo.symm (p.1, invLowerT ⟨p.2, ht⟩)).1 := by
    intro p ht; simp only [bwd, ht, ↓reduceDIte]
  have hbwd_ge : ∀ p : M × unitInterval, (ht : 1 / 2 ≤ (p.2 : ℝ)) →
      bwd p = (e_hi.symm (H p.1, invUpperT ⟨p.2, ht⟩)).1 := by
    intro p ht
    by_cases hle : (p.2 : ℝ) ≤ 1 / 2
    · have heq : (p.2 : ℝ) = 1 / 2 := le_antisymm hle ht
      rw [hbwd_le p hle]
      have hinvL : invLowerT ⟨p.2, hle⟩ = 1 := Subtype.ext (by change 2 * (p.2 : ℝ) = 1; linarith)
      have hinvU : invUpperT ⟨p.2, ht⟩ = 0 := Subtype.ext (by change 2 * (p.2 : ℝ) - 1 = 0; linarith)
      rw [hinvL, hinvU]
      set w := e_lo.symm (p.1, 1)
      have hw1 : w.1 ∈ W_lo := w.2
      have hw_e_lo : e_lo ⟨w.1, hw1⟩ = (p.1, 1) := e_lo.apply_symm_apply (p.1, 1)
      have hw2 : w.1 ∈ W_hi := (hmid_lo w.1 hw1).mpr (congrArg Prod.snd hw_e_lo)
      have hw_e_hi2 : (e_hi ⟨w.1, hw2⟩).2 = 0 := (hmid_hi w.1 hw2).mp hw1
      have hw_e_hi1 : (e_hi ⟨w.1, hw2⟩).1 = H p.1 := by
        rw [hglue w.1 hw1 hw2, congrArg Prod.fst hw_e_lo]
      have hw_e_hi : e_hi ⟨w.1, hw2⟩ = (H p.1, 0) := Prod.ext hw_e_hi1 hw_e_hi2
      have := congrArg (fun q => (e_hi.symm q).1) hw_e_hi
      simpa [e_hi.symm_apply_apply] using this
    · simp only [bwd, hle, ↓reduceDIte]
  have hfwd_cont : Continuous fwd := by
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hW_lo_closed hW_hi_closed
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun w : W_lo => fwd w.1)
      have heq : (fun w : W_lo => fwd w.1) = fun w : W_lo => ((e_lo w).1, lowerT (e_lo w).2) := by
        funext w; exact hfwd_W_lo w.1 w.2
      rw [heq]
      exact (continuous_fst.comp e_lo.continuous).prodMk (hlowerT_cont.comp (continuous_snd.comp e_lo.continuous))
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun w : W_hi => fwd w.1)
      have heq : (fun w : W_hi => fwd w.1) = fun w : W_hi => (H.symm (e_hi w).1, upperT (e_hi w).2) := by
        funext w; exact hfwd_W_hi w.1 w.2
      rw [heq]
      exact (H.symm.continuous.comp (continuous_fst.comp e_hi.continuous)).prodMk
        (hupperT_cont.comp (continuous_snd.comp e_hi.continuous))
  have hbwd_cont : Continuous bwd := by
    let Y_lo : Set (M × unitInterval) := {p | (p.2 : ℝ) ≤ 1 / 2}
    let Y_hi : Set (M × unitInterval) := {p | 1 / 2 ≤ (p.2 : ℝ)}
    have hY_lo_closed : IsClosed Y_lo :=
      isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    have hY_hi_closed : IsClosed Y_hi :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have hYcov : Y_lo ∪ Y_hi = Set.univ := by
      ext p; simp only [Y_lo, Y_hi, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hYcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hY_lo_closed hY_hi_closed
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun q : Y_lo => bwd q.1)
      have heq : (fun q : Y_lo => bwd q.1) =
          fun q : Y_lo => (e_lo.symm (q.1.1, invLowerT ⟨q.1.2, q.2⟩)).1 := by
        funext q; exact hbwd_le q.1 q.2
      rw [heq]
      refine continuous_subtype_val.comp (e_lo.symm.continuous.comp ?_)
      refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
      exact hinvLowerT_cont.comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2)
    · rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun q : Y_hi => bwd q.1)
      have heq : (fun q : Y_hi => bwd q.1) =
          fun q : Y_hi => (e_hi.symm (H q.1.1, invUpperT ⟨q.1.2, q.2⟩)).1 := by
        funext q; exact hbwd_ge q.1 q.2
      rw [heq]
      refine continuous_subtype_val.comp (e_hi.symm.continuous.comp ?_)
      refine (H.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk ?_
      exact hinvUpperT_cont.comp
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun q => q.2)
  refine ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun w => by
      by_cases h1 : w ∈ W_lo
      · rw [hfwd_W_lo w h1]
        have hle : (lowerT (e_lo ⟨w, h1⟩).2 : ℝ) ≤ 1 / 2 := by
          change ((e_lo ⟨w, h1⟩).2 : ℝ) / 2 ≤ 1 / 2
          linarith [(e_lo ⟨w, h1⟩).2.2.2]
        rw [hbwd_le _ hle]
        have hback : invLowerT ⟨lowerT (e_lo ⟨w, h1⟩).2, hle⟩ = (e_lo ⟨w, h1⟩).2 := by
          apply Subtype.ext; change 2 * (((e_lo ⟨w, h1⟩).2 : ℝ) / 2) = _; ring
        rw [hback]; dsimp only; rw [Prod.mk.eta, e_lo.symm_apply_apply]
      · have h2 : w ∈ W_hi := (Set.mem_union w W_lo W_hi).mp (hcover.symm ▸ Set.mem_univ w) |>.resolve_left h1
        rw [hfwd_W_hi w h2]
        have hge : 1 / 2 ≤ (upperT (e_hi ⟨w, h2⟩).2 : ℝ) := by
          change 1 / 2 ≤ (1 + ((e_hi ⟨w, h2⟩).2 : ℝ)) / 2
          linarith [(e_hi ⟨w, h2⟩).2.2.1]
        rw [hbwd_ge _ hge]
        have hback : invUpperT ⟨upperT (e_hi ⟨w, h2⟩).2, hge⟩ = (e_hi ⟨w, h2⟩).2 := by
          apply Subtype.ext; change 2 * ((1 + ((e_hi ⟨w, h2⟩).2 : ℝ)) / 2) - 1 = _; ring
        rw [hback]; dsimp only; rw [H.apply_symm_apply, Prod.mk.eta, e_hi.symm_apply_apply]
    right_inv := fun p => by
      by_cases hle : (p.2 : ℝ) ≤ 1 / 2
      · rw [hbwd_le p hle]
        set q := e_lo.symm (p.1, invLowerT ⟨p.2, hle⟩)
        rw [hfwd_W_lo q.1 q.2]
        have hq : e_lo ⟨q.1, q.2⟩ = (p.1, invLowerT ⟨p.2, hle⟩) := e_lo.apply_symm_apply _
        rw [hq]
        refine Prod.ext rfl (Subtype.ext ?_)
        change (2 * (p.2 : ℝ)) / 2 = (p.2 : ℝ); ring
      · have hge : 1 / 2 ≤ (p.2 : ℝ) := le_of_not_ge hle
        rw [hbwd_ge p hge]
        set q := e_hi.symm (H p.1, invUpperT ⟨p.2, hge⟩)
        rw [hfwd_W_hi q.1 q.2]
        have hq : e_hi ⟨q.1, q.2⟩ = (H p.1, invUpperT ⟨p.2, hge⟩) := e_hi.apply_symm_apply _
        rw [hq]
        refine Prod.ext (H.symm_apply_apply p.1) (Subtype.ext ?_)
        change (1 + (2 * (p.2 : ℝ) - 1)) / 2 = (p.2 : ℝ); ring
    continuous_toFun := hfwd_cont
    continuous_invFun := hbwd_cont
  }⟩

end ProductGluing

/-! ### Part 3: Controlled Parallel Handle-Slide Reduction to Kronecker Delta -/

section ControlledHandleSlides

/-- Extracting the integer matrix entry `(x, y)` of a linear map `L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b`
between locally finite `ℕ`-graded free `ℤ`-modules (representing middle-level 2- and 3-handles
grouped by integer `[0, ∞)`-control slices!). -/
def pairingMatrixEntry {a b : ℕ → ℕ}
    (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b)
    (x : Σ n : ℕ, Fin (a n)) (y : Σ m : ℕ, Fin (b m)) : ℤ :=
  (L (DirectSum.of (fun n => Fin (a n) → ℤ) x.1 (Pi.single x.2 1))) y.1 y.2

/-- **Controlled Parallel Handle-Slide Diagonalization (Freedman–Quinn §7.6–7.7, BKKPR Thm 20.1)**:
Given ANY spread-1 algebraic intersection isomorphism `S : SpreadOneIso a b` between locally finite
2-handles (indexed by `Σ n, Fin (a n)`) and 3-handles (indexed by `Σ m, Fin (b m)`) over `[0, ∞)`,
there exist:
- two parallel disjoint rounds of bounded-spread elementary-and-sign handle slides
  `U : BlockElementaryG b` (on `G_{2k} ⊕ G_{2k+1}`) and
  `V : BlockElementaryF a` (on `F_0` and `F_{2k+1} ⊕ F_{2k+2}`), and
- a bijection `σ : (Σ n, Fin (a n)) ≃ (Σ m, Fin (b m))` of control spread `≤ 2`,

such that the transformed middle-level algebraic intersection matrix `U ∘ S ∘ V` is **EXACTLY
the Kronecker delta**: `pairingMatrixEntry (U ∘ S ∘ V) x y = if σ x = y then 1 else 0`! -/
theorem controlled_handle_slides_to_delta {a b : ℕ → ℕ} (S : SpreadOneIso a b) :
    ∃ (U : BlockElementaryG b) (V : BlockElementaryF a)
      (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m))),
      (∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) ∧
      ∀ (x : Σ n : ℕ, Fin (a n)) (y : Σ m : ℕ, Fin (b m)),
        pairingMatrixEntry
          ((U.toLinearEquiv.toLinearMap.comp S.equiv.toLinearMap).comp V.toLinearEquiv.toLinearMap)
          x y =
          if perm x = y then 1 else 0 := by
  obtain ⟨U, V, perm, hspread, hdiag⟩ := controlled_unimodular_reduction S
  refine ⟨U, V, perm, hspread, fun x y => ?_⟩
  rcases x with ⟨n, i⟩
  rcases y with ⟨m, j⟩
  change (U.toLinearEquiv (S.equiv (V.toLinearEquiv
    (DirectSum.of (fun k => Fin (a k) → ℤ) n (Pi.single i 1))))) m j =
    if perm ⟨n, i⟩ = ⟨m, j⟩ then 1 else 0
  rw [hdiag n i]
  by_cases hm : (perm ⟨n, i⟩).1 = m
  · generalize hperm : perm ⟨n, i⟩ = p at hm ⊢
    rcases p with ⟨m', j'⟩
    dsimp only at hm
    subst hm
    simp only [DirectSum.of_eq_same, Pi.single_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    by_cases hj : j = j'
    · subst hj; simp
    · have hj' : j' ≠ j := Ne.symm hj
      simp [hj, hj']
  · have hne : perm ⟨n, i⟩ ≠ ⟨m, j⟩ := fun h => hm (congrArg Sigma.fst h)
    rw [ite_eq_right hne]
    have hz := DirectSum.of_eq_of_ne (β := fun k => Fin (b k) → ℤ) (perm ⟨n, i⟩).1 m
      (Pi.single (perm ⟨n, i⟩).2 (1 : ℤ)) (Ne.symm hm)
    rw [hz]
    rfl

end ControlledHandleSlides

/-! ### Part 4: Simultaneous Parallel 5D 2/3-Handle Cancellation -/

section ParallelHandleCancellation

/-- **Simultaneous Parallel 5D 2/3-Handle Cancellation Theorem**:
Given a 5-dimensional cobordism `W` with bottom boundary `M₀` and a locally finite, pairwise
disjoint family of cancelling 2/3-handle blocks `{K i}` (with open interiors `U i ⊆ K i`),
corresponding product handle blocks `B i × unitInterval` in `M₀ × unitInterval` (with open
interiors `V i × unitInterval`), a product homeomorphism outside `⋃ i, U i`, and local
cancellation homeomorphisms `eCancel i : K i ≃ₜ (B i × unitInterval)` matching the outside
product on `K i \ U i`, we obtain a **global product homeomorphism `W ≃ₜ M₀ × unitInterval`**! -/
theorem proper_product_of_cancelling_handle_blocks
    {W M₀ ι : Type*} [TopologicalSpace W] [TopologicalSpace M₀]
    (K U : ι → Set W)
    (B V : ι → Set M₀)
    (hK_closed : ∀ i, IsClosed (K i))
    (hU_open : ∀ i, IsOpen (U i))
    (hUK : ∀ i, U i ⊆ K i)
    (hK_disj : Pairwise (Disjoint on K))
    (hK_lf : LocallyFinite K)
    (hB_closed : ∀ i, IsClosed (B i))
    (hV_open : ∀ i, IsOpen (V i))
    (hVB : ∀ i, V i ⊆ B i)
    (hB_disj : Pairwise (Disjoint on B))
    (hB_lf : LocallyFinite B)
    (eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ
      ((⋃ i, (V i ×ˢ (Set.univ : Set unitInterval)))ᶜ : Set (M₀ × unitInterval)))
    (eCancel : ∀ i, K i ≃ₜ (B i ×ˢ (Set.univ : Set unitInterval)))
    (hmaps_UV : ∀ i (x : K i),
      x.1 ∈ U i ↔ (eCancel i x).1 ∈ (V i ×ˢ (Set.univ : Set unitInterval)))
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eCancel i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1) :
    Nonempty (W ≃ₜ M₀ × unitInterval) := by
  let L : ι → Set (M₀ × unitInterval) := fun i => B i ×ˢ Set.univ
  let V' : ι → Set (M₀ × unitInterval) := fun i => V i ×ˢ Set.univ
  have hL_closed : ∀ i, IsClosed (L i) := fun i => (hB_closed i).prod isClosed_univ
  have hV'_open : ∀ i, IsOpen (V' i) := fun i => (hV_open i).prod isOpen_univ
  have hV'L : ∀ i, V' i ⊆ L i := fun i => Set.prod_mono (hVB i) Subset.rfl
  have hL_disj : Pairwise (Disjoint on L) := by
    intro i j hij
    change Disjoint (L i) (L j)
    rw [Set.disjoint_left]
    rintro ⟨m, t⟩ hm1 hm2
    exact Set.disjoint_left.mp (hB_disj hij) hm1.1 hm2.1
  have hL_lf : LocallyFinite L := by
    intro ⟨m, t⟩
    obtain ⟨O, hOnhds, hOfin⟩ := hB_lf m
    refine ⟨O ×ˢ Set.univ, prod_mem_nhds hOnhds Filter.univ_mem, ?_⟩
    refine hOfin.subset fun i hi => ?_
    rcases hi with ⟨⟨m', t'⟩, ⟨hm'B, _⟩, ⟨hm'O, _⟩⟩
    exact ⟨m', hm'B, hm'O⟩
  exact ⟨paste_locallyFinite_block_homeomorph K U L V'
    hK_closed hL_closed hU_open hV'_open hUK hV'L hK_lf hL_lf hK_disj hL_disj
    eOut eCancel hmaps_UV hagree⟩

end ParallelHandleCancellation

end Poincare4DModern.Outer
