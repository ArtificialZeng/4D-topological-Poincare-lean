import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.StandardHandleDesign
import Submission.P4D.Poincare4DModern.Core.KirbyTowerModel4D
import Submission.P4D.Poincare4DModern.Core.RedBloodCell

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# General Topological Red-Blood-Cell Holes⁺ Design & BKKPR §28.5 Standard Handle Assembly
(Behrens–Kalmár–Kim–Powell–Ray 2021, Lemma 26.3, §§28.4–28.6, Props. 28.21 & 28.23)

While `Core.StandardHandleDesign.canonicalStandardHandleDesign` placed red-blood-cell holes⁺ inside
fixed affine Euclidean balls, in BKKPR §28.5 the actual holes⁺ in the standard 2-handle
`StandardHandleH = D² × D²` are Kirby slice-disc complements union perturbed spanning discs, which
are **arbitrary topological Red Blood Cells** (`RedBloodCell.IsRedBloodCell`) separated by open
Cantor shells in `handleCoreOpen`.

This module proves that ANY separated null family of topological Red Blood Cells in
`handleCoreOpen ⊆ D² × D²` unconditionally builds a complete `StandardHandleRBCData ι` (hence
discharges **α-shrink (Prop. 28.21)**, **nowhere-dense singular image (Prop. 28.23)**, and feeds
directly into `KirbyTowerModel4D.skyscraper_isStandard_of_prop26_7_and_wordDesign`!):

1. **Part 1 — Topological Boundary & Local Avoidance of Every `IsRedBloodCell`**:
   - **`IsRedBloodCell.exists_mem_not_mem_interior`**: EVERY red blood cell `E` in ANY topological
     space `X` contains a point `x ∈ E \ interior E` (lifted from `0 ∈ ModelRBC \ interior ModelRBC`
     via the local open embedding `f`!).
   - **`IsRedBloodCell.exists_open_compl_in_nhd`**: in ANY `T2Space X`, every open neighborhood `U`
     of a red blood cell `E` (`E ⊆ U`) contains a nonempty open set `V = U \ E ⊆ U` disjoint from `E`!
   - **`isRedBloodCell_of_open_embedding_modelRBC`**: any open embedding `Φ : Euc 4 → X` (or on an
     open ball `Metric.ball 0 R` with `ModelRBC ⊆ Metric.ball 0 R`) sends `ModelRBC` to an
     `IsRedBloodCell`!

2. **Part 2 — Unconditional `StandardHandleRBCData ι` for Arbitrary Separated Null RBCs**:
   - **`standardHandleRBCData_of_separated_rbcs`**: given ANY family `hole : ι → Set StandardHandleH`
     of topological red blood cells (`∀ i, IsRedBloodCell (hole i)`) separated by pairwise disjoint
     open neighborhoods `shell i ⊆ handleCoreOpen` (`hole i ⊆ shell i`) forming a null collection
     `IsNullCollection (Set.range hole)`, constructs `StandardHandleRBCData ι` unconditionally with
     `Design_H := (⋃ i, interior (hole i))ᶜ`!
   - **`alpha_shrink_of_separated_rbcs`** & **`isNowhereDense_singularImage_of_separated_rbcs`**:
     immediate corollaries discharging BKKPR Propositions 28.21 and 28.23 for arbitrary topological
     red blood cells in `D² × D²`!

3. **Part 3 — End-to-End Standardness from Separated Topological RBCs + Word-Design Atlas**:
   - **`skyscraper_isStandard_of_separated_rbcs_and_wordDesign`**: chains Part 2 with
     `KirbyTowerModel4D.skyscraper_isStandard_of_prop26_7_and_wordDesign`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.Decomposition

/-! ## Part 1 — Topological Boundary & Local Avoidance of Every `IsRedBloodCell` -/

section TopologicalRBCLemmas

/-- **Every Topological Red Blood Cell Has a Non-Interior Point**:
If `IsRedBloodCell E` in ANY topological space `X`, then `∃ x ∈ E, x ∉ interior E`!
In particular `E.Nonempty` and `(E \ interior E).Nonempty`! -/
theorem IsRedBloodCell.exists_mem_not_mem_interior
    {X : Type*} [TopologicalSpace X] {E : Set X} (hE : IsRedBloodCell E) :
    ∃ x ∈ E, x ∉ interior E := by
  rcases hE with ⟨N, f, _, hE_int, hf_emb, hopen_int, hf_E⟩
  have h0_mem : (0 : Euc 4) ∈ f '' (((↑) : N → X) ⁻¹' E) := hf_E.symm ▸ zero_mem_modelRBC
  rcases h0_mem with ⟨y, hyE, hy0⟩
  refine ⟨y.1, hyE, fun hy_intE => ?_⟩
  -- `W := (↑) ⁻¹' (interior E ∩ interior N)` is open in `N`, contained in `(↑) ⁻¹' interior N`.
  let W_int : Set N := ((↑) : N → X) ⁻¹' (interior E ∩ interior N)
  have hW_open_N : IsOpen W_int :=
    (isOpen_interior.inter isOpen_interior).preimage continuous_subtype_val
  have hW_sub_int : W_int ⊆ ((↑) : N → X) ⁻¹' interior N := fun _ hz => hz.2
  have hW_sub_E : W_int ⊆ ((↑) : N → X) ⁻¹' E := fun _ hz => interior_subset (s := E) hz.1
  -- Since `f` is an embedding and `f '' ((↑) ⁻¹' interior N)` is open in `Euc 4`, `f '' W_int` is open!
  obtain ⟨U, hU_open, hU_eq⟩ := hf_emb.isOpen_iff.mp hW_open_N
  have hfW_eq : f '' W_int = U ∩ (f '' (((↑) : N → X) ⁻¹' interior N)) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ⟨w, hW_sub_int hw, rfl⟩⟩
      have : w ∈ f ⁻¹' U := hU_eq.symm ▸ hw
      exact this
    · rintro ⟨hzU, ⟨w, hw_int, rfl⟩⟩
      have hwW : w ∈ W_int := hU_eq ▸ hzU
      exact ⟨w, hwW, rfl⟩
  have hfW_open : IsOpen (f '' W_int) := hfW_eq ▸ hU_open.inter hopen_int
  have hfW_sub_RBC : f '' W_int ⊆ ModelRBC := by
    rw [← hf_E]
    exact Set.image_mono hW_sub_E
  have h0_in_fW : (0 : Euc 4) ∈ f '' W_int :=
    ⟨y, ⟨hy_intE, hE_int hyE⟩, hy0⟩
  have h0_int : (0 : Euc 4) ∈ interior ModelRBC :=
    interior_maximal hfW_sub_RBC hfW_open h0_in_fW
  exact zero_not_mem_interior_modelRBC h0_int

/-- **Local Complement Openness Around Any Topological Red Blood Cell**:
In any Hausdorff space `X`, if `IsRedBloodCell E` and `U` is ANY open neighborhood of `E`
(`E ⊆ U`), then `U \ E` is **open and nonempty** (and contained in `U`, disjoint from `E`)! -/
theorem IsRedBloodCell.exists_open_compl_in_nhd
    {X : Type*} [TopologicalSpace X] [T2Space X] {E U : Set X}
    (hE : IsRedBloodCell E) (hU : IsOpen U) (hEU : E ⊆ U) :
    IsOpen (U \ E) ∧ (U \ E).Nonempty := by
  have hE_closed : IsClosed E := hE.isCompact.isClosed
  refine ⟨hU.sdiff hE_closed, ?_⟩
  obtain ⟨x, hxE, hx_not_int⟩ := hE.exists_mem_not_mem_interior
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hUE : U ⊆ E := Set.sdiff_eq_empty.mp hne
  exact hx_not_int (interior_maximal hUE hU (hEU hxE))

/-- **Open-Embedding Criterion for `IsRedBloodCell` (BKKPR Lemma 26.3)**:
If `Φ : Metric.closedBall (0 : Euc 4) 1 → X` is a topological embedding into a Hausdorff space `X`
whose restriction to `Metric.ball 0 1` has open image (e.g. any flat/tame 4-ball neighborhood in
`D² × D²`), and `E = Φ '' (Subtype.val ⁻¹' ModelRBC)` lies inside `Φ '' (Subtype.val ⁻¹' Metric.ball 0 1)`
(note `ModelRBC ⊆ Metric.ball (0 : Euc 4) (3 / 4)`!), then `IsRedBloodCell E`! -/
theorem isRedBloodCell_of_ball_embedding
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {Φ : Metric.closedBall (0 : Euc 4) 1 → X}
    (hΦ_emb : Topology.IsEmbedding Φ)
    (hΦ_open : IsOpen (Φ '' {z : Metric.closedBall (0 : Euc 4) 1 | ‖(z : Euc 4)‖ < 1})) :
    IsRedBloodCell (Φ '' {z : Metric.closedBall (0 : Euc 4) 1 | (z : Euc 4) ∈ ModelRBC}) := by
  have hRBC_half : ∀ x ∈ ModelRBC, ‖x‖ < 1 / 2 := by
    intro x hx
    have hball := scaledRBCEuc_subset_ball_half (0 : Euc 4) zero_lt_one
    have hx_scaled : x ∈ scaledRBCEuc (0 : Euc 4) 1 := by
      refine ⟨x, hx, ?_⟩
      simp
    simpa [Metric.mem_ball, dist_zero_right] using hball hx_scaled
  -- Use the shrunk closed ball `B_{3/4} ⊆ B̊_1` as `N`, so `Φ` is an open embedding on `B̊_1 ⊇ N`!
  let cb34 : Set (Metric.closedBall (0 : Euc 4) 1) := {z | ‖(z : Euc 4)‖ ≤ 3 / 4}
  let b34 : Set (Metric.closedBall (0 : Euc 4) 1) := {z | ‖(z : Euc 4)‖ < 3 / 4}
  let b1 : Set (Metric.closedBall (0 : Euc 4) 1) := {z | ‖(z : Euc 4)‖ < 1}
  have hcb34_cpt : IsCompact cb34 :=
    (isCompact_univ : IsCompact (Set.univ : Set (Metric.closedBall (0 : Euc 4) 1))).of_isClosed_subset
      (isClosed_le continuous_subtype_val.norm continuous_const) (subset_univ _)
  have hb34_open : IsOpen b34 := isOpen_lt continuous_subtype_val.norm continuous_const
  -- Any open set `W ⊆ b1` has open image `Φ '' W` in `X` (because `Φ '' b1` is open and `Φ` is an embedding!).
  have hΦ_open_sub : ∀ W : Set (Metric.closedBall (0 : Euc 4) 1),
      IsOpen W → W ⊆ b1 → IsOpen (Φ '' W) := by
    intro W hW hWb1
    obtain ⟨U, hU_open, hU_eq⟩ := hΦ_emb.isOpen_iff.mp hW
    have hEq : Φ '' W = U ∩ (Φ '' b1) := by
      ext x
      constructor
      · rintro ⟨z, hzW, rfl⟩
        have hzU : z ∈ Φ ⁻¹' U := hU_eq.symm ▸ hzW
        exact ⟨hzU, ⟨z, hWb1 hzW, rfl⟩⟩
      · rintro ⟨hxU, ⟨z, hzb1, rfl⟩⟩
        exact ⟨z, hU_eq ▸ hxU, rfl⟩
    rw [hEq]
    exact hU_open.inter hΦ_open
  let N : Set X := Φ '' cb34
  have hN_closed : IsClosed N := (hcb34_cpt.image hΦ_emb.continuous).isClosed
  have hb34_sub_cb34 : b34 ⊆ cb34 := fun z (hz : ‖(z : Euc 4)‖ < 3 / 4) => le_of_lt hz
  have hb34_sub_b1 : b34 ⊆ b1 := fun z (hz : ‖(z : Euc 4)‖ < 3 / 4) => lt_trans hz (by norm_num)
  have hΦb34_open : IsOpen (Φ '' b34) := hΦ_open_sub b34 hb34_open hb34_sub_b1
  have hΦb34_sub_intN : Φ '' b34 ⊆ interior N :=
    interior_maximal (Set.image_mono hb34_sub_cb34) hΦb34_open
  let E : Set X := Φ '' {z : Metric.closedBall (0 : Euc 4) 1 | (z : Euc 4) ∈ ModelRBC}
  have hE_sub_intN : E ⊆ interior N := by
    rintro _ ⟨z, hzRBC, rfl⟩
    exact hΦb34_sub_intN ⟨z, lt_trans (hRBC_half z.1 hzRBC) (by norm_num), rfl⟩
  let eΦ : cb34 ≃ₜ N :=
    (by
      let g : cb34 → N := fun z => ⟨Φ z.1, ⟨z.1, z.2, rfl⟩⟩
      have hg : Topology.IsEmbedding g := by
        rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
        exact hΦ_emb.comp Topology.IsEmbedding.subtypeVal
      exact hg.toHomeomorphOfSurjective (fun ⟨_, z, hz, hzx⟩ => ⟨⟨z, hz⟩, Subtype.ext hzx⟩))
  let f : N → Euc 4 := fun x => (eΦ.symm x).1.1
  have hf_emb : Topology.IsEmbedding f :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).comp eΦ.symm.isEmbedding
  have hf_E : f '' (((↑) : N → X) ⁻¹' E) = ModelRBC := by
    ext v
    constructor
    · rintro ⟨x, hxE, rfl⟩
      rcases hxE with ⟨z, hzRBC, hzx⟩
      have hz34 : z ∈ cb34 := le_of_lt (lt_trans (hRBC_half z.1 hzRBC) (by norm_num))
      have hxz : x = eΦ ⟨z, hz34⟩ := Subtype.ext hzx.symm
      rw [hxz]
      change (eΦ.symm (eΦ ⟨z, hz34⟩)).1.1 ∈ ModelRBC
      rw [eΦ.symm_apply_apply]
      exact hzRBC
    · intro hv
      have hv1 : ‖v‖ ≤ 1 := le_of_lt (lt_trans (hRBC_half v hv) (by norm_num))
      let z : Metric.closedBall (0 : Euc 4) 1 := ⟨v, mem_closedBall_zero_iff.mpr hv1⟩
      have hz34 : z ∈ cb34 := le_of_lt (lt_trans (hRBC_half v hv) (by norm_num))
      refine ⟨eΦ ⟨z, hz34⟩, ⟨z, hv, rfl⟩, ?_⟩
      change (eΦ.symm (eΦ ⟨z, hz34⟩)).1.1 = v
      rw [eΦ.symm_apply_apply]
  have hf_open_int : IsOpen (f '' (((↑) : N → X) ⁻¹' interior N)) := by
    -- Every `x ∈ interior N` maps into `Metric.ball 0 (3 / 4)`? Wait: even better, prove directly
    -- that `f '' ((↑)⁻¹' interior N)` is open because `Φ⁻¹(interior N) ⊆ cb34 ⊆ b1` is open in `b1`,
    -- wait: `Φ ⁻¹' interior N` is open in `closedBall 0 1`, AND contained in `cb34 ⊆ b1`, so its
    -- image under `Subtype.val : closedBall 0 1 → Euc 4` is open in `Euc 4`!
    have hpre_open : IsOpen (Φ ⁻¹' interior N) := isOpen_interior.preimage hΦ_emb.continuous
    have hpre_sub_cb34 : Φ ⁻¹' interior N ⊆ cb34 := by
      intro z hz
      rcases interior_subset hz with ⟨z', hz', hEq⟩
      exact hΦ_emb.injective hEq ▸ hz'
    have hpre_sub_b1 : Φ ⁻¹' interior N ⊆ b1 := fun z hz =>
      lt_of_le_of_lt (show ‖(z : Euc 4)‖ ≤ 3 / 4 from hpre_sub_cb34 hz) (by norm_num)
    obtain ⟨U, hU_open, hU_eq⟩ :=
      (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
        (Subtype.val : Metric.closedBall (0 : Euc 4) 1 → Euc 4)).isOpen_iff.mp hpre_open
    have hEq : f '' (((↑) : N → X) ⁻¹' interior N) = U ∩ Metric.ball (0 : Euc 4) 1 := by
      ext v
      constructor
      · rintro ⟨x, hx_int, rfl⟩
        let z : Metric.closedBall (0 : Euc 4) 1 := (eΦ.symm x).1
        have hΦz : Φ z = x.1 := by
          have := congrArg Subtype.val (eΦ.apply_symm_apply x)
          exact this
        have hz_pre : z ∈ Φ ⁻¹' interior N := by
          change Φ z ∈ interior N
          rw [hΦz]
          exact hx_int
        have hzU : z ∈ Subtype.val ⁻¹' U := hU_eq.symm ▸ hz_pre
        have hzb1 : z.1 ∈ Metric.ball (0 : Euc 4) 1 := mem_ball_zero_iff.mpr (hpre_sub_b1 hz_pre)
        exact ⟨hzU, hzb1⟩
      · rintro ⟨hvU, hvb1⟩
        let z : Metric.closedBall (0 : Euc 4) 1 := ⟨v, Metric.ball_subset_closedBall hvb1⟩
        have hz_pre : z ∈ Φ ⁻¹' interior N := hU_eq ▸ hvU
        have hz34 : z ∈ cb34 := hpre_sub_cb34 hz_pre
        refine ⟨eΦ ⟨z, hz34⟩, hz_pre, ?_⟩
        change (eΦ.symm (eΦ ⟨z, hz34⟩)).1.1 = v
        rw [eΦ.symm_apply_apply]
    rw [hEq]
    exact hU_open.inter Metric.isOpen_ball
  exact ⟨N, f, hN_closed, hE_sub_intN, hf_emb, hf_open_int, hf_E⟩

end TopologicalRBCLemmas

/-! ## Part 2 — Unconditional `StandardHandleRBCData ι` for Arbitrary Separated Null RBCs -/

section GeneralStandardHandleRBC

/-- **Unconditional `StandardHandleRBCData ι` from ANY Separated Null Family of Topological Red
Blood Cells in `handleCoreOpen ⊆ D² × D²` (BKKPR §28.5, Props. 28.21 & 28.23)**:
Given ANY family `hole : ι → Set StandardHandleH` of topological Red Blood Cells
(`∀ i, IsRedBloodCell (hole i)`) separated by pairwise disjoint open neighborhoods
`shell : ι → Set StandardHandleH` inside `handleCoreOpen` (`hole i ⊆ shell i ⊆ handleCoreOpen`)
and forming a null collection (`IsNullCollection (Set.range hole)`), unconditionally constructs a
complete `StandardHandleRBCData ι` with `Design_H := (⋃ i, interior (hole i))ᶜ`! -/
def standardHandleRBCData_of_separated_rbcs
    {ι : Type*}
    (hole : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2))
    (shell : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hrbc : ∀ i, IsRedBloodCell (hole i))
    (hshell_open : ∀ i, IsOpen (shell i))
    (hhole_sub : ∀ i, hole i ⊆ shell i)
    (hshell_core : ∀ i, shell i ⊆ handleCoreOpen)
    (hshell_disj : Pairwise fun i j => Disjoint (shell i) (shell j))
    (hnull : IsNullCollection (Set.range hole)) :
    StandardHandleRBCData ι := by
  have hhole_disj : Pairwise fun i j => Disjoint (hole i) (hole j) := fun i j hij =>
    (hshell_disj hij).mono (hhole_sub i) (hhole_sub j)
  have hhole_inj : Function.Injective hole := by
    intro i j hEq
    by_contra hne
    obtain ⟨x, hxi⟩ := (hrbc i).nonempty
    have hxj : x ∈ hole j := hEq ▸ hxi
    exact Set.disjoint_left.mp (hhole_disj hne) hxi hxj
  let H_plus : Decomposition (ClosedUnitBall 2 × ClosedUnitBall 2) :=
    { elements := Set.range hole
      pairwiseDisjoint := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact hhole_disj (fun h => hne (congrArg hole h)) }
  let Design_H : Set (ClosedUnitBall 2 × ClosedUnitBall 2) :=
    (⋃ i : ι, interior (hole i))ᶜ
  have hhole_disj_bdry : ∀ i, Disjoint (hole i) (stdAttachingCollar ∪ HandleBoundary) := by
    intro i
    have hsub : hole i ⊆ handleCoreOpen := (hhole_sub i).trans (hshell_core i)
    rw [handleCoreOpen_eq_compl] at hsub
    exact Set.disjoint_left.mpr fun x hx => hsub hx
  exact
    { Design_H := Design_H
      hole := hole
      H_plus := H_plus
      H_plus_elements_eq := rfl
      hole_injective := hhole_inj
      isClosed_Design_H := (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl
      handleBoundary_subset_Design_H := fun x hx hmem => by
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact Set.disjoint_left.mp (hhole_disj_bdry i) (interior_subset hi) (Or.inr hx)
      stdAttachingCollar_subset_Design_H := fun x hx hmem => by
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact Set.disjoint_left.mp (hhole_disj_bdry i) (interior_subset hi) (Or.inl hx)
      H_plus_null := hnull
      H_plus_rbc := by rintro _ ⟨i, rfl⟩; exact hrbc i
      H_plus_disjoint := by rintro _ ⟨i, rfl⟩; exact hhole_disj_bdry i
      H_plus_cover := fun y hy => by
        have hmem : y ∈ ⋃ i : ι, interior (hole i) := by
          by_contra hnot; exact hy hnot
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact ⟨hole i, ⟨i, rfl⟩, interior_subset hi⟩
      H_plus_meet := by
        rintro _ ⟨i, rfl⟩
        obtain ⟨x, hxi, hx_not_int⟩ := (hrbc i).exists_mem_not_mem_interior
        refine ⟨x, hxi, fun hmem => ?_⟩
        rcases mem_iUnion.mp hmem with ⟨j, hj⟩
        by_cases hij : j = i
        · subst hij; exact hx_not_int hj
        · exact Set.disjoint_left.mp (hhole_disj hij) (interior_subset hj) hxi
      H_plus_local_avoidance := by
        rintro _ ⟨i, rfl⟩ U hU hsubU
        have hUS_open : IsOpen (U ∩ shell i) := hU.inter (hshell_open i)
        have hhole_US : hole i ⊆ U ∩ shell i := subset_inter hsubU (hhole_sub i)
        obtain ⟨hV_open, hV_ne⟩ := (hrbc i).exists_open_compl_in_nhd hUS_open hhole_US
        refine ⟨(U ∩ shell i) \ hole i, hV_open, hV_ne,
          Set.sdiff_subset.trans inter_subset_left, ?_⟩
        rintro _ ⟨j, rfl⟩
        rw [Set.disjoint_left]
        intro x hx hxHj
        by_cases hji : j = i
        · subst hji; exact hx.2 hxHj
        · exact Set.disjoint_left.mp (hshell_disj hji) (hhole_sub j hxHj) hx.1.2 }

/-- **BKKPR Proposition 28.21 (General α-Shrink for Separated Topological RBCs)**:
Every separated null family of topological Red Blood Cells in `handleCoreOpen ⊆ D² × D²` shrinks
rel `stdAttachingCollar ∪ HandleBoundary`! -/
theorem alpha_shrink_of_separated_rbcs
    {ι : Type*}
    (hole shell : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hrbc : ∀ i, IsRedBloodCell (hole i))
    (hshell_open : ∀ i, IsOpen (shell i))
    (hhole_sub : ∀ i, hole i ⊆ shell i)
    (hshell_core : ∀ i, shell i ⊆ handleCoreOpen)
    (hshell_disj : Pairwise fun i j => Disjoint (shell i) (shell j))
    (hnull : IsNullCollection (Set.range hole)) :
    let D := standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
      hshell_core hshell_disj hnull
    ∃ α : (ClosedUnitBall 2 × ClosedUnitBall 2) ≃ₜ D.H_plus.QuotSpace,
      ∀ p ∈ stdAttachingCollar ∪ HandleBoundary, α p = D.H_plus.proj p :=
  (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
    hshell_core hshell_disj hnull).alpha_shrink

/-- **BKKPR Proposition 28.23 (General Nowhere-Dense Singular Image for Separated Topological RBCs)**. -/
theorem isNowhereDense_singularImage_of_separated_rbcs
    {ι : Type*}
    (hole shell : ι → Set (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hrbc : ∀ i, IsRedBloodCell (hole i))
    (hshell_open : ∀ i, IsOpen (shell i))
    (hhole_sub : ∀ i, hole i ⊆ shell i)
    (hshell_core : ∀ i, shell i ⊆ handleCoreOpen)
    (hshell_disj : Pairwise fun i j => Disjoint (shell i) (shell j))
    (hnull : IsNullCollection (Set.range hole)) :
    let D := standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
      hshell_core hshell_disj hnull
    IsNowhereDense {y : D.H_plus.QuotSpace | (D.H_plus.proj ⁻¹' {y}).Nontrivial} :=
  (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
    hshell_core hshell_disj hnull).isNowhereDense_singularImage

/-- **End-to-End Skyscraper Standardness from Separated Topological RBCs + Prop. 26.7 +
BKKPR §28.4 Word-Design Atlas**:
Directly chains `standardHandleRBCData_of_separated_rbcs` with
`KirbyTowerModel4D.skyscraper_isStandard_of_prop26_7_and_wordDesign`! -/
theorem skyscraper_isStandard_of_separated_rbcs_and_wordDesign
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : EmbeddedSkyscraper b)
    (metric : MetricSpace S.carrier)
    (metric_top_eq : metric.toUniformSpace.toTopologicalSpace = S.topSpace)
    (bdryS attachingBdryS verticalBdryS : Set S.carrier)
    (isClosed_bdryS : IsClosed bdryS)
    (isClosed_attachingBdryS : IsClosed attachingBdryS)
    (bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS)
    (interiorSet_eq : S.interiorSet = bdrySᶜ)
    (attachingHomeo : attachingRegion ≃ₜ attachingBdryS)
    (attaching_eq : ∀ p : attachingRegion, S.attaching p = (attachingHomeo p).1)
    (collarMinusS : attachingBdryS → unitInterval → S.carrier)
    (collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS))
    (collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1)
    (tree : @SkyscraperBranchTree S.carrier (metric.replaceTopology metric_top_eq.symm))
    (branch : FinWord → ℕ)
    (hole shell : HoleIndex branch → Set (ClosedUnitBall 2 × ClosedUnitBall 2))
    (hrbc : ∀ i, IsRedBloodCell (hole i))
    (hshell_open : ∀ i, IsOpen (shell i))
    (hhole_sub : ∀ i, hole i ⊆ shell i)
    (hshell_core : ∀ i, shell i ⊆ handleCoreOpen)
    (hshell_disj : Pairwise fun i j => Disjoint (shell i) (shell j))
    (hnull : IsNullCollection (Set.range hole))
    (gapPlus : HoleIndex branch → Set S.carrier)
    (gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx))
    (gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂))
    (gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
      ∃ B ∈ @SkyscraperBranchTree.branchBalls S.carrier
        (metric.replaceTopology metric_top_eq.symm) tree idx.1,
        gapPlus idx ⊆ B)
    (atlas : BKKPR28_4_WordDesignAtlas S.carrier bdryS attachingBdryS attachingHomeo
      collarMinusS branch
      (standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
        hshell_core hshell_disj hnull))
    (gapPlus_compat : ∀ (x : atlas.Design_S) (idx : HoleIndex branch),
      x.1 ∈ gapPlus idx ↔ (atlas.PsiFun x).1 ∈ hole idx)
    (gapPlus_cover : ∀ x : S.carrier, x ∉ atlas.Design_S → ∃ idx : HoleIndex branch, x ∈ gapPlus idx)
    (collarData : KirbyCollarAddingData S.carrier bdryS) :
    S.IsStandard :=
  generalKirbySkyscraper_isStandard
    { embedSky := S
      metric := metric
      metric_top_eq := metric_top_eq
      bdryS := bdryS
      attachingBdryS := attachingBdryS
      verticalBdryS := verticalBdryS
      isClosed_bdryS := isClosed_bdryS
      isClosed_attachingBdryS := isClosed_attachingBdryS
      bdryS_eq_union := bdryS_eq_union
      interiorSet_eq := interiorSet_eq
      attachingHomeo := attachingHomeo
      attaching_eq := attaching_eq
      collarMinusS := collarMinusS
      collarMinusS_isEmbedding := collarMinusS_isEmbedding
      collarMinusS_zero := collarMinusS_zero
      tree := tree
      branch := branch
      Hdata := standardHandleRBCData_of_separated_rbcs hole shell hrbc hshell_open hhole_sub
        hshell_core hshell_disj hnull
      gapPlus := gapPlus
      gapPlus_closed := gapPlus_closed
      gapPlus_pairwiseDisjoint := gapPlus_pairwiseDisjoint
      gapPlus_subset_branchBall := gapPlus_subset_branchBall
      Design_S := atlas.Design_S
      isClosed_Design_S := atlas.isClosed_Design_S
      bdryS_subset_Design_S := atlas.bdryS_subset_Design_S
      attachingCollarS_subset_Design_S := atlas.attachingCollarS_subset_Design_S
      Psi := designHomeo_of_wordDesignAtlas atlas
      Psi_mem_handleBoundary_iff := fun x => atlas.PsiFun_mem_handleBoundary_iff x
      Psi_collarMinus := fun p t => atlas.PsiFun_collarMinus p t
      gapPlus_compat := gapPlus_compat
      gapPlus_cover := gapPlus_cover
      collarData := collarData }

end GeneralStandardHandleRBC

end Poincare4DModern.Core
