import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B2_OnePassCorridorEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04A_Pass2AGAClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_06B3: Unconditional Pass-2B (`GB`) & Full `F3-Sub3` (`ownProbe`-V3) Closure!
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B3_Pass2Stage2Close4D`)

Instantiates `BdyV2_06B2.bdyV2_stage_family_onePass_corridor_pushdown` directly on the finite family
of near Stage-2 `GB` branches meeting `{dist (r p₀) (r y) < (11/100) * R}` using:
- `Sub32V2_04A.sub32_nearGB_corridor_data` (`BdyV2_06A` vertical-corridor cap bundle in `< (9/20) * R`),
- `W3.openBody_clear_v6KbB` (`V0Round1WitnessV3` open-body `v6StepDKbB`-clearance),
- `S2_r1.seamB` & `S2_r1.branchBodiesDisjoint_global` & `S2_r1.branchBodyDisjointForeignStage1`,
- compact closed `(9/20) * R`-shell extraction (`v6attack_isCompact_closedShell`) of the finite nearby
  `W3.toV2.M_B` cap family `S_MB`.

Exports (ALL zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`):
1. `bdyV2_pass2B_GB_onePass_uncond : Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear`
2. `bdyV2_sub32Piece3B_pass2BGBClear_uncond : Sub32Piece3B_Pass2BGBClear`
3. `bdyV2_sub32Piece3_pass2Stage2Clear_uncond : Sub32Piece3_Pass2Stage2Clear`
4. **`bdyV2_sub32V3_withOwnProbe_uncond : Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`** (`k = 0`!)
5. **`bdyV2_f3_sub3_v3_withOwnProbe_uncond : Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`** (`k = 0`!)
6. `bdyV2_sub32V3_of_P1_only : Sub32Piece1_OwnBaseProbeClear → V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred` (`k = 1`)
7. `bdyV2_sub3V3_of_P1_only : Sub32Piece1_OwnBaseProbeClear → V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` (`k = 1`)

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unconditional Pass-2B (`GB`-Only) One-Pass Vertical-Corridor Closure -/

section Pass2BGBClose

/-- **UNCONDITIONAL CLOSURE OF PASS-2B (`Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear`)**:
Clears ALL remaining near Stage-2 `GB` branches simultaneously in ONE vertical-corridor pass
inside `< (9/20) * R` via `BdyV2_06B2.bdyV2_stage_family_onePass_corridor_pushdown`, preserving
`v0Stage4Obs_noCapBdy Qv`, all `S1.T l`, all `GA l j`, all far `GB l j`, boundary `Φ_col`, and
certifying literal `03D2D` `c = 0` vertical corridor against `(v6StepDKMB Qv W3.toV2.M_B, v6StepDKbB Qv)`! -/
theorem bdyV2_pass2B_GB_onePass_uncond : Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ capBIdx ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj_obs hΦ_shell
    φ_F _ _ δ_strip hδs0 hδs_lt _ hΦ_sheetF hF_strip_clean hG_arc_off_B
    R K_GB_far f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  -- 1. Extract the finite family `S_MB` of `M_B` caps meeting the compact closed `(9/20) * R`-shell (+ `capBIdx`):
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (W3.toV2.M_B k).disc.framing) := by
    let p_att : attachingRegion :=
      ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf fun R_b => ?_
    obtain ⟨L_b, _, hLb⟩ := exists_bound_controlRadius_on_Iic (extra05_r1CapRadius η_fill) R_b
    refine ⟨R_b + L_b, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p_att
    have hy_MB : y ∈ Set.range (W3.toV2.M_B k).disc.framing :=
      ⟨p_att.1, (W3.toV2.M_B k).disc.agrees_boundary p_att⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p_att, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L_b := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        (W3.toV2.validMB.hSmall k x hx y hy_MB).le.trans (hLb _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  let S_MB_set : Set Qv.Q.S.κ := insert capBIdx
    {k : Qv.Q.S.κ | (Set.range (W3.toV2.M_B k).disc.core ∩
      {y : M | dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R}).Nonempty}
  have hSMB_fin : S_MB_set.Finite :=
    ((hMB_lf.subset fun k => (W3.toV2.M_B k).disc.range_core_subset).finite_nonempty_inter_compact
      (v6attack_isCompact_closedShell hr_proper (extra05_r2WhitRadius η_fill) (9 / 20 : ℝ) p₀)).insert capBIdx
  let eMB := hSMB_fin.toFinset.equivFin
  let N_B : ℕ := hSMB_fin.toFinset.card
  let idxMB : Fin N_B → Qv.Q.S.κ := fun k => (eMB.symm k).1
  have hidxMB_inj : Function.Injective idxMB := fun a b h => eMB.symm.injective (Subtype.ext h)
  let k_self : Fin N_B := eMB ⟨capBIdx, hSMB_fin.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  have hkself_eq : idxMB k_self = capBIdx := congrArg Subtype.val (eMB.symm_apply_apply _)
  let B_surf : Fin N_B → Euc 2 → M := fun k => discCoreMap4D (W3.toV2.M_B (idxMB k)).disc
  have hB_cd : ∀ k : Fin N_B, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k) := fun k =>
    (W3.toV2.M_B (idxMB k)).disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hB_img_sub : (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ⊆
      v6StepDKMB Qv W3.toV2.M_B := by
    rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨k, v, hv, rfl⟩
    refine Set.mem_iUnion.mpr ⟨idxMB k, ⟨v, hv⟩, ?_⟩
    exact (discCoreMap4D_eq_core (W3.toV2.M_B (idxMB k)).disc ⟨v, hv⟩).symm
  -- 2. Extract the finite pairwise-disjoint family of near Stage-2 `GB` branches:
  have hGB_fin := Sub32Asm.sub32Asm_finite_near_stage2_branches Qv hLift S1 S2_r1 p₀ true
  let eGB := hGB_fin.toFinset.equivFin
  let N_GB : ℕ := hGB_fin.toFinset.card
  let idxGB : Fin N_GB → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGB.symm a).1
  have hidxGB_inj : Function.Injective idxGB := fun a b h => eGB.symm.injective (Subtype.ext h)
  let j'GB : ∀ a : Fin N_GB, Fin (S1.T (idxGB a).1).stage.toThickened.genus :=
    fun a => (idxGB a).2.cast (S1.stage1_basis_props (idxGB a).1).1.symm
  have hGB_near : ∀ a : Fin N_GB,
      ((S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier ∩
        {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty := fun a => by
    have hm := hGB_fin.mem_toFinset.mp (eGB.symm a).2
    simpa [idxGB, j'GB, R] using hm
  let stGB : ∀ a : Fin N_GB,
      SmoothModelSurfaceStage4D ((S1.T (idxGB a).1).stage.toThickened.basisB (j'GB a)) :=
    fun a => (S2_r1.GB (idxGB a).1 (j'GB a)).stage
  have hSt_eq : ∀ a : Fin N_GB, (stGB a).toThickened.thickening = (S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier :=
    fun a => (bdyV2_height1_bodyCarrier_eq (S2_r1.GB (idxGB a).1 (j'GB a))).symm
  have hSt_pw : Pairwise fun a c_a : Fin N_GB =>
      Disjoint (stGB a).toThickened.thickening (stGB c_a).toThickened.thickening := by
    intro a c_a hne
    rw [hSt_eq a, hSt_eq c_a]
    have hne_sig : (⟨(idxGB a).1, Sum.inr (j'GB a)⟩ :
        Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
        ⟨(idxGB c_a).1, Sum.inr (j'GB c_a)⟩ := by
      intro heq
      apply hne; apply hidxGB_inj
      have hl : (idxGB a).1 = (idxGB c_a).1 := (Sigma.mk.inj_iff.mp heq).1
      have h2 : (Sum.inr (j'GB a) :
          Fin (S1.T (idxGB a).1).stage.toThickened.genus ⊕ Fin (S1.T (idxGB a).1).stage.toThickened.genus) ≍
          (Sum.inr (j'GB c_a) :
          Fin (S1.T (idxGB c_a).1).stage.toThickened.genus ⊕ Fin (S1.T (idxGB c_a).1).stage.toThickened.genus) :=
        (Sigma.mk.inj_iff.mp heq).2
      refine Sigma.ext hl ?_
      have hval : (idxGB a).2.1 = (idxGB c_a).2.1 := by
        have hv : ∀ {l₁ l₂ : Qv.Q.S.κ}
            (x₁ : Fin (S1.T l₁).stage.toThickened.genus) (x₂ : Fin (S1.T l₂).stage.toThickened.genus),
            l₁ = l₂ →
            (Sum.inr x₁ : Fin (S1.T l₁).stage.toThickened.genus ⊕ Fin (S1.T l₁).stage.toThickened.genus) ≍
            (Sum.inr x₂ : Fin (S1.T l₂).stage.toThickened.genus ⊕ Fin (S1.T l₂).stage.toThickened.genus) →
            x₁.1 = x₂.1 := by
          rintro l _ x₁ x₂ rfl hh
          exact congrArg Fin.val (Sum.inr.inj (eq_of_heq hh))
        simpa [j'GB] using hv (j'GB a) (j'GB c_a) hl h2
      have hheq : ∀ {l₁ l₂ : Qv.Q.S.κ} (x₁ : Fin (S1.C l₁).g) (x₂ : Fin (S1.C l₂).g),
          l₁ = l₂ → x₁.1 = x₂.1 → x₁ ≍ x₂ := by
        rintro l _ x₁ x₂ rfl h; exact heq_of_eq (Fin.ext h)
      exact hheq (idxGB a).2 (idxGB c_a).2 hl hval
    exact S2_r1.branchBodiesDisjoint_global hne_sig
  -- 3. Closed `K_keep` = `v0Stage4Obs_noCapBdy ∪ ⋃ S1.T ∪ ⋃ GA ∪ K_GB_far`:
  let K_keep : Set M := v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j').bodyCarrier) ∪
    K_GB_far
  have hKkeep_cl : IsClosed K_keep := by
    have hS1_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
      (sub32_s1_lf Qv hLift S1 S2_r1).isClosed_iUnion fun l =>
        (S1.T l).stage.toThickened.isCompact_thickening.isClosed
    have hGA_cl : IsClosed (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
        (S2_r1.GA l j').bodyCarrier) :=
      ((sub32_s2_lf Qv hLift S1 S2_r1).subset fun l =>
        Set.iUnion_subset fun j' => Set.subset_iUnion_of_subset j' subset_union_left).isClosed_iUnion fun l =>
        isClosed_iUnion_of_finite fun j' => (S2_r1.GA l j').isCompact_bodyCarrier.isClosed
    have hGBf_cl : IsClosed K_GB_far :=
      ((sub32_s2_lf Qv hLift S1 S2_r1).subset fun l =>
        Set.iUnion_subset fun j' => by
          split_ifs
          · exact Set.empty_subset _
          · exact Set.subset_iUnion_of_subset j' subset_union_right).isClosed_iUnion fun l =>
        isClosed_iUnion_of_finite fun j' => by
          split_ifs
          · exact isClosed_empty
          · exact (S2_r1.GB l j').isCompact_bodyCarrier.isClosed
    exact (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hS1_cl).union hGA_cl).union hGBf_cl
  have hKbad_sub : K_keep ∪ (⋃ b : Fin N_GB, (stGB b).toThickened.thickening) ⊆
      v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
          (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier := by
    rintro y ((((hobs | hs1) | hga) | hgbf) | hnear)
    · exact Or.inl (Or.inl hobs)
    · exact Or.inl (Or.inr hs1)
    · rcases Set.mem_iUnion.mp hga with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inl hj''⟩⟩)
    · rcases Set.mem_iUnion.mp hgbf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
      split_ifs at hj''
      · exact hj''.elim
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inr hj''⟩⟩)
    · rcases Set.mem_iUnion.mp hnear with ⟨b, hb⟩; rw [hSt_eq b] at hb
      exact Or.inr (Set.mem_iUnion.mpr ⟨(idxGB b).1, Set.mem_iUnion.mpr ⟨j'GB b, Or.inr hb⟩⟩)
  -- 4. Call the master generic one-pass corridor push-down engine (`BdyV2_06B2`)!
  obtain ⟨f_core, hf_cont, hf_bdry, hf_disj, hf_shell, hf_vert⟩ :=
    bdyV2_stage_family_onePass_corridor_pushdown P.continuous_r
      (η_r2W := extra05_r2WhitRadius η_fill) (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
      (by norm_num) (by norm_num) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      (p₀ := p₀) hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      (fun y hy => (hΦ_shell y hy).trans (by linarith))
      (φ_F := φ_F) hδs0 hδs_lt (B_surf := B_surf) k_self hB_cd
      (fun s t hs ht => by rw [hΦ_sheetF s t hs ht]; dsimp only [B_surf]; rw [hkself_eq])
      (fun k v hv s t hs ht hEq => by
        have hEq' : (W3.toV2.M_B (idxMB k)).disc.core ⟨v, hv⟩ =
            Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) := by
          rw [← discCoreMap4D_eq_core]; exact hEq
        obtain ⟨hk, hv_eq⟩ := hF_strip_clean (idxMB k) ⟨v, hv⟩ s t hs ht hEq'
        exact ⟨hidxMB_inj (hk.trans hkself_eq.symm), hv_eq⟩)
      (fun k v hv s hs hEq => hG_arc_off_B (idxMB k) ⟨v, hv⟩ s hs (by
        rw [← discCoreMap4D_eq_core]; exact hEq))
      stGB hSt_pw hKkeep_cl (bdyV2_v6StepDKbB_isClosed Qv)
      (fun a y hy => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨(idxGB a).1, (S2_r1.seamB (idxGB a).1 (j'GB a) ▸ hy).2⟩))))
      (fun a => by
        rw [hSt_eq a, Set.disjoint_left]
        rintro y ⟨hyG, hynB⟩ (((hobs | hs1) | hga) | hgbf)
        · exact Set.disjoint_left.mp (sub32_GB_avoid_v0Obs_noCapBdy Qv hLift S1 S2_r1 W3.toV2 _ _) hyG hobs
        · rcases Set.mem_iUnion.mp hs1 with ⟨m, hm⟩
          by_cases hml : m = (idxGB a).1
          · subst hml; exact hynB (S2_r1.seamB _ (j'GB a) ▸ ⟨hyG, hm⟩)
          · exact Set.disjoint_left.mp
              (S2_r1.branchBodyDisjointForeignStage1 (idxGB a).1 m (Ne.symm hml) (Sum.inr (j'GB a))) hyG hm
        · rcases Set.mem_iUnion.mp hga with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          have hne_s : (⟨(idxGB a).1, Sum.inr (j'GB a)⟩ :
              Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
              ⟨m, Sum.inl j''⟩ := by
            intro h; injection h with h1 h2; subst h1; exact Sum.inr_ne_inl (eq_of_heq h2)
          exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hj''
        · rcases Set.mem_iUnion.mp hgbf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          split_ifs at hj'' with hN
          · exact hj''.elim
          · have hne_s : (⟨(idxGB a).1, Sum.inr (j'GB a)⟩ :
                Σ l, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) ≠
                ⟨m, Sum.inr j''⟩ := by
              intro h; injection h with h1 h2; subst h1
              have hj_eq : j'GB a = j'' := Sum.inr.inj (eq_of_heq h2)
              rw [← hj_eq] at hN; exact hN (hGB_near a)
            exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hj'')
      (fun a => by rw [hSt_eq a]; exact (W3.openBody_clear_v6KbB (idxGB a).1 (j'GB a)).2)
      (fun a => by
        rw [hSt_eq a]
        exact (Sub32Asm.sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2
          (idxGB a).1 (j'GB a) true).2.mono_right hB_img_sub)
      (fun a y hy => by
        rw [hSt_eq a] at hy
        rcases hGB_near a with ⟨y₁, hy₁B, hy₁Sh⟩
        have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
          Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen (idxGB a).1 (j'GB a) true
          (by simpa using hy₁B) hy₁Sh
        exact (h920.1 y (by simpa using hy)).trans (by linarith))
      (hΦ_disj_obs.mono_right fun y hy => by
        rcases hy with ((((hobs | hs1) | hga) | hgbf) | hbB)
        · exact Or.inr (Or.inl (Or.inl hobs))
        · exact Or.inr (Or.inl (Or.inr hs1))
        · rcases Set.mem_iUnion.mp hga with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j'', hj''⟩)⟩))
        · rcases Set.mem_iUnion.mp hgbf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          split_ifs at hj''
          · exact hj''.elim
          · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j'', hj''⟩)⟩))
        · rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
          exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩))))
      (fun a => by
        rw [hSt_eq a]
        exact hΦ_disj_obs.mono_right fun y hy =>
          Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idxGB a).1, Or.inr (Set.mem_iUnion.mpr ⟨j'GB a, hy⟩)⟩)))
      hf₂_cont hf₂_bdry
      (hf₂_disj.mono_right fun y hy => by
        rcases hy with ((((hobs | hs1) | hga) | hgbf) | hbB)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
        · exact Or.inl (Or.inl (Or.inr hs1))
        · exact Or.inl (Or.inr hga)
        · exact Or.inr hgbf
        · exact Or.inl (Or.inl (Or.inl (Or.inr hbB))))
      hf₂_shell
      (fun a u₀ hu₀ hret => by
        obtain ⟨rm, hrm0, hC⟩ := (sub32_nearGB_corridor_data Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hGB_near a)).1 u₀ hu₀ hret
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKbad_sub,
            fun y hy => hsh hy, hMB.mono_right hB_img_sub, hbB, harc⟩⟩)
      (fun a j₂ θ₀ φ₀ hQ => by
        obtain ⟨rm, hrm0, hC⟩ := (sub32_nearGB_corridor_data Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hGB_near a)).2.2 j₂ θ₀ φ₀ hQ
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKbad_sub,
            fun y hy => hsh hy, hMB.mono_right hB_img_sub, hbB, harc⟩⟩)
  -- 5. Assemble final obstacle clearance & literal `03D2D` vertical corridor!
  refine ⟨f_core, hf_cont, hf_bdry, hf_shell, hf_disj.mono_right ?_, fun p hp hpMB τ hτ => ?_⟩
  · rintro y ((hobs | hs1) | hs2)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hobs)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hs1)))
    · rcases Set.mem_iUnion.mp hs2 with ⟨l, hga | hgb⟩
      · rcases Set.mem_iUnion.mp hga with ⟨j', hj'⟩
        exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', hj'⟩⟩)))
      · rcases Set.mem_iUnion.mp hgb with ⟨j', hj'⟩
        by_cases hN : ((S2_r1.GB l j').bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
        · right
          let j0 : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
          have hcast : j0.cast (S1.stage1_basis_props l).1.symm = j' := Fin.ext rfl
          have hm_mem : (⟨l, j0⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ hGB_fin.toFinset := by
            rw [Set.Finite.mem_toFinset]
            change ((if true = true then (S2_r1.GB l (j0.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier
              else (S2_r1.GA l (j0.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier) ∩
              {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
            simp only [↓reduceIte]; rw [hcast]
            exact hN
          let a : Fin N_GB := eGB ⟨⟨l, j0⟩, hm_mem⟩
          refine Set.mem_iUnion.mpr ⟨a, ?_⟩
          rw [hSt_eq a]
          have ha_eq : idxGB a = ⟨l, j0⟩ := congrArg Subtype.val (eGB.symm_apply_apply _)
          have hB_eq : (S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
            have h1 := congrArg (fun x : Σ m : Qv.Q.S.κ, Fin (S1.C m).g =>
              (S2_r1.GB x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier) ha_eq
            exact h1.trans (congrArg (fun x => (S2_r1.GB l x).bodyCarrier) hcast)
          rw [hB_eq]; exact hj'
        · left; right
          refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', ?_⟩⟩
          change y ∈ if ((S2_r1.GB l j').bodyCarrier ∩
              {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
            then ∅ else (S2_r1.GB l j').bodyCarrier
          rw [ite_eq_right hN]; exact hj'
  · rcases Set.mem_iUnion.mp hpMB with ⟨m, v, hv_eq⟩
    have hm_in : m ∈ hSMB_fin.toFinset :=
      hSMB_fin.mem_toFinset.mpr (Or.inr ⟨f_core p, ⟨v, hv_eq⟩, (hf_shell p hp).le⟩)
    let k : Fin N_B := eMB ⟨m, hm_in⟩
    have hk_eq : idxMB k = m := congrArg Subtype.val (eMB.symm_apply_apply _)
    have hmem_near : f_core p ∈ ⋃ k' : Fin N_B, B_surf k' '' Metric.closedBall (0 : Euc 2) 1 := by
      refine Set.mem_iUnion.mpr ⟨k, v.1, v.2, ?_⟩
      dsimp only [B_surf]; rw [hk_eq, discCoreMap4D_eq_core]; exact hv_eq
    exact hf_vert p hp hmem_near τ hτ

end Pass2BGBClose

/-! ## Section 2: Unconditional Closure of `Sub32Piece3B`, `Sub32Piece3`, `Sub3.2_V3` & `F3-Sub3` (`ownProbe`-V3) -/

section FullSub3Closures

/-- **UNCONDITIONAL CLOSURE OF `Sub32V2_04A.Sub32Piece3B_Pass2BGBClear`**! -/
theorem bdyV2_sub32Piece3B_pass2BGBClear_uncond : Sub32Piece3B_Pass2BGBClear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj_obs hΦ_shell
    k_self φ_F hφF_cd hφF_inv δ_strip hδs0 hδs_lt hφF_ball hΦ_sheetF hF_strip_clean hG_arc_off_B
    _ R K_GB_far f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  exact bdyV2_pass2B_GB_onePass_uncond η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ k_self hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_obs hΦ_shell
    φ_F hφF_cd hφF_inv hδs0 hδs_lt hφF_ball hΦ_sheetF
    (fun k v s t hs ht hEq => hF_strip_clean k v.1 v.2 s t hs ht (by rwa [discCoreMap4D_eq_core]))
    (fun k v s hs hEq => hG_arc_off_B k v.1 v.2 s hs (by rwa [discCoreMap4D_eq_core]))
    hf₂_cont hf₂_bdry hf₂_disj hf₂_shell

/-- **UNCONDITIONAL CLOSURE OF ALL OF PASS 2 (`Sub32Piece3_Pass2Stage2Clear`, `GA + GB`)**! -/
theorem bdyV2_sub32Piece3_pass2Stage2Clear_uncond : Sub32Piece3_Pass2Stage2Clear :=
  sub32_pass2_of_pass2B_GB bdyV2_sub32Piece3B_pass2BGBClear_uncond

/-- **UNCONDITIONAL (`k = 0`) CLOSURE OF `Sub3.2_V3` (`ownProbe`-Explicit)**! -/
theorem bdyV2_sub32V3_withOwnProbe_uncond :
    Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  Sub32Asm.sub32V3_withOwnProbe_of_P4 bdyV2_pass2B_GB_onePass_uncond

/-- **UNCONDITIONAL (`k = 0`) CLOSURE OF ALL OF `F3-Sub3` (`ownProbe`-Explicit)**! -/
theorem bdyV2_f3_sub3_v3_withOwnProbe_uncond :
    Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  Sub32Asm.f3_sub3_v3_withOwnProbe_of_P4 bdyV2_pass2B_GB_onePass_uncond

/-- **Strict `V0_03B` `Sub3.2` Assembly Reduced to `k = 1` (`P₁` ONLY)**! -/
theorem bdyV2_sub32V3_of_P1_only
    (hP1 : Sub32Piece1_OwnBaseProbeClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_P1_P3B hP1 bdyV2_sub32Piece3B_pass2BGBClear_uncond

/-- **Strict `V0_03B` `F3-Sub3` Assembly Reduced to `k = 1` (`P₁` ONLY)**! -/
theorem bdyV2_sub3V3_of_P1_only
    (hP1 : Sub32Piece1_OwnBaseProbeClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub3V3_of_P1_P3B hP1 bdyV2_sub32Piece3B_pass2BGBClear_uncond

end FullSub3Closures

#print axioms bdyV2_pass2B_GB_onePass_uncond
#print axioms bdyV2_sub32Piece3B_pass2BGBClear_uncond
#print axioms bdyV2_sub32Piece3_pass2Stage2Clear_uncond
#print axioms bdyV2_sub32V3_withOwnProbe_uncond
#print axioms bdyV2_f3_sub3_v3_withOwnProbe_uncond
#print axioms bdyV2_sub32V3_of_P1_only
#print axioms bdyV2_sub3V3_of_P1_only

end Poincare4DModern.Core
