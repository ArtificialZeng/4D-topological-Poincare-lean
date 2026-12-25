import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B1B_FamilyOnePassCorridor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module S32C_07B2: Unconditional Closure of `P₄`, `Sub3.2`, & `F3-Sub3`!
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D`)

Instantiates our one-pass simultaneous vertical-corridor engine (`S32C_07B1A` + `S32C_07B1B`) with
compiled `BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str` + `Sub32Asm_03`'s Stage-2 helpers to:
1. **`s32c_P4_pass2BGBOnePassClear_uncond`**:
   Unconditionally closes `Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear` (Pass-2B simultaneous `GB` clear)!
2. **`s32c_sub32V3_withOwnProbe_uncond`**:
   Unconditionally closes Frontier #3 **`Sub3.2`** (`Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`)!
3. **`s32c_f3_sub3_v3_withOwnProbe_uncond`**:
   Unconditionally closes ALL of Frontier #3 **`F3-Sub3`**
   (`Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`)!
4. **`s32c_sub32V3_of_P1`** & **`s32c_f3_sub3_v3_of_P1`**:
   Strict pre-`V0_03C` `V0BdyV2Sub32FinWhitneyV3` / `V0Sub3_Round2ExactCoreUpdateExt` reductions
   with `k = 1` (`P₁` own-base probe only)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom Sub32Asm
open scoped Manifold ContDiff InnerProductSpace Classical

section ClosePass2BAndF3Sub3

set_option maxHeartbeats 1200000 in
/-- **Unconditional Closure of `P₄` (`s32c_P4_pass2BGBOnePassClear_uncond`)**:
Discharges `Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear` in ONE simultaneous vertical-corridor pass
via `s32c_collar_isolate_KMB` + `s32c_stage_family_onePass_corridor_pushdown` +
`BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str`! -/
theorem s32c_P4_pass2BGBOnePassClear_uncond : Sub32AsmP4_Pass2BGBOnePassClear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ capBIdx ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
    φ_F _ _ δ_strip hδs0 hδs_lt _ hΦ_sheetF hF_strip_clean hG_arc_off_B
    R K_GB_far f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  classical
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j', hB⟩)
  -- Enumerate all finitely many near `GB` branches `idx : Fin N_GB → Σ l, Fin (S1.C l).g`:
  let GB_near_set : Set (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) :=
    {x | ((S2_r1.GB x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty}
  have hGB_fin : GB_near_set.Finite :=
    sub32Asm_finite_near_stage2_branches Qv hLift S1 S2_r1 p₀ true
  let GB_fin : Finset (Σ l : Qv.Q.S.κ, Fin (S1.C l).g) := hGB_fin.toFinset
  let eGB : Fin GB_fin.card ≃ GB_fin := GB_fin.equivFin.symm
  let idx : Fin GB_fin.card → Σ l : Qv.Q.S.κ, Fin (S1.C l).g := fun a => (eGB a).1
  have hIdx_inj : Function.Injective idx := fun a b h => eGB.injective (Subtype.ext h)
  have hIdx_near : ∀ a : Fin GB_fin.card, idx a ∈ GB_near_set := fun a =>
    hGB_fin.mem_toFinset.mp (eGB a).2
  let jIdx (a : Fin GB_fin.card) : Fin (S1.T (idx a).1).stage.toThickened.genus :=
    (idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm
  let st : ∀ a : Fin GB_fin.card, SmoothModelSurfaceStage4D
      ((S1.T (idx a).1).stage.toThickened.basisB (jIdx a)) :=
    fun a => (S2_r1.GB (idx a).1 (jIdx a)).stage
  have hSt_eq_body : ∀ a : Fin GB_fin.card,
      (st a).toThickened.thickening = (S2_r1.GB (idx a).1 (jIdx a)).bodyCarrier := fun a =>
    (bdyV2_height1_bodyCarrier_eq (S2_r1.GB (idx a).1 (jIdx a))).symm
  -- Shell bounds for every near `GB` branch, its parent `S1.T l`, and its second sphere `S'.sphere l`:
  have hNearShell : ∀ a : Fin GB_fin.card,
      (∀ y ∈ (S2_r1.GB (idx a).1 (jIdx a)).bodyCarrier, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ y ∈ (S1.T (idx a).1).stage.toThickened.thickening, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
      (∀ y ∈ Set.range (S'.sphere (idx a).1).core, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) := fun a => by
    obtain ⟨y₁, hy₁_GB, hy₁_sh⟩ := hIdx_near a
    obtain ⟨hGB_24, hS1_241, hSph_37⟩ := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
      Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen (idx a).1 (jIdx a) true hy₁_GB hy₁_sh
    exact ⟨fun y hy => (hGB_24 y hy).trans (by dsimp only [R]; linarith),
      fun y hy => (hS1_241 y hy).trans (by dsimp only [R]; linarith),
      fun y hy => (hSph_37 y hy).trans (by dsimp only [R]; linarith)⟩
  -- Closed sets `K_keep`, `K_bB`, `K_MB`:
  let K_GA_all : Set M := ⋃ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j).bodyCarrier
  have hKGA_cl : IsClosed K_GA_all :=
    (hS2_lf.subset fun l => Set.iUnion_mono fun j => Set.subset_union_left).isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun j => (bdyV2_height1_bodyCarrier_isCompact _).isClosed
  have hKGBfar_cl : IsClosed K_GB_far := by
    refine (hS2_lf.subset fun l => ?_).isClosed_iUnion fun l => isClosed_iUnion_of_finite fun j => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
      split_ifs at hj; · exact hj.elim
      exact Set.mem_iUnion.mpr ⟨j, Or.inr hj⟩
    · split_ifs; · exact isClosed_empty
      exact (bdyV2_height1_bodyCarrier_isCompact _).isClosed
  have hKS1_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
    hS1_lf.isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
  let K_keep : Set M :=
    v0Stage4Obs_noCapBdy Qv ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪ K_GA_all ∪ K_GB_far
  have hKkeep_cl : IsClosed K_keep :=
    (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKS1_cl).union hKGA_cl).union hKGBfar_cl
  have hKbB_cl : IsClosed (v6StepDKbB Qv) := s32c_v6StepDKbB_isClosed Qv
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  have hMB_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (W3.toV2.M_B k).disc.framing := by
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
  have hMB_core_lf : LocallyFinite fun k : Qv.Q.S.κ => Set.range (W3.toV2.M_B k).disc.core :=
    hMB_lf.subset fun k => (W3.toV2.M_B k).disc.range_core_subset
  have hKMB_cl : IsClosed (v6StepDKMB Qv W3.toV2.M_B) :=
    hMB_core_lf.isClosed_iUnion fun k => (isCompact_range (W3.toV2.M_B k).disc.core.continuous).isClosed
  -- Collar isolation for `v6StepDKMB Qv W3.toV2.M_B`:
  obtain ⟨ρ_MB, hρMB0, hρMB_rc, _, _, hIso_MB, hCol_clear_MB, hOuter_clear_MB⟩ :=
    s32c_collar_isolate_KMB Qv W3.toV2.M_B hMB_lf capBIdx hρc0 hρc1 hΦ_sm hΦ_inj
      φ_F hδs0 hδs_lt hΦ_sheetF hF_strip_clean hG_arc_off_B
  -- Finite cover of `v6StepDKMB Qv W3.toV2.M_B ∩ {y | dist (r p₀) (r y) < (9/20) * R}` by `discCoreMap4D (M_B k).disc`:
  have hMB_near_fin : {k : Qv.Q.S.κ |
      (Set.range (W3.toV2.M_B k).disc.core ∩
        {y : M | dist (r p₀) (r y) ≤ (9 / 20 : ℝ) * R}).Nonempty}.Finite :=
    hMB_core_lf.finite_nonempty_inter_compact
      (v6attack_isCompact_closedShell hr_proper (extra05_r2WhitRadius η_fill) (9 / 20 : ℝ) p₀)
  let MB_fin : Finset Qv.Q.S.κ := hMB_near_fin.toFinset
  let eMB : Fin MB_fin.card ≃ MB_fin := MB_fin.equivFin.symm
  let B_dom : Fin MB_fin.card → Set (Euc 2) := fun _ => Set.univ
  let B_map : Fin MB_fin.card → Euc 2 → M := fun k => discCoreMap4D (W3.toV2.M_B (eMB k).1).disc
  -- Stage-2 `GB` vertical-corridor cap bundles via compiled `BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str`!
  have hGB_cor_all : ∀ a : Fin GB_fin.card,
      (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
        (∀ j₂ : Fin (st a).toThickened.genus,
          punctureRadius (st a).toThickened.genus < ‖u₀ - punctureCenter (st a).toThickened.genus j₂‖) →
        ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
          ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
            0 < δ_arc ∧
            (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
            (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
            Disjoint (Set.range H_all ∪ Set.range D_outer) (K_keep ∪ ⋃ a' : Fin GB_fin.card, (st a').toThickened.thickening) ∧
            (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
            Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
            Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
            (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)) ∧
      (∀ (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
        ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
          ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
            0 < δ_arc ∧
            (∀ z : BoundaryS1, H_all (0, z) =
              (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
            (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
            Disjoint (Set.range H_all ∪ Set.range D_outer) (K_keep ∪ ⋃ a' : Fin GB_fin.card, (st a').toThickened.thickening) ∧
            (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < (9 / 20 : ℝ) * R) ∧
            Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
            Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
            (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)) := fun a => by
    let l := (idx a).1
    let K_forS1 : Set M := ⋃ m : {m : Qv.Q.S.κ // m ≠ l}, (S1.T m.1).stage.toThickened.thickening
    have hKforS1_cl : IsClosed K_forS1 :=
      (hS1_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
        (S1.T m.1).stage.toThickened.isCompact_thickening.isClosed
    let K_ext : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_forS1
    have hKext_cl : IsClosed K_ext := (v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKforS1_cl
    let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * R}
    have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
    have hCor_raw := bdyV2_stage2_GB_all_corridor_data_str Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt
      S2_r1 (sub32Asm_witnessV3_to_sphereRadius W3) S'.toV0SecondSphereFamilyGen hCapClear hS2_lf l (idx a).2
      hKext_cl hUsh_open
      (Disjoint.union_right (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).1
        (Set.disjoint_iUnion_right.mpr fun m => (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).2 m.1 m.2))
      (fun y hy => (hNearShell a).2.2 y hy)
      (fun u hu hret v hmem => by
        rcases hmem with hObs | hFor
        · exact sub32Asm_stage1_base_avoid_obs_noOwn Qv hLift S1 S2_r1 W3.toV2 l hu hret v hObs
        · rcases Set.mem_iUnion.mp hFor with ⟨⟨m, hml⟩, hm⟩
          have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]
            exact Or.inl ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
              ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun k => (hret k).le, rfl⟩, rfl⟩
          exact (Set.disjoint_left.mp (S1.stage1_pw hml.symm) hy_S1 hm).elim)
      (Disjoint.union_right (sub32Asm_stage1_torus_avoid_obs Qv hLift S1 hTorNS l (idx a).2)
        (Set.disjoint_iUnion_right.mpr fun m => (S1.stage1_pw m.2.symm).mono_left fun y hy => by
          change y ∈ (S1.T l).stage.toThickened.thickening
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨(idx a).2, hy⟩)))
      (fun y hy => (hNearShell a).2.1 y hy)
      (Disjoint.union_right (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 l (jIdx a) true).1
        (Set.disjoint_iUnion_right.mpr fun m => S2_r1.branchBodyDisjointForeignStage1 l m.1 m.2.symm (Sum.inr (jIdx a))))
      (fun y hy => (hNearShell a).1 y hy)
    rw [sub32Asm_witnessV3_to_sphereRadius_M_B] at hCor_raw
    have hBad_sub : K_keep ∪ ⋃ a' : Fin GB_fin.card, (st a').toThickened.thickening ⊆
        K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
          ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
            (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier := by
      rintro y ((((hObs | hS1) | hGA) | hGBfar) | hGBnear)
      · exact Or.inl (Or.inl (Or.inl hObs))
      · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
        by_cases hml : m = l
        · rw [hml] at hm; exact Or.inl (Or.inr hm)
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, hm⟩)))
      · rcases Set.mem_iUnion.mp hGA with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inl hj''⟩⟩)
      · rcases Set.mem_iUnion.mp hGBfar with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
        split_ifs at hj''; · exact hj''.elim
        exact Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inr hj''⟩⟩)
      · rcases Set.mem_iUnion.mp hGBnear with ⟨a', ha'⟩
        rw [hSt_eq_body a'] at ha'
        exact Or.inr (Set.mem_iUnion.mpr ⟨(idx a').1, Set.mem_iUnion.mpr ⟨jIdx a', Or.inr ha'⟩⟩)
    refine ⟨fun u₀ hu1 hret => ?_, fun j₂ θ₀ φ₀ hq => ?_⟩
    · obtain ⟨r_max, hrm0, hH⟩ := hCor_raw.1 u₀ hu1 hret
      refine ⟨r_max, hrm0, fun r₀ hr0 hrle => ?_⟩
      obtain ⟨H_all, D_out, θ₀, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ := hH r₀ hr0 hrle
      exact ⟨H_all, D_out, θ₀, δ_arc, hδa0, hH0, hH1, hHD_av.mono_right hBad_sub, hHD_sh, hH_noMB, hD_nobB, hArc⟩
    · obtain ⟨r_max, hrm0, hH⟩ := hCor_raw.2.2 j₂ θ₀ φ₀ hq
      refine ⟨r_max, hrm0, fun r₀ hr0 hrle => ?_⟩
      obtain ⟨H_all, D_out, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av, hHD_sh, hH_noMB, hD_nobB, hArc⟩ := hH r₀ hr0 hrle
      exact ⟨H_all, D_out, θ_c, δ_arc, hδa0, hH0, hH1, hHD_av.mono_right hBad_sub, hHD_sh, hH_noMB, hD_nobB, hArc⟩
  -- Invoke `s32c_stage_family_onePass_corridor_pushdown` ONCE!
  obtain ⟨f_core, hfc_cont, hfc_bdry, hfc_shell, hfc_disj, hfc_vert⟩ :=
    s32c_stage_family_onePass_corridor_pushdown P.continuous_r
      (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) ≤ 1 / 12)
      s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      hρc0 hρc1 hρMB0 (hρMB_rc.trans (half_le_self hρc0.le))
      hΦ_sm hΦ_inj hΦ_bij (fun y hy => (hΦ_shell y hy).trans (by change (1 / 10 : ℝ) * R < (9 / 20 : ℝ) * R; linarith))
      hKkeep_cl hKbB_cl hKMB_cl
      (fun z hz hMB => by
        obtain ⟨s, t, _, _, hEq⟩ := hIso_MB z hz hMB
        exact ⟨s, by simp [hEq, parabSheetF], by simp [hEq, parabSheetF]⟩)
      hCol_clear_MB hOuter_clear_MB
      (B_dom := B_dom) (B_map := B_map)
      (fun _ => isOpen_univ)
      (fun _ => Set.subset_univ _)
      (fun k => ((W3.toV2.M_B (eMB k).1).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
      (fun y hyMB hySh => by
        rcases Set.mem_iUnion.mp hyMB with ⟨k, v, hv⟩
        have hk_mem : k ∈ MB_fin := hMB_near_fin.mem_toFinset.mpr ⟨y, ⟨v, hv⟩, hySh.le⟩
        let ki : Fin MB_fin.card := eMB.symm ⟨k, hk_mem⟩
        have hki : (eMB ki).1 = k := congrArg Subtype.val (eMB.apply_symm_apply ⟨k, hk_mem⟩)
        refine ⟨ki, v.1, v.2, ?_⟩
        dsimp only [B_map]; rw [hki, discCoreMap4D_eq_core]; exact hv.symm)
      st
      (fun a₁ a₂ hne => by
        dsimp only; rw [hSt_eq_body a₁, hSt_eq_body a₂]
        have hne' : (⟨(idx a₁).1, Sum.inr (jIdx a₁)⟩ : Σ m, Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus) ≠
            ⟨(idx a₂).1, Sum.inr (jIdx a₂)⟩ := by
          intro hEq
          have h1 : (idx a₁).1 = (idx a₂).1 := (Sigma.mk.inj_iff.mp hEq).1
          have hval : (jIdx a₁).val = (jIdx a₂).val :=
            congrArg (fun p : Σ m, Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus =>
              match p.2 with | Sum.inl k => k.val | Sum.inr k => k.val) hEq
          have h2 : idx a₁ = idx a₂ := by
            cases ha1 : idx a₁ with | mk l₁ j₁ =>
            cases ha2 : idx a₂ with | mk l₂ j₂ =>
            rw [ha1, ha2] at h1; dsimp only at h1; subst h1
            congr 1; apply Fin.ext
            have hv' : (idx a₁).2.val = (idx a₂).2.val := by simpa [jIdx] using hval
            rw [ha1, ha2] at hv'; exact hv'
          exact hne (hIdx_inj h2)
        exact S2_r1.branchBodiesDisjoint_global hne')
      (fun a y hy => (hNearShell a).1 y (hSt_eq_body a ▸ hy))
      (fun a => by
        rw [hSt_eq_body a]
        exact (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 (idx a).1 (jIdx a) true).2)
      (fun a => by
        rintro y hy
        have hsub : Set.range ((S1.T (idx a).1).stage.toThickened.basisB (jIdx a)).map ⊆
            (S1.T (idx a).1).stage.toThickened.thickening := by
          rw [← S2_r1.seamB (idx a).1 (jIdx a)]; exact Set.inter_subset_right
        exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨(idx a).1, hsub hy⟩))))
      (fun a => by
        rw [hSt_eq_body a, Set.disjoint_left]
        rintro y ⟨hyGB, hnotB⟩ ((((hObs | hS1) | hGA) | hGBfar) | hbB)
        · exact Set.disjoint_left.mp (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 (idx a).1 (jIdx a) true).1 hyGB hObs
        · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
          by_cases hml : m = (idx a).1
          · rw [hml] at hm
            have hsm : y ∈ (S2_r1.GB (idx a).1 (jIdx a)).bodyCarrier ∩ (S1.T (idx a).1).stage.toThickened.thickening := ⟨hyGB, hm⟩
            rw [S2_r1.seamB (idx a).1 (jIdx a)] at hsm; exact hnotB hsm
          · exact Set.disjoint_left.mp (S2_r1.branchBodyDisjointForeignStage1 (idx a).1 m (Ne.symm hml) (Sum.inr (jIdx a))) hyGB hm
        · rcases Set.mem_iUnion.mp hGA with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          have hne : (⟨(idx a).1, Sum.inr (jIdx a)⟩ : Σ m, Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus) ≠
              ⟨m, Sum.inl j''⟩ := fun h => by
            have h1 : (idx a).1 = m := congrArg Sigma.fst h; subst h1
            exact Sum.inr_ne_inl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
          exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne) hyGB hj''
        · rcases Set.mem_iUnion.mp hGBfar with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          split_ifs at hj'' with hne_near; · exact hj''.elim
          have hne : (⟨(idx a).1, Sum.inr (jIdx a)⟩ : Σ m, Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus) ≠
              ⟨m, Sum.inr j''⟩ := fun h => by
            have h1 : (idx a).1 = m := congrArg Sigma.fst h; subst h1
            have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
            injection h2 with hj_eq; rw [← hj_eq] at hne_near
            exact hne_near (hIdx_near a)
          exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne) hyGB hj''
        · rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
          exact Set.disjoint_left.mp (W3.hGB_openBody_clear_bB (idx a).1 (jIdx a) m) ⟨hyGB, hnotB⟩ hm)
      (hΦ_disj.mono_right (by
        rintro y ((((hObs | hS1) | hGA) | hGBfar) | hbB)
        · exact Or.inr (Or.inl (Or.inl hObs))
        · exact Or.inr (Or.inl (Or.inr hS1))
        · rcases Set.mem_iUnion.mp hGA with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inl (Set.mem_iUnion.mpr ⟨j'', hj''⟩)⟩))
        · rcases Set.mem_iUnion.mp hGBfar with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨j'', hj''⟩
          split_ifs at hj''; · exact hj''.elim
          exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr (Set.mem_iUnion.mpr ⟨j'', hj''⟩)⟩))
        · rcases Set.mem_iUnion.mp hbB with ⟨m, hm⟩
          exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))))
      (fun a => hΦ_disj.mono_right fun y hy => by
        rw [hSt_eq_body a] at hy
        exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨(idx a).1, Or.inr (Set.mem_iUnion.mpr ⟨jIdx a, hy⟩)⟩)))
      hf₂_cont hf₂_bdry
      (hf₂_disj.mono_right (by
        rintro y ((((hObs | hS1) | hGA) | hGBfar) | hbB)
        · exact Or.inl (Or.inl (Or.inl (Or.inl hObs)))
        · exact Or.inl (Or.inl (Or.inr hS1))
        · exact Or.inl (Or.inr hGA)
        · exact Or.inr hGBfar
        · exact Or.inl (Or.inl (Or.inl (Or.inr hbB)))))
      hf₂_shell (fun a => (hGB_cor_all a).1) (fun a => (hGB_cor_all a).2)
  refine ⟨f_core, hfc_cont, hfc_bdry, hfc_shell, hfc_disj.mono_right ?_, hfc_vert⟩
  rintro y ((hObs | hS1) | hS2)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hObs)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hS1)))
  · rcases Set.mem_iUnion.mp hS2 with ⟨l, hGA | hGB⟩
    · rcases Set.mem_iUnion.mp hGA with ⟨j', hj'⟩
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', hj'⟩⟩)))
    · rcases Set.mem_iUnion.mp hGB with ⟨j', hj'⟩
      by_cases hnear : ((S2_r1.GB l j').bodyCarrier ∩ {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
      · let j : Fin (S1.C l).g := j'.cast (S1.stage1_basis_props l).1
        have hj_eq : j.cast (S1.stage1_basis_props l).1.symm = j' := Fin.ext rfl
        have hmem_set : (⟨l, j⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ GB_near_set := by
          show ((S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩ _).Nonempty
          rw [hj_eq]; exact hnear
        let a : Fin GB_fin.card := eGB.symm ⟨⟨l, j⟩, hGB_fin.mem_toFinset.mpr hmem_set⟩
        have ha_eq : idx a = ⟨l, j⟩ := by dsimp only [idx, a]; simp
        right; refine Set.mem_iUnion.mpr ⟨a, ?_⟩
        rw [hSt_eq_body a]
        have : (S2_r1.GB (idx a).1 (jIdx a)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
          dsimp only [jIdx]
          cases h : idx a with | mk la ja =>
          rw [h] at ha_eq
          have h1 : la = l := congrArg Sigma.fst ha_eq; subst h1
          have h2 : ja = j := eq_of_heq (Sigma.mk.inj_iff.mp ha_eq).2; subst h2
          rw [hj_eq]
        rw [this]; exact hj'
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', by simpa [hnear] using hj'⟩⟩))

/-- **UNCONDITIONAL CLOSURE OF FRONTIER #3 `Sub3.2` (`s32c_sub32V3_withOwnProbe_uncond`)**!
Combines compiled `Sub32Asm_03.sub32V3_withOwnProbe_of_P4` with `s32c_P4_pass2BGBOnePassClear_uncond`! -/
theorem s32c_sub32V3_withOwnProbe_uncond :
    Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  sub32V3_withOwnProbe_of_P4 s32c_P4_pass2BGBOnePassClear_uncond

/-- **UNCONDITIONAL CLOSURE OF ALL OF FRONTIER #3 `F3-Sub3` (`s32c_f3_sub3_v3_withOwnProbe_uncond`)**!
Combines compiled `Sub32Asm_03.f3_sub3_v3_withOwnProbe_of_P4` with `s32c_P4_pass2BGBOnePassClear_uncond`! -/
theorem s32c_f3_sub3_v3_withOwnProbe_uncond :
    Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_withOwnProbe_of_P4 s32c_P4_pass2BGBOnePassClear_uncond

/-- **Strict `V0_03B` `Sub3.2` Reduction (`k = 1`: ONLY `P₁` own-base probe)**! -/
theorem s32c_sub32V3_of_P1 (hP1 : Sub32AsmP1_OwnBaseProbeClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_P1_P4 hP1 s32c_P4_pass2BGBOnePassClear_uncond

/-- **Strict `V0_03B` `F3-Sub3` Reduction (`k = 1`: ONLY `P₁` own-base probe)**! -/
theorem s32c_f3_sub3_v3_of_P1 (hP1 : Sub32AsmP1_OwnBaseProbeClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_of_P1_P4 hP1 s32c_P4_pass2BGBOnePassClear_uncond

/-- **UNCONDITIONAL `V0_03C` `Sub3.2` CLOSURE (`s32c_sub32V3Own_uncond`)**:
Discharges literal `V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred` unconditionally! -/
theorem s32c_sub32V3Own_uncond :
    V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    s32c_sub32V3_withOwnProbe_uncond η_fill Qv hLift hFull S1 hTorNS hKind hExt ⟨ownProbe, hS1_own⟩ S2_r1 W3 S' hCapClear

/-- **UNCONDITIONAL `V0_03C` FULL `F3-Sub3` CLOSURE (`s32c_sub3V3_uncond`)**:
Discharges literal `V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` unconditionally! -/
theorem s32c_sub3V3_uncond :
    V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub3V3_extraFull_of_finWhitneySub32V3Own s32c_sub32V3Own_uncond

/-- **2-Leaf `hP1A_v3` Reduction (`s32c_hP1A_v3_of_2_sub2_leaves_extraFull`)**:
Plugs unconditionally closed `Sub1`, `Sub2.1..2.3`, **ALL of `Sub3` (`Sub3.1 + Sub3.2 + Sub3.3 + Sub3.4`)**,
and `Sub4..6` directly into untouched frozen `Poincare4DModern.Core.hP1A_v3`, leaving ONLY the two `Sub2` leaves
`V0Sub2_4_Round1CapSeparation_V3` and `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem s32c_hP1A_v3_of_2_sub2_leaves_extraFull
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_3_v3_leaves_extraFull h24 h25 s32c_sub32V3Own_uncond

end ClosePass2BAndF3Sub3

#print axioms s32c_P4_pass2BGBOnePassClear_uncond
#print axioms s32c_sub32V3_withOwnProbe_uncond
#print axioms s32c_f3_sub3_v3_withOwnProbe_uncond
#print axioms s32c_sub32V3_of_P1
#print axioms s32c_f3_sub3_v3_of_P1
#print axioms s32c_sub32V3Own_uncond
#print axioms s32c_sub3V3_uncond
#print axioms s32c_hP1A_v3_of_2_sub2_leaves_extraFull

end Poincare4DModern.Core
