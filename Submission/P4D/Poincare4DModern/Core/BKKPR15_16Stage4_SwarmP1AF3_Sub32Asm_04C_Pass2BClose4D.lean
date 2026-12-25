import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04B2B_GBOnePassEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_03_Pass2AGAClose4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 Dedicated Closer — Module 04C: Unconditional Closure of `P₄`, `Sub3.2_V3` & `F3-Sub3`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D`)

Eliminates the final open hypothesis `Sub32AsmP4_Pass2BGBOnePassClear` (`P₄`) unconditionally using
ONLY our own compiled `Sub32Asm_*` stack (`Sub32Asm_04B2B.sub32Asm_onePass_GB_family_engine` +
`Sub32Asm_03` + `BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str` + `S32C_05` + `03D2A`), closing:

1. `sub32Asm_nearGB_corridor_data`: self-contained Stage-2 `GB` vertical-corridor cap bundle in
   `< (9/20) * R` avoiding `v0Stage4Obs_noCapBdy Qv`, all `S1.T m`, and all Stage-2 `GA/GB` bodies;
2. `sub32Asm_P4_pass2BGBOnePassClear_uncond : Sub32AsmP4_Pass2BGBOnePassClear` (**`P₄` CLOSED!**);
3. **`sub32Asm_sub32V3_withOwnProbe_uncond : Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`**
   (**`k_own = 0` — UNCONDITIONAL `Sub3.2_V3`!**);
4. **`sub32Asm_f3_sub3_v3_withOwnProbe_uncond : Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**
   (**`k_own = 0` — UNCONDITIONAL `F3-Sub3`!**);
5. `sub32Asm_sub32V3_of_P1_only` & `sub32Asm_f3_sub3_v3_of_P1_only` (strict `V0_03B` interface reduced
   to `k = 1`, Obstruction-14 `P₁` only — which `V0_03C2.V0Stage1ClearV3` unconditionally supplies!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Self-Contained Near-`GB` Vertical-Corridor Cap Bundle -/

section NearGBCorridorBundle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Self-contained `(9/20) * R`-shell Stage-2 `GB` vertical-corridor cap bundle wrapper around
`BdyV2_06A.bdyV2_stage2_GB_all_corridor_data_str`, using ONLY `Sub32Asm_03` + `S32C_01`/`05`. -/
theorem sub32Asm_nearGB_corridor_data
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B)
    (hSph_capBdy : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (p₀ : M) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (hNear : ((S2_r1.GB l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
      {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    let st := (S2_r1.GB l j').stage
    let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}
    let K_bad : Set M := v0Stage4Obs_noCapBdy Qv ∪
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier
    let HasCorData (bd : ℝ → BoundaryS1 → M) : Prop :=
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = bd r₀ z) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer) K_bad ∧
          Set.range H_all ∪ Set.range D_outer ⊆ U_sh ∧
          Disjoint (Set.range H_all) (v6StepDKMB Qv W3.toV2.M_B) ∧
          Disjoint (Set.range D_outer) (v6StepDKbB Qv) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval,
            H_all (s, r2bUnitCircle θ) ∉ v6StepDKbB Qv)
    (∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1),
      HasCorData fun r₀ z => st.baseMap (euc2ProdToEuc4
        (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1,
         (1 + r₀) • z.1))) ∧
    (∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1), (θ₀, φ₀) ∈ torusPunctured2D →
      HasCorData fun r₀ z => st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) := by
  let R : ℝ := extra05_r2WhitRadius η_fill (r p₀)
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < (9 / 20 : ℝ) * R}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j'', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j'', hB⟩)
  let K_forS1 : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), (S1.T m).stage.toThickened.thickening
  have hKforS1_cl : IsClosed K_forS1 :=
    (hS1_lf.subset fun m => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun _ => (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  let K_ext : Set M := v0Stage4Obs_noCapBdy Qv ∪ K_forS1
  have hKext_cl : IsClosed K_ext := (v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hKforS1_cl
  rcases hNear with ⟨y₁, hy₁B, hy₁Sh⟩
  have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
    Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen l j' true (by simpa using hy₁B) hy₁Sh
  have hRaw := bdyV2_stage2_GB_all_corridor_data_str Qv hLift hCorner_pw ownProbe S1 hS1_own
    hKind hExt S2_r1 (sub32Asm_witnessV3_to_sphereRadius W3) S'.toV0SecondSphereFamilyGen hSph_capBdy hS2_lf
    l j hKext_cl hUsh_open
    ((sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).1.union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (sub32Asm_sphere_avoid_obs_and_forS1 Qv hLift S1 S2_r1 S' l).2 m hml))
    (fun y hy => (h920.2.2 y hy).trans (by dsimp only [R]; linarith))
    (fun u hu hret v hmem => hmem.elim
      (sub32Asm_stage1_base_avoid_obs_noOwn Qv hLift S1 S2_r1 W3.toV2 l hu hret v)
      fun hfor => by
        rcases Set.mem_iUnion.mp hfor with ⟨m, hm⟩
        rcases Set.mem_iUnion.mp hm with ⟨hml, hym⟩
        have hy_S1 : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ (S1.T l).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq l]; left
          exact ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
            ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun m' => (hret m').le, rfl⟩, rfl⟩
        exact (Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hml)) hy_S1 hym).elim)
    ((sub32Asm_stage1_torus_avoid_obs Qv hLift S1 hTorNS l j).union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        (S1.stage1_pw (Ne.symm hml)).mono_left fun y hy => by
          dsimp only; rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)))
    (fun y hy => (h920.2.1 y hy).trans (by dsimp only [R]; linarith))
    ((sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 l j' true).1.union_right
      (Set.disjoint_iUnion_right.mpr fun m => Set.disjoint_iUnion_right.mpr fun hml =>
        S2_r1.branchBodyDisjointForeignStage1 l m (Ne.symm hml) (Sum.inr j')))
    (fun y hy => (h920.1 y (by simpa using hy)).trans (by dsimp only [R]; linarith))
  rw [sub32Asm_witnessV3_to_sphereRadius_M_B] at hRaw
  have hKsub : v0Stage4Obs_noCapBdy Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) ⊆
      K_ext ∪ (S1.T l).stage.toThickened.thickening ∪
      (⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier) := by
    rintro y ((hobs | hS1) | hS2)
    · exact Or.inl (Or.inl (Or.inl hobs))
    · rcases Set.mem_iUnion.mp hS1 with ⟨m, hm⟩
      by_cases hml : m = l
      · subst hml; exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hm⟩⟩)))
    · exact Or.inr hS2
  refine ⟨fun u₀ hu₀ hret => ?_, fun j₂ e_rad => ?_, fun j₂ θ₀ φ₀ hQ => ?_⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.1 u₀ hu₀ hret
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKsub, hsh, hMB, hbB, harc⟩⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.2.1 j₂ e_rad
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKsub, hsh, hMB, hbB, harc⟩⟩
  · obtain ⟨rm, hrm0, hC⟩ := hRaw.2.2 j₂ θ₀ φ₀ hQ
    exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
      obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
      exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKsub, hsh, hMB, hbB, harc⟩⟩

end NearGBCorridorBundle

/-! ## Section 2: Unconditional Closure of `P₄` (`Sub32AsmP4_Pass2BGBOnePassClear`) -/

section Pass2BClose

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL CLOSURE OF `P₄` (`sub32Asm_P4_pass2BGBOnePassClear_uncond`)**:
Instantiates `sub32Asm_onePass_GB_family_engine` (`Sub32Asm_04B2B`) on the finite pairwise-disjoint
family of near Stage-2 `GB` branches using `sub32Asm_nearGB_corridor_data` and `W3.openBody_clear_v6KbB`,
clearing ALL Stage-2 `GB` branches in ONE vertical-corridor pass with literal `03D2D` `hf_vert_corridor`! -/
theorem sub32Asm_P4_pass2BGBOnePassClear_uncond : Sub32AsmP4_Pass2BGBOnePassClear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W3 S' hCapClear p₀ capBIdx ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj_obs hΦ_shell
    φ_F _ _ δ_strip hδs0 hδs_lt _ hΦ_sheetF hF_strip_clean hG_arc_off_B
    R K_GB_far f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  have hRpos : 0 < R := (extra05_r2WhitRadius η_fill).pos (r p₀)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  let hlf := s32c_stage1_and_s2_body_lf Qv hLift S1 S2_r1
  have hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening :=
    hlf.subset fun m => subset_union_left.trans subset_union_left
  have hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier :=
    hlf.subset fun m => by
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨j'', hA | hB⟩
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'', hA⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j'', hB⟩)
  -- 1. Finite family `S_MB` of `W3.toV2.M_B` caps meeting the compact closed `(9/20) * R`-shell (+ `capBIdx`):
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
  have hKMB_cov : ∀ y ∈ v6StepDKMB Qv W3.toV2.M_B, dist (r p₀) (r y) < (9 / 20 : ℝ) * R →
      ∃ k : Fin N_B, ∃ u ∈ Metric.closedBall (0 : Euc 2) 1, B_surf k u = y := by
    intro y hy hysh
    rcases Set.mem_iUnion.mp hy with ⟨m, v, rfl⟩
    have hm_in : m ∈ hSMB_fin.toFinset :=
      hSMB_fin.mem_toFinset.mpr (Or.inr ⟨(W3.toV2.M_B m).disc.core v, ⟨v, rfl⟩, hysh.le⟩)
    let k : Fin N_B := eMB ⟨m, hm_in⟩
    have hk_eq : idxMB k = m := congrArg Subtype.val (eMB.symm_apply_apply _)
    refine ⟨k, v.1, v.2, ?_⟩
    dsimp only [B_surf]; rw [hk_eq, discCoreMap4D_eq_core]
  -- 2. Finite pairwise-disjoint family of near Stage-2 `GB` branches:
  have hGB_fin := sub32Asm_finite_near_stage2_branches Qv hLift S1 S2_r1 p₀ true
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
      suffices ∀ x₁ x₂ : Σ l : Qv.Q.S.κ, Fin (S1.C l).g,
          (⟨x₁.1, Sum.inr (x₁.2.cast (S1.stage1_basis_props x₁.1).1.symm)⟩ :
            Σ l : Qv.Q.S.κ, Fin (S1.T l).stage.toThickened.genus ⊕ Fin (S1.T l).stage.toThickened.genus) =
          ⟨x₂.1, Sum.inr (x₂.2.cast (S1.stage1_basis_props x₂.1).1.symm)⟩ → x₁ = x₂ from
        fun heq => hne (hidxGB_inj (this _ _ heq))
      rintro ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ heq
      injection heq with hl hj; subst hl
      have hj' := Sum.inr.inj (eq_of_heq hj)
      exact congrArg (Sigma.mk l₁) (Fin.ext (congrArg Fin.val hj'))
    exact S2_r1.branchBodiesDisjoint_global hne_sig
  -- 3. Closed `K_pre_nobB`:
  let K_pre_nobB : Set M := v0Stage4Obs_noCapBdy Qv ∪
    (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
    (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus), (S2_r1.GA l j').bodyCarrier) ∪
    K_GB_far
  have hKpre_cl : IsClosed K_pre_nobB := by
    have hS1_cl : IsClosed (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) :=
      hS1_lf.isClosed_iUnion fun l => (S1.T l).stage.toThickened.isCompact_thickening.isClosed
    have hGA_cl : IsClosed (⋃ (l : Qv.Q.S.κ) (j' : Fin (S1.T l).stage.toThickened.genus),
        (S2_r1.GA l j').bodyCarrier) :=
      (hS2_lf.subset fun l =>
        Set.iUnion_subset fun j' => Set.subset_iUnion_of_subset j' subset_union_left).isClosed_iUnion fun l =>
        isClosed_iUnion_of_finite fun j' => (bdyV2_height1_bodyCarrier_isCompact (S2_r1.GA l j')).isClosed
    have hGBf_cl : IsClosed K_GB_far :=
      (hS2_lf.subset fun l =>
        Set.iUnion_subset fun j' => by
          split_ifs
          · exact Set.empty_subset _
          · exact Set.subset_iUnion_of_subset j' subset_union_right).isClosed_iUnion fun l =>
        isClosed_iUnion_of_finite fun j' => by
          split_ifs
          · exact isClosed_empty
          · exact (bdyV2_height1_bodyCarrier_isCompact (S2_r1.GB l j')).isClosed
    exact (((v0Stage4Obs_noCapBdy_isClosed Qv hLift).union hS1_cl).union hGA_cl).union hGBf_cl
  have hKbad_sub : K_pre_nobB ∪ (⋃ b : Fin N_GB, (stGB b).toThickened.thickening) ⊆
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
  -- 4. Execute our own `Sub32Asm_04B2B.sub32Asm_onePass_GB_family_engine`!
  obtain ⟨f_core, hf_cont, hf_bdry, hf_disj, hf_shell, hf_vert⟩ :=
    sub32Asm_onePass_GB_family_engine P.continuous_r
      (η_r2W := extra05_r2WhitRadius η_fill) (c := (9 / 20 : ℝ)) (L := (1 / 12 : ℝ))
      (by norm_num) (by norm_num) s32c_shell_param_ok (s32c_r2Whit_lipschitz η_fill)
      (p₀ := p₀) hKpre_cl (bdyV2_v6StepDKbB_isClosed Qv)
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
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
      (fun y hy => (hΦ_shell y hy).trans (by linarith))
      (φ_F := φ_F) hδs0 hδs_lt (B_surf := B_surf) k_self hB_cd hKMB_cov
      (fun s t hs ht => by rw [hΦ_sheetF s t hs ht]; dsimp only [B_surf]; rw [hkself_eq])
      (fun k v hv s t hs ht hEq => by
        have hEq' : (W3.toV2.M_B (idxMB k)).disc.core ⟨v, hv⟩ =
            Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) := by
          rw [← discCoreMap4D_eq_core]; exact hEq
        obtain ⟨hk, hv_eq⟩ := hF_strip_clean (idxMB k) ⟨v, hv⟩ s t hs ht hEq'
        exact ⟨hidxMB_inj (hk.trans hkself_eq.symm), hv_eq⟩)
      (fun k v hv s hs hEq => hG_arc_off_B (idxMB k) ⟨v, hv⟩ s hs (by
        rw [← discCoreMap4D_eq_core]; exact hEq))
      stGB hSt_pw
      (fun a y hy => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
        ⟨(idxGB a).1, (S2_r1.seamB (idxGB a).1 (j'GB a) ▸ hy).2⟩))))
      (fun a => by
        rw [hSt_eq a, Set.disjoint_left]
        rintro y ⟨hyG, hynB⟩ ((((hobs | hs1) | hga) | hgbf) | hbB)
        · exact Set.disjoint_left.mp
            (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2 (idxGB a).1 (j'GB a) true).1 hyG hobs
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
            exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne_s) hyG hj''
        · exact Set.disjoint_left.mp (W3.openBody_clear_v6KbB (idxGB a).1 (j'GB a)).2 ⟨hyG, hynB⟩ hbB)
      (fun a => by
        rw [hSt_eq a]
        exact (sub32Asm_stage2_body_avoid_obs_and_KMB Qv hLift S1 S2_r1 W3.toV2
          (idxGB a).1 (j'GB a) true).2.mono_left Set.diff_subset)
      (fun a y hy => by
        rw [hSt_eq a] at hy
        rcases hGB_near a with ⟨y₁, hy₁B, hy₁Sh⟩
        have h920 := s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell
          Qv hLift S1 S2_r1 W3.toV2 S'.toV0SecondSphereFamilyGen (idxGB a).1 (j'GB a) true
          (by simpa using hy₁B) hy₁Sh
        exact (h920.1 y (by simpa using hy)).trans (by linarith))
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
      (bdyV2_v6StepDKMB_isClosed Qv W3.toV2.M_B W3.toV2.validMB.hSmall)
      (fun a u₀ hu₀ hret => by
        obtain ⟨rm, hrm0, hC⟩ := (sub32Asm_nearGB_corridor_data Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hGB_near a)).1 u₀ hu₀ hret
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKbad_sub,
            fun y hy => hsh hy, hMB, hbB, harc⟩⟩)
      (fun a j₂ θ₀ φ₀ hQ => by
        obtain ⟨rm, hrm0, hC⟩ := (sub32Asm_nearGB_corridor_data Qv hLift hCorner_pw ownProbe S1 hS1_own
          hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (idxGB a).1 (idxGB a).2 (hGB_near a)).2.2 j₂ θ₀ φ₀ hQ
        exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
          obtain ⟨H, D, θ, δ, hδ, h0, h1, hav, hsh, hMB, hbB, harc⟩ := hC r₀ hr0 hrle
          exact ⟨H, D, θ, δ, hδ, h0, h1, hav.mono_right hKbad_sub,
            fun y hy => hsh hy, hMB, hbB, harc⟩⟩)
  -- 5. Package final obstacle clearance (`s32cStage1Obstacle`) & literal `03D2D` vertical corridor:
  refine ⟨f_core, hf_cont, hf_bdry, hf_shell, hf_disj.mono_right ?_, hf_vert⟩
  rintro y ((hobs | hs1) | hs2)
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
        have hj'_eq : j' = j0.cast (S1.stage1_basis_props l).1.symm := by ext; rfl
        have hm_mem : (⟨l, j0⟩ : Σ m : Qv.Q.S.κ, Fin (S1.C m).g) ∈ hGB_fin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          show ((S2_r1.GB l (j0.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)}).Nonempty
          rw [← hj'_eq]; exact hN
        let a : Fin N_GB := eGB ⟨⟨l, j0⟩, hm_mem⟩
        refine Set.mem_iUnion.mpr ⟨a, ?_⟩
        rw [hSt_eq a]
        have ha_eq : idxGB a = ⟨l, j0⟩ := congrArg Subtype.val (eGB.symm_apply_apply _)
        have hB_eq : (S2_r1.GB (idxGB a).1 (j'GB a)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
          have hF : ∀ x : Σ m : Qv.Q.S.κ, Fin (S1.C m).g, x = ⟨l, j0⟩ →
              (S2_r1.GB x.1 (x.2.cast (S1.stage1_basis_props x.1).1.symm)).bodyCarrier = (S2_r1.GB l j').bodyCarrier := by
            intro x hx; subst hx; rw [← hj'_eq]
          exact hF (idxGB a) ha_eq
        rw [hB_eq]; exact hj'
      · left; right
        refine Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', ?_⟩⟩
        change y ∈ if ((S2_r1.GB l j').bodyCarrier ∩
            {y : M | dist (r p₀) (r y) < (11 / 100 : ℝ) * R}).Nonempty
          then ∅ else (S2_r1.GB l j').bodyCarrier
        rw [ite_eq_right hN]; exact hj'

end Pass2BClose

/-! ## Section 3: Unconditional (`k_own = 0`) Closure of `Sub3.2_V3` & `F3-Sub3`! -/

section UnconditionalSub3Closures

/-- **UNCONDITIONAL (`k_own = 0`) CLOSURE OF `Sub3.2_V3` (`ownProbe`-Explicit)**! -/
theorem sub32Asm_sub32V3_withOwnProbe_uncond :
    Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  sub32V3_withOwnProbe_of_P4 sub32Asm_P4_pass2BGBOnePassClear_uncond

/-- **UNCONDITIONAL (`k_own = 0`) CLOSURE OF ALL OF `F3-Sub3` (`ownProbe`-Explicit)**! -/
theorem sub32Asm_f3_sub3_v3_withOwnProbe_uncond :
    Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_withOwnProbe_of_P4 sub32Asm_P4_pass2BGBOnePassClear_uncond

/-- Strict pre-Obstruction-14 `V0_03B` `Sub3.2` assembly reduced to `k = 1` (`P₁` ONLY). -/
theorem sub32Asm_sub32V3_of_P1_only
    (hP1 : Sub32AsmP1_OwnBaseProbeClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_P1_P4 hP1 sub32Asm_P4_pass2BGBOnePassClear_uncond

/-- Strict pre-Obstruction-14 `V0_03B` `F3-Sub3` assembly reduced to `k = 1` (`P₁` ONLY). -/
theorem sub32Asm_f3_sub3_v3_of_P1_only
    (hP1 : Sub32AsmP1_OwnBaseProbeClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_of_P1_P4 hP1 sub32Asm_P4_pass2BGBOnePassClear_uncond

end UnconditionalSub3Closures

#print axioms sub32Asm_nearGB_corridor_data
#print axioms sub32Asm_P4_pass2BGBOnePassClear_uncond
#print axioms sub32Asm_sub32V3_withOwnProbe_uncond
#print axioms sub32Asm_f3_sub3_v3_withOwnProbe_uncond
#print axioms sub32Asm_sub32V3_of_P1_only
#print axioms sub32Asm_f3_sub3_v3_of_P1_only

end Poincare4DModern.Core.Sub32Asm
