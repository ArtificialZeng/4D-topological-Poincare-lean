import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_01_Sub3SingleLeafReduction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02C3A_Stage2AnchorAndSlideCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02D_StepDFinWhitney4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06C_Sub32Piece3Close4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_02_Pass1Close4D

/-!
# Frontier #3 `Sub3` Unconditional Closure (`Sub3.1` + `Sub3.2` + `Sub3.3` + `Sub3.4` → Full `F3-Sub3`)
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D`)

Unconditionally closes **BOTH `ExtraCore` and `ExtraFull`** for:
1. **`Sub3.1`** (`P1AExtraSub3_1_SecondSphereFactoryV2_V2` + globally `b_A ∪ b_B`-clear `V0_02B` second spheres),
2. **`Sub3.2`** (`Sub32Asm.Sub32AsmV3Sub32WithOwnProbe`, `k = 0` unconditional, combining our compiled
   `S31C_02A` Stage-0/B raw collars + `S31C_02D` Step-D finite-Whitney assembly with the three compiled
   per-disc passes `Sub32Asm_02` `P₂`, `Sub32Asm_03` `P₃`, and `R2B_06C` `P₄`),
3. **Full `F3-Sub3`** (`Sub32Asm.Sub32AsmV3Sub3WithOwnProbe _ V0CanonicalInv2V3` AND `V0_03B`-native
   `V0Sub3_Round2ExactCoreUpdateExt _ S31CCanonicalInv2V4`, `k = 0` unconditional!), and
4. **End-to-end `Poincare4DModern.Core.hP1A_v3` reductions** plugging directly into untouched compiled
   `V0_03B.v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraCore` / `_extraFull` (parametric in `{Inv2}`), plus
   uncurried `ownProbe`-explicit signatures matching `V0_03C.V0BdyV2Sub32FinWhitneyV3_Own` and
   `V0_03C.V0Sub3_Round2ExactCoreUpdateV3` definitionally.

Also verifies `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` across EVERY exported
theorem (including our `S31C_02B`, `S31C_02C2`, `S31C_02C3A`, `S31C_02D` pillars).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unconditional `Sub3.1` Re-Exports (`ExtraCore` & `ExtraFull`) -/

section Sub31Uncond

/-- **Unconditional `Sub3.1` (`ExtraCore`)**: re-export of compiled
`V0_01C.swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond`. -/
theorem swarmP1AF3_S31C_sub31_extraCore_uncond :
    P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraCorePred :=
  swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond

/-- **Unconditional `Sub3.1` (`ExtraFull`)**: re-export of compiled
`V0_01C.swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond`. -/
theorem swarmP1AF3_S31C_sub31_extraFull_uncond :
    P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred :=
  swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond

end Sub31Uncond

/-! ## Section 2: Unconditional `Sub3.2` Closure (`ExtraCore` & `ExtraFull`, `k = 0`) -/

section Sub32Uncond

/-- **`k = 0` Unconditional `Sub3.2` Closure (`ExtraCore`, `Sub32AsmV3Sub32WithOwnProbe`)**:
Strengthens `R2B_06C.r2b_sub32V3_withOwnProbe_uncond` from `ExtraFull` to strictly weaker `ExtraCore`
(only `cornerChart_imgBall_pairwise_disjoint` is used!), wiring compiled `S31C_02A`, `Sub32Asm_02`,
`Sub32Asm_03`, `R2B_06C`, and `S31C_02D` end-to-end. -/
theorem swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond :
    Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraCorePred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCore S1 hTorNS hKind hExt hOwn S2_r1 W3 S' hCapClear
  let W := W3.toV2
  have hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall :=
    hCore.cornerChart_imgBall_pairwise_disjoint
  obtain ⟨ownProbe, hS1_own⟩ := hOwn
  -- Stage 0 + Step B (`S31C_02A`): clean top caps, paired hits, pairwise-disjoint clean 4D collars,
  -- global clean strip homeos, and raw `(1/10) * R`-shell fills `B.f_raw`.
  obtain ⟨C0, ⟨B⟩⟩ := s31c_stage0_and_stageB_of_witness Qv hLift S1 S2_r1 W
  -- Per-disc Step C: Pass 1 (`P₂`) → Pass 2A `GA` (`P₃`) → Pass 2B `GB` one-pass (`P₄`).
  have hPerDisc : ∀ i : B.Idx,
      let p₀ : M := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
      ∃ f_core : Euc 2 → M,
        ContinuousOn f_core parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_core p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < (9 / 20 : ℝ) * extra05_r2WhitRadius η_fill (r p₀)) ∧
        Disjoint (f_core '' parabLens2D) (s32cStage1Obstacle Qv hLift S1 S2_r1) ∧
        (∀ p ∈ parabLens2D, f_core p ∈ v6StepDKMB Qv W.M_B →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ v6StepDKbB Qv) := by
    intro i
    let p₀ : M := (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
    have hΦ_disj : Disjoint (B.Φ_col i '' Metric.thickening (B.ρ_c i) parabLensBdry4D)
        (v0Stage4Obs Qv ∪ s32cStage1Obstacle Qv hLift S1 S2_r1) :=
      Disjoint.union_right (B.hCol_disj_v0Obs i) (B.hCol_disj_stage1Obs i)
    have hf₀_disj : Disjoint (B.f_raw i '' parabLens2D)
        (v0Stage4Obs_noCapBdy Qv ∪ v6StepDKbB Qv) :=
      (B.hf_raw_disj_v0Obs i).mono_right
        (Set.union_subset (v0Stage4Obs_noCapBdy_subset_v0Stage4Obs Qv) fun y hy => by
          rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr hm⟩)))
    obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_sh⟩ :=
      Sub32Asm.sub32Asm_P2_pass1Stage1Clear_uncond η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own
        hTorNS hKind hExt S2_r1 W S' hCapClear p₀ (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i)
        (B.hΦ_bij i) hΦ_disj (B.hCol_shell i) (B.hf_raw_cont i) (B.hf_raw_bdry i) hf₀_disj
        (B.hf_raw_shell i)
    obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_sh⟩ :=
      Sub32Asm.sub32Asm_P3_pass2AGAClear_uncond η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own
        hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i) (B.hΦ_inj i)
        (B.hΦ_bij i) hΦ_disj (B.hCol_shell i) hf₁_c hf₁_b hf₁_d hf₁_sh
    exact r2b_sub32Asm_P4_pass2BGBOnePassClear_uncond η_fill Qv hLift hCorner_pw ownProbe S1 hS1_own
      hTorNS hKind hExt S2_r1 W3 S' hCapClear p₀ (B.capBIdx i) (B.hρc0 i) (B.hρc1 i) (B.hΦ_sm i)
      (B.hΦ_inj i) (B.hΦ_bij i) hΦ_disj (B.hCol_shell i)
      (B.φ_F i) (B.hφF_cd i) (B.hφF_inv i) (B.hδs0 i) (B.hδs_lt i) (B.hφF_ball i)
      (B.hΦ_sheetF i) (B.hF_strip_clean i) (B.hG_arc_off_B i)
      hf₂_c hf₂_b hf₂_d hf₂_sh
  choose f_core hf_cont hf_bdry hf_shell hf_disj_s1Obs hf_vert using hPerDisc
  -- Step D (`S31C_02D`): assemble `S31CSub32StepCHandoffFinWhitney` → `BdyV2Round2TubedWhitneyFamily`.
  let H : S31CSub32StepCHandoffFinWhitney η_fill Qv hLift S1 S2_r1 :=
    { M_B0 := W.M_B
      hMB0_collar := W.validMB.hCollar
      hMB0_small := W.validMB.hSmall
      hMB0_outerCollar := W.validMB.hOuterCollarCore
      hMB0_whitney := W.validMB.hWhitneyCore
      hMB0_tor := W.hTor_clear_exact
      hMB0_s2Body := W.hS2Body_clear_exact
      hMB0_finDP := W.hMB_finDP
      hMB0_finCross := W.hMB_finCross
      topCap0 := C0.topCap0
      hTop0_finDP := C0.hTop0_finDP
      hTop0_finCross := C0.hTop0_finCross
      hTop0_small := C0.hTop0_small
      hTop0_ownBranch := C0.hTop0_ownBranch
      hTop0_otherOwn := C0.hTop0_otherOwn
      hTop0_foreignBody := C0.hTop0_foreignBody
      hTop0_ownCollar := C0.hTop0_ownCollar
      hTop0_foreignCollar := C0.hTop0_foreignCollar
      hTop0_clear_neckSlab := C0.hTop0_clear_neckSlab
      hBT_finCross := fun k t => (C0.hTop0_pair k t).finite
      Idx := B.Idx
      topIdx := B.topIdx
      capBIdx := B.capBIdx
      uPos := B.uPos
      uNeg := B.uNeg
      vPos := B.vPos
      vNeg := B.vNeg
      hHitPos := B.hHitPos
      hHitNeg := B.hHitNeg
      hOppSign := B.hOppSign
      hCoverHits := B.hCoverHits
      ρ_c := B.ρ_c
      hρc0 := B.hρc0
      hρc1 := B.hρc1
      Φ_col := B.Φ_col
      hΦ_sm := B.hΦ_sm
      hΦ_inj := B.hΦ_inj
      hΦ_bij := B.hΦ_bij
      φ_F := B.φ_F
      φ_G := B.φ_G
      hφF_cd := B.hφF_cd
      hφF_inv := B.hφF_inv
      hφG_cd := B.hφG_cd
      hφG_inv := B.hφG_inv
      δ_strip := B.δ_strip
      hδs0 := B.hδs0
      hδs_lt := B.hδs_lt
      hφF_pts := B.hφF_pts
      hφG_pts := B.hφG_pts
      hφF_ball := B.hφF_ball
      hφG_ball := B.hφG_ball
      hΦ_sheetF := B.hΦ_sheetF
      hΦ_sheetG := B.hΦ_sheetG
      hF_strip_clean := B.hF_strip_clean
      hG_strip_clean_all := B.hG_strip_clean_global
      hCol_bdry_pw := B.hCol_bdry_pw
      hCol_disj_whitney := fun i l =>
        (B.hCol_disj_fullObs i).mono
          (Set.image_mono (Metric.self_subset_thickening (B.hρc0 i) parabLensBdry4D))
          (fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      p₀ := fun i => (W.M_B (B.capBIdx i)).disc.core (B.vPos i)
      f_core := f_core
      hf_cont := hf_cont
      hf_bdry := hf_bdry
      hf_shell := hf_shell
      hf_disj_obs := fun i => (hf_disj_s1Obs i).mono_right (subset_union_left.trans subset_union_left)
      hf_disj_stage1 := fun i l =>
        (hf_disj_s1Obs i).mono_right fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩))
      hf_disj_s2Body := fun i l j =>
        (hf_disj_s1Obs i).mono_right fun y hy => by
          right; refine Set.mem_iUnion.mpr ⟨l, ?_⟩
          rcases hy with hA | hB
          · exact Or.inl (Set.mem_iUnion.mpr ⟨j, hA⟩)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)
      hf_disj_collar := fun i l =>
        (hf_disj_s1Obs i).mono_right (s32c_outerCollar_subset_stage1Obstacle Qv hLift S1 S2_r1 l)
      hf_vert_corridor := hf_vert }
  exact s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff H

/-- **`k = 0` Unconditional `Sub3.2` Closure (`ExtraFull`, `Sub32AsmV3Sub32WithOwnProbe`)**! -/
theorem swarmP1AF3_S31C_sub32V3_withOwnProbe_extraFull_uncond :
    Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull S1 hTorNS hKind hExt hOwn S2_r1 W3 S' hCapClear =>
    swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond η_fill Qv hLift hFull.toExtraCore
      S1 hTorNS hKind hExt hOwn S2_r1 W3 S' hCapClear

end Sub32Uncond

/-! ## Section 3: Unconditional Full `F3-Sub3` Closure (`ExtraCore` & `ExtraFull`, `k = 0`) -/

section FullF3Sub3Uncond

/-- **`k = 0` Unconditional Full `F3-Sub3` (`ExtraCore`, `Sub32AsmV3Sub3WithOwnProbe`)**:
Wires unconditionally closed `Sub3.1` (`V0_02B`), `Sub3.2` (`swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond`),
`Sub3.3` (`BdyV2_02`), and `Sub3.4` (`V0_01B`) into `SwarmRound2ExactCoreUpdateData`. -/
theorem swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond :
    Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCore S1 hTorNS hKind hExt hOwn S2_r1 hInv3
  obtain ⟨W3⟩ := hInv3
  obtain ⟨S', hCapClear⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraCore
    η_fill Qv hLift hCore S1 hTorNS S2_r1 W3.toV2
  obtain ⟨D'⟩ := swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond η_fill Qv hLift hCore
    S1 hTorNS hKind hExt hOwn S2_r1 W3 S' hCapClear
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W3.toV2.hBody_small k j).2⟩) sep

/-- **`k = 0` Unconditional Full `F3-Sub3` (`ExtraFull`, `Sub32AsmV3Sub3WithOwnProbe`)**! -/
theorem swarmP1AF3_S31C_sub3V3_withOwnProbe_extraFull_uncond :
    Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull S1 hTorNS hKind hExt hOwn S2_r1 hInv3 =>
    swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond η_fill Qv hLift hFull.toExtraCore
      S1 hTorNS hKind hExt hOwn S2_r1 hInv3

/-- **Canonical V4 Round-1 Invariant (`S31CCanonicalInv2V4`)**:
Augments `V0CanonicalInv2V3` with Stage-1's Obstruction-14 `ownProbe` retained-base clearance,
enabling `k = 0` unconditional closure of untouched compiled `V0_03B.V0Sub3_Round2ExactCoreUpdateExt`
and direct substitution into `V0_03B.v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraCore` / `_extraFull`! -/
def S31CCanonicalInv2V4 : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1 ∧
    ∃ ownProbe : S2BOwnBaseProbe Qv hLift,
      ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe

/-- **`k = 0` Unconditional `V0_03B` `F3-Sub3` Closure (`ExtraCore`, `S31CCanonicalInv2V4`)**! -/
theorem swarmP1AF3_S31C_sub3V4_extraCore_uncond :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraCorePred S31CCanonicalInv2V4 :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hCore S1 hTorNS hKind hExt S2_r1 hInv4 =>
    swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond η_fill Qv hLift hCore
      S1 hTorNS hKind hExt hInv4.2 S2_r1 hInv4.1

/-- **`k = 0` Unconditional `V0_03B` `F3-Sub3` Closure (`ExtraFull`, `S31CCanonicalInv2V4`)**! -/
theorem swarmP1AF3_S31C_sub3V4_extraFull_uncond :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred S31CCanonicalInv2V4 :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull S1 hTorNS hKind hExt S2_r1 hInv4 =>
    swarmP1AF3_S31C_sub3V3_withOwnProbe_extraFull_uncond η_fill Qv hLift hFull
      S1 hTorNS hKind hExt hInv4.2 S2_r1 hInv4.1

/-- **Direct End-to-End `V0_03B` Reduction to Frozen `Poincare4DModern.Core.hP1A_v3` (`ExtraCore`)**:
substitutes unconditional `swarmP1AF3_S31C_sub3V4_extraCore_uncond`, eliminating ALL of `F3-Sub3`! -/
theorem swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraCore
    (hSub1 : V0Sub1_Stage1NeckHandoffExt)
    (hSub2 : V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraCorePred S31CCanonicalInv2V4) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraCore hSub1 hSub2 swarmP1AF3_S31C_sub3V4_extraCore_uncond

/-- **Direct End-to-End `V0_03B` Reduction to Frozen `Poincare4DModern.Core.hP1A_v3` (`ExtraFull`)**:
substitutes unconditional `swarmP1AF3_S31C_sub3V4_extraFull_uncond`, eliminating ALL of `F3-Sub3`! -/
theorem swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraFull
    (hSub1 : V0Sub1_Stage1NeckHandoffExt)
    (hSub2 : V0Sub2_Round1BranchHandoffExt SwarmP1AStage3ExtraFullPred S31CCanonicalInv2V4) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub1Ext_sub2V3_sub3V3_extraFull hSub1 hSub2 swarmP1AF3_S31C_sub3V4_extraFull_uncond

/-- **Uncurried `ownProbe`-Explicit `Sub3.2` (`ExtraCore`)**:
definitionally matches `V0_03C.V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraCorePred`. -/
theorem swarmP1AF3_S31C_sub32V3_own_extraCore_uncond :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraCorePred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        V0Stage1ExtClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
          (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
          (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
          (∀ m k : Qv.Q.S.κ,
            Disjoint (Set.range (S'.sphere m).core)
              (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
               Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
          Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1) :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hCore ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond η_fill Qv hLift hCore
      S1 hTorNS hKind hExt ⟨ownProbe, hS1_own⟩ S2_r1 W3 S' hCapClear

/-- **Uncurried `ownProbe`-Explicit `Sub3.2` (`ExtraFull`)**:
definitionally matches `V0_03C.V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`. -/
theorem swarmP1AF3_S31C_sub32V3_own_extraFull_uncond :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFullPred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        V0Stage1ExtClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
          (W3 : V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
          (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W3.toV2.M_B),
          (∀ m k : Qv.Q.S.κ,
            Disjoint (Set.range (S'.sphere m).core)
              (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
               Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
          Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1) :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    swarmP1AF3_S31C_sub32V3_withOwnProbe_extraFull_uncond η_fill Qv hLift hFull
      S1 hTorNS hKind hExt ⟨ownProbe, hS1_own⟩ S2_r1 W3 S' hCapClear

/-- **Uncurried `ownProbe`-Explicit Full `F3-Sub3` (`ExtraCore`)**:
definitionally matches `V0_03C.V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3`. -/
theorem swarmP1AF3_S31C_sub3V3_own_extraCore_uncond :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraCorePred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        V0Stage1ExtClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
          V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1 →
          Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
            (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1) :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hCore ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 hInv3 =>
    swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond η_fill Qv hLift hCore
      S1 hTorNS hKind hExt ⟨ownProbe, hS1_own⟩ S2_r1 hInv3

/-- **Uncurried `ownProbe`-Explicit Full `F3-Sub3` (`ExtraFull`)**:
definitionally matches `V0_03C.V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`. -/
theorem swarmP1AF3_S31C_sub3V3_own_extraFull_uncond :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFullPred (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
        (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        V0Stage1ExtClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
          V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1 →
          Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
            (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1) :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 hInv3 =>
    swarmP1AF3_S31C_sub3V3_withOwnProbe_extraFull_uncond η_fill Qv hLift hFull
      S1 hTorNS hKind hExt ⟨ownProbe, hS1_own⟩ S2_r1 hInv3

end FullF3Sub3Uncond

#print axioms swarmP1AF3_S31C_sub31_extraCore_uncond
#print axioms swarmP1AF3_S31C_sub31_extraFull_uncond
#print axioms swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond
#print axioms swarmP1AF3_S31C_sub32V3_withOwnProbe_extraFull_uncond
#print axioms swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond
#print axioms swarmP1AF3_S31C_sub3V3_withOwnProbe_extraFull_uncond
#print axioms swarmP1AF3_S31C_sub3V4_extraCore_uncond
#print axioms swarmP1AF3_S31C_sub3V4_extraFull_uncond
#print axioms swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraCore
#print axioms swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraFull
#print axioms swarmP1AF3_S31C_sub32V3_own_extraCore_uncond
#print axioms swarmP1AF3_S31C_sub32V3_own_extraFull_uncond
#print axioms swarmP1AF3_S31C_sub3V3_own_extraCore_uncond
#print axioms swarmP1AF3_S31C_sub3V3_own_extraFull_uncond

end Poincare4DModern.Core
