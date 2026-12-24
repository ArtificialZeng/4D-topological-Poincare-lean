/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_01_RoomDisjointnessEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupF_BranchRoomsAndSlot4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0_SelfHitSafeMultiReplace4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A1_LocalCapReplace4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A5: Local Core Fields `#9` (`hC_inj`), `#10` (`hC_punc_lower`), `#11` (`hZeroWall`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA5_ZeroWallAndPuncLowerLocal4D`)

Compact (`≤ 30 KB`), zero-overlap local-core engine closing `Sub24_08F3` / `SwFinalLedger` Group A
fields **`#9` (`hC_inj`)**, **`#10` (`hC_punc_lower`)**, and **`#11` (`hZeroWall`)** directly atop
compiled `SwFinal_01`, `SwFinal_GroupF`, `SwFinal_GroupA0`, and `SwFPatch_01A1`, aligned with
`#468` Catches #1–#2 and `#475`/`#476` (centered `c₁ = 0` for A / `57/200` for B, zero pre-`Φ_tor`
`z₁`-shift):

1. **Unconditional Native-Collar & Generic-Core Guarantees on `SwV3BSub32Canonical04AGood`**:
   - `swFinalGroupA5_nativeCollar_injOn`: `Set.InjOn (G.C x).disc.framing {p | G.r_col x ≤ ‖p.1‖}`
     (both A-branches via `capA_outer_injOn` and B-branches via `swarmMeridianB_handle_injective`).
   - `swFinalGroupA5_nativeCollar_clear_ownStage1`: full open native-collar clearance of
     `(S1.T x.1).stage.toThickened.thickening` via `V0Stage1NeckSplit516` + `capA/B_open_disj_own_par`.
   - `swFinalGroupA5_nativeCollar_clear_v6StepDKbB` & `swFinalGroupA5_genericCore_clear_ownStage1_and_v6`.
2. **Tubular-Collar Injectivity & Self-Hit-Safe Multi-Push `#9 hC_inj` Engine**:
   - `swFinalGroupA5_exists_injOn_tubular_of_coreInj`: compactness lift of 2D-core `InjOn` on compact
     `K_u` to full 4D framing `InjOn` on `K_u × closedBall 0 ε`.
   - `swFinalGroupA5_thinCap_global_injOn_of_coreInj_and_outerCollarInj`: radial thinning via
     `swFPatchRadScale` turning 2D-core `InjOn` + outer-collar `InjOn` into global punctured-base
     `Set.InjOn C'.disc.extMap` while preserving `core` and fiberwise containment inside `C`.
   - `swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj`: self-hit-safe multi-crossing push (ZERO
     `Disjoint (S i) (range b.map)` hypothesis!) directly delivering `#9 hC_inj` on `E_punc` and
     fiberwise native-collar preservation from 2D-core separation alone.
3. **Centered `#475`/`#476` Torus-Dock Patch Clearance & 1-Shot `#9–#11` Closure**:
   - `swFinalGroupA5_centeredPatch_clear_ownStage1_and_v6`: derives both `(S1.T x.1.1)` and
     `v6StepDKbB Qv` clearance on any `c₁`-centered torus dock from `1 < ‖euc4SndCLM w‖` (incl. `17/16 ≤ ‖snd‖`).
   - `SwFinalGroupA5LocalFields`, `swFinalGroupA5_singleBranch_close_fields_9_10_11`, and
     `swFinalGroupA5_allPosBranches_close_fields_9_10_11`: 1-shot verbatim closure of `#9 hC_inj`,
     `#10 hC_punc_lower`, and `#11 hZeroWall` (plus simultaneous closed `Z_cl` clearance, verbatim
     `hRim_in` on `P_keep`, `core`, native collar, and carrier inclusions).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Verbatim `#9–#11` Bundle & Unconditional Native-Collar Guarantees -/

section NativeCollarAndCore

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Verbatim 3-field `SwFinalLedger` / `Sub24_08F3` Group A local-core bundle (`#9–#11`). -/
structure SwFinalGroupA5LocalFields
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : SwFinalGroupFPosIdx Sel → ℕ}
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ) : Prop where
  /-- #9 -/
  hC_inj : ∀ x : SwFinalGroupFPosIdx Sel,
    Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
  /-- #10 -/
  hC_punc_lower : ∀ x : SwFinalGroupFPosIdx Sel,
    Disjoint
      ((C x).disc.framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening
  /-- #11 -/
  hZeroWall : ∀ (x : SwFinalGroupFPosIdx Sel) (u' : Euc 2),
    ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
    ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv

/-- **Unconditional Native Outer-Collar Injectivity (`swFinalGroupA5_nativeCollar_injOn`)**:
For EVERY parallel branch `x` of `SwV3BSub32Canonical04AGood` (both A- and B-branches),
`(G.C x).disc.framing` is globally injective on its native outer collar `{p | G.r_col x ≤ ‖p.1‖}`! -/
theorem swFinalGroupA5_nativeCollar_injOn
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Set.InjOn (G.C x).disc.framing {p : StandardHandle | G.r_col x ≤ ‖(p.1 : Euc 2)‖} := by
  intro p₁ hp₁ p₂ hp₂ hEq
  have h1half : (1 / 2 : ℝ) ≤ ‖(p₁.1 : Euc 2)‖ := (G.hr_col x).1.trans hp₁
  have h2half : (1 / 2 : ℝ) ≤ ‖(p₂.1 : Euc 2)‖ := (G.hr_col x).1.trans hp₂
  rw [G.collar x p₁ hp₁, G.collar x p₂ hp₂] at hEq
  obtain ⟨k, ⟨j | j, hp⟩⟩ := x
  · let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' hp
    let sgn := S1.parTorusSgn k j' hp
    have hb := S1.parTorus_bounds k j' hp
    have hpar := h04A.hClear.1.1.1 ⟨k, j', hp⟩
    have hBound : |8 * S1.parTorusAlpha k j' hp| + S1.parTorusRho k j' hp ≤ oc.toF3S2.deltaInjA l := by
      have h8 : |8 * S1.parTorusAlpha k j' hp| < ε ⟨l, extra05_capAIdx Qv l⟩ := hpar.2.2.2.1
      have hα0 : 0 < S1.parTorusAlpha k j' hp := hpar.1
      have hρ8 : S1.parTorusRho k j' hp ≤ S1.parTorusAlpha k j' hp / 8 := hpar.2.2.1
      have hεA := h04A.hεA l
      rw [abs_of_pos (by linarith)] at h8 ⊢; linarith
    have hInj := sub25BInj_parSubCap_injOn_outer (oc.toF3S2.clean.capA l) (δ_inj := oc.toF3S2.deltaInjA l)
      (oc.toF3S2.capA_outer_injOn l) sgn (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 hBound
    change (sep.C_parA k j hp).disc.framing p₁ = (sep.C_parA k j hp).disc.framing p₂ at hEq
    rw [(sep.hCpar_collar k j hp p₁ h1half).1, (sep.hCpar_collar k j hp p₂ h2half).1,
      ← ((oc.toF3S2.clean.capA l).swarmParSubCap sgn (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2).disc.extMap_eq p₁,
      ← ((oc.toF3S2.clean.capA l).swarmParSubCap sgn (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2).disc.extMap_eq p₂] at hEq
    exact isEmbedding_handleToEuc4.injective <| hInj
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1half,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.1.2,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2⟩
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2half,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2⟩ hEq
  · let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' hp
    let sgn := S1.parTorusSgn k j' hp
    have hb := S1.parTorus_bounds k j' hp
    have hInjB : Set.InjOn (oc.toF3S2.clean.capB l).disc.framing
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ 1} := fun q₁ hq₁ q₂ hq₂ hqEq => by
      rw [oc.toF3S2.clean.capB_outer_eq l q₁ hq₁.1, oc.toF3S2.clean.capB_outer_eq l q₂ hq₂.1] at hqEq
      exact swarmMeridianB_handle_injective <|
        (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨q₁, rfl⟩)))
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelMeridianB_framing_subset_ball2 ⟨q₂, rfl⟩))) hqEq
    have hInj := sub25BInj_parSubCap_injOn_outer (oc.toF3S2.clean.capB l) (δ_inj := 1) hInjB sgn
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2
      (by linarith [extra05E_abs_neg_eight_le_half hb.1, hb.2.2])
    change (sep.C_parB k j hp).disc.framing p₁ = (sep.C_parB k j hp).disc.framing p₂ at hEq
    rw [(sep.hCpar_collar k j hp p₁ h1half).2, (sep.hCpar_collar k j hp p₂ h2half).2,
      ← ((oc.toF3S2.clean.capB l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.extMap_eq p₁,
      ← ((oc.toF3S2.clean.capB l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.extMap_eq p₂] at hEq
    exact isEmbedding_handleToEuc4.injective <| hInj
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1half,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.1.2,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2⟩
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h2half,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2⟩ hEq

/-- **Unconditional Native Outer-Collar Own-Stage-1 Clearance (`swFinalGroupA5_nativeCollar_clear_ownStage1`)**:
For EVERY parallel branch `x` of `SwV3BSub32Canonical04AGood` and EVERY open native-collar point
`G.r_col x ≤ ‖p.1‖ < 1`, `(G.C x).disc.framing p ∉ (S1.T x.1).stage.toThickened.thickening`! -/
theorem swFinalGroupA5_nativeCollar_clear_ownStage1
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (p : StandardHandle) (hlo : G.r_col x ≤ ‖(p.1 : Euc 2)‖) (hlt : ‖(p.1 : Euc 2)‖ < 1) :
    (G.C x).disc.framing p ∉ (S1.T x.1).stage.toThickened.thickening := by
  have hhalf : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := (G.hr_col x).1.trans hlo
  rw [G.collar x p hlo]
  have hCar_sub_Z : oc.toF3S2.clean.carrierUnion ⊆
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hMain (k l : Qv.Q.S.κ) (m : M)
      (hm_car : m ∈ oc.toF3S2.clean.carrierUnion)
      (hm_img : m ∈ (Qv.Q.cornerChart l).chart.imgBall)
      (hm_par : ∀ (sgn₂ : Bool) {α₂ ρ₂ : ℝ} (hα₂ : |α₂| ≤ 1 / 16) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32),
        m ∉ (SwarmV5.swarmLiftParTorus Qv hLift l sgn₂ hα₂ hρ₂0 hρ₂).torusMap '' swarmFullThickTorus4D) :
      m ∉ (S1.T k).stage.toThickened.thickening := by
    intro hT
    rw [S1.stage1_thickening_eq k] at hT
    rcases hT with hRet | hTor
    · exact Set.disjoint_left.mp (h04A.hClear.1.1.2.2.2.2.1 k) hRet (hCar_sub_Z hm_car)
    · rcases Set.mem_iUnion.mp hTor with ⟨j₂, z, hz, hzEq⟩
      have hEx := h04A.hClear.1.1.2.2.2.1 k j₂
      have hSp := h04A.hClear.1.2.2.1 k j₂
      cases hk₂ : S1.kind k j₂ with
      | localFill =>
        rw [hk₂] at hEx
        exact Set.disjoint_left.mp hEx.2 ⟨z, hz, hzEq⟩ (Or.inl (Or.inl (hCar_sub_Z hm_car)))
      | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
        rw [hk₂] at hSp
        rcases hSp with ⟨K_n, _, hKn_disj, hKn_split⟩
        by_cases hNeck : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
        · exact Set.disjoint_left.mp hKn_disj (hzEq ▸ (hKn_split z hz).1 hNeck)
            (Or.inl (Or.inl (hCar_sub_Z hm_car)))
        · have hBody := hzEq ▸ (hKn_split z hz).2 hNeck
          by_cases hll : l = l₂
          · subst hll; exact hm_par sgn₂ hα₂ hρ₂0 hρ₂ hBody
          · rcases hBody with ⟨w, hw, hwEq⟩
            have hw4 : swarmParTorusMap sgn₂ α₂ ρ₂ w ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn₂ hα₂ hρ₂0 hρ₂ hw)
            have hm_img₂ : m ∈ (Qv.Q.cornerChart l₂).chart.imgBall := by
              rw [← hwEq, (SwarmV5.swarmLiftParTorus Qv hLift l₂ sgn₂ hα₂ hρ₂0 hρ₂).torusMap_eq]
              exact (Qv.Q.cornerChart l₂).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l₂).scale_four.le
                ⟨_, hw4, rfl⟩
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll) hm_img hm_img₂
  obtain ⟨k, ⟨j | j, hp⟩⟩ := x
  · let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let sgn := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u', w', _, _, hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l) sgn
      (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parA k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).1, hF]
    exact hMain k l _
      (Set.mem_iUnion.mpr ⟨l, Or.inl ⟨(u', w'), rfl⟩⟩)
      (oc.toF3S2.capA_outer_mem_imgBall l (u', w') (by rw [hn]; exact hhalf))
      (fun sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hm => Set.disjoint_left.mp
        (oc.toF3S2.clean.capA_open_disj_own_par l sgn₂ hα₂ hρ₂0 hρ₂)
        ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact hlt), rfl⟩ hm)
  · let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let sgn := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u', w', _, _, hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) sgn
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parB k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).2, hF]
    have hm_img : (oc.toF3S2.clean.capB l).disc.framing (u', w') ∈ (Qv.Q.cornerChart l).chart.imgBall := by
      rw [oc.toF3S2.clean.capB_outer_eq l (u', w') (by rw [hn]; exact hhalf)]
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨(u', w'), rfl⟩)), rfl⟩
    exact hMain k l _
      (Set.mem_iUnion.mpr ⟨l, Or.inr ⟨(u', w'), rfl⟩⟩) hm_img
      (fun sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hm => Set.disjoint_left.mp
        (oc.toF3S2.clean.capB_open_disj_own_par l sgn₂ hα₂ hρ₂0 hρ₂)
        ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact hlt), rfl⟩ hm)

/-- **Unconditional Native Outer-Collar `v6StepDKbB Qv` Clearance (`swFinalGroupA5_nativeCollar_clear_v6StepDKbB`)**:
Public export for every parallel branch `x` and `G.r_col x ≤ ‖p.1‖ < 1`. -/
theorem swFinalGroupA5_nativeCollar_clear_v6StepDKbB
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (p : StandardHandle) (hlo : G.r_col x ≤ ‖(p.1 : Euc 2)‖) (hlt : ‖(p.1 : Euc 2)‖ < 1) :
    (G.C x).disc.framing p ∉ v6StepDKbB Qv := by
  have hhalf := (G.hr_col x).1.trans hlo
  rw [G.collar x p hlo]
  obtain ⟨k, ⟨j | j, hp⟩⟩ := x
  · let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let s := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u, w, _, _, hu, _, he⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l) s
      (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parA k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).1, he]
    intro hm; obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hm
    have hbody : (oc.toF3S2.clean.capA l).disc.framing (u, w) ∈ (Qv.Q.transverseSurface m).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hl : l = m
    · subst m; exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_open_disj_own_body l)
        ⟨(u, w), mem_ball_zero_iff.mpr (hu.trans_lt hlt), rfl⟩ hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_foreign_body l m hl) ⟨(u, w), rfl⟩ hbody
  · let l := S1.parTorusLabel k (j.cast (sep.hG_eq k)) hp
    let s := S1.parTorusSgn k (j.cast (sep.hG_eq k)) hp
    have hb := S1.parTorus_bounds k (j.cast (sep.hG_eq k)) hp
    obtain ⟨u, w, _, _, hu, _, he⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) s
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parB k j hp).disc.framing p ∉ _
    rw [(sep.hCpar_collar k j hp p hhalf).2, he]
    intro hm; obtain ⟨m, q, hq⟩ := Set.mem_iUnion.mp hm
    have hbody : (oc.toF3S2.clean.capB l).disc.framing (u, w) ∈ (Qv.Q.transverseSurface m).body.thickening :=
      hq ▸ (Qv.Q.transverseSurface m).body.basisB_subset _ ⟨q, rfl⟩
    by_cases hl : l = m
    · subst m; exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_body l)
        ⟨(u, w), mem_ball_zero_iff.mpr (hu.trans_lt hlt), rfl⟩ hbody
    · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_foreign_body l m hl) ⟨(u, w), rfl⟩ hbody

/-- **Unconditional Generic-Core Clearance (`swFinalGroupA5_genericCore_clear_ownStage1_and_v6`)**:
On ALL of `OpenD2`, `(G.C x).disc.core u` avoids BOTH `(S1.T x.1).stage.toThickened.thickening`
and `v6StepDKbB Qv`! -/
theorem swFinalGroupA5_genericCore_clear_ownStage1_and_v6
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1) :
    (G.C x).disc.core u ∉ (S1.T x.1).stage.toThickened.thickening ∧
    (G.C x).disc.core u ∉ v6StepDKbB Qv := by
  refine ⟨fun hT => G.open_disj x u (mem_ball_zero_iff.mpr hu) ?_,
    cdxSolUltra_actual_generic_openCore_clear_fullB (G := G) x u hu⟩
  exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x.1, hT⟩))

end NativeCollarAndCore

/-! ## Section 2: Tubular-Collar Injectivity & Self-Hit-Safe Multi-Push `#9 hC_inj` Engine -/

section TubularInjectivityEngine

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compactness helper: if `C.disc.core '' K_u` is disjoint from compact `Z`, then
`C.disc.framing '' {p | p.1 ∈ K_u ∧ ‖p.2‖ ≤ ε}` is disjoint from `Z` for some `0 < ε ≤ 1`. -/
private lemma swFinalGroupA5_exists_eps_tube_disj_closed
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {K_u : Set ClosedD2} (hKu : IsCompact K_u) {Z : Set M} (hZ : IsClosed Z)
    (hCore : Disjoint (C.disc.core '' K_u) Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | p.1 ∈ K_u ∧ ‖(p.2 : Euc 2)‖ ≤ ε}) Z := by
  obtain ⟨ε, hε0, hε1, hD⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 C.disc hKu hZ
    fun u hu hZ' => Set.disjoint_left.mp hCore ⟨u, hu, rfl⟩ hZ'
  exact ⟨ε, hε0, hε1, hD⟩

/-- Compactness helper: if `f₁ '' (C₁.core '' K₁)` and `f₂ '' (C₂.core '' K₂)` are disjoint
for continuous `f₁, f₂` and compact `K₁, K₂`, then shrinking both fiber radii to `ε ∈ (0, 1]`
keeps the two 4D framing tubes disjoint! -/
private lemma swFinalGroupA5_exists_eps_twoTubes_disj
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    (f₁ f₂ : M → M) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {K₁ K₂ : Set ClosedD2} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hCore : Disjoint (f₁ '' (C.disc.core '' K₁)) (f₂ '' (C.disc.core '' K₂))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      Disjoint
        (f₁ '' (C.disc.framing '' {p : StandardHandle | p.1 ∈ K₁ ∧ ‖(p.2 : Euc 2)‖ ≤ ε}))
        (f₂ '' (C.disc.framing '' {p : StandardHandle | p.1 ∈ K₂ ∧ ‖(p.2 : Euc 2)‖ ≤ ε})) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let A : Set StandardHandle := K₁ ×ˢ Set.univ
  let B : Set StandardHandle := K₂ ×ˢ Set.univ
  have hAB : IsCompact (A ×ˢ B) := (hK₁.prod isCompact_univ).prod (hK₂.prod isCompact_univ)
  let Bad : Set (StandardHandle × StandardHandle) :=
    (A ×ˢ B) ∩ {q | f₁ (C.disc.framing q.1) = f₂ (C.disc.framing q.2)}
  have hBad_cpt : IsCompact Bad := hAB.inter_right <|
    isClosed_eq ((hf₁.comp C.disc.framing.continuous).comp continuous_fst)
      ((hf₂.comp C.disc.framing.continuous).comp continuous_snd)
  let φ : StandardHandle × StandardHandle → ℝ := fun q => max ‖(q.1.2 : Euc 2)‖ ‖(q.2.2 : Euc 2)‖
  have hφ_cont : Continuous φ :=
    ((continuous_subtype_val.comp continuous_snd).comp continuous_fst).norm.max
      ((continuous_subtype_val.comp continuous_snd).comp continuous_snd).norm
  by_cases hne : Bad.Nonempty
  · obtain ⟨q₀, hq₀, hmin⟩ := hBad_cpt.exists_isMinOn hne hφ_cont.continuousOn
    have hpos : 0 < φ q₀ := by
      by_contra hle; push Not at hle
      have h1 : (q₀.1.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
      have h2 : (q₀.2.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
      have hq1 : q₀.1 = (q₀.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext h1)
      have hq2 : q₀.2 = (q₀.2.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext h2)
      have hEq : f₁ (C.disc.core q₀.1.1) = f₂ (C.disc.core q₀.2.1) := by
        have h : f₁ (C.disc.framing q₀.1) = f₂ (C.disc.framing q₀.2) := hq₀.2
        rw [hq1, hq2] at h; exact h
      exact Set.disjoint_left.mp hCore ⟨_, ⟨q₀.1.1, hq₀.1.1.1, rfl⟩, rfl⟩
        ⟨_, ⟨q₀.2.1, hq₀.1.2.1, rfl⟩, hEq.symm⟩
    refine ⟨min 1 (φ q₀ / 2), lt_min zero_lt_one (half_pos hpos), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p₁, ⟨hp1K, hp1v⟩, rfl⟩, rfl⟩ ⟨_, ⟨p₂, ⟨hp2K, hp2v⟩, rfl⟩, hEq⟩
    have hmem : (p₁, p₂) ∈ Bad := ⟨⟨⟨hp1K, trivial⟩, ⟨hp2K, trivial⟩⟩, hEq.symm⟩
    have hle : φ q₀ ≤ φ (p₁, p₂) := hmin hmem
    have hmax : φ (p₁, p₂) ≤ φ q₀ / 2 := max_le (hp1v.trans (min_le_right _ _)) (hp2v.trans (min_le_right _ _))
    linarith
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p₁, ⟨hp1K, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨p₂, ⟨hp2K, _⟩, rfl⟩, hEq⟩
    exact hne ⟨(p₁, p₂), ⟨⟨⟨hp1K, trivial⟩, ⟨hp2K, trivial⟩⟩, hEq.symm⟩⟩

/-- Compactness collar separation: if compact `K_in` satisfies `Disjoint (f '' (C.core '' K_in)) (range b.map)`,
then there exists `r_near ∈ (r_lo, 1)` such that `f '' (C.core '' K_in)` is disjoint from
`C.framing '' {p | r_near ≤ ‖p.1‖}`! -/
private lemma swFinalGroupA5_exists_rnear_disj_bdyCollar
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    (f : M → M) (hf : Continuous f)
    {K_in : Set ClosedD2} (hKin : IsCompact K_in)
    (hBdy : Disjoint (f '' (C.disc.core '' K_in)) (Set.range b.map))
    {r_lo : ℝ} (hrlo : r_lo < 1) :
    ∃ r_near : ℝ, r_lo < r_near ∧ r_near < 1 ∧
      Disjoint (f '' (C.disc.core '' K_in)) (C.disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have hZ_cl : IsClosed (f '' (C.disc.core '' K_in)) :=
    ((hKin.image C.disc.core.continuous).image hf).isClosed
  let K_bad : Set StandardHandle := C.disc.framing ⁻¹' (f '' (C.disc.core '' K_in))
  have hK_cl : IsClosed K_bad := hZ_cl.preimage C.disc.framing.continuous
  have hlt1 : ∀ p ∈ K_bad, ‖(p.1 : Euc 2)‖ < 1 := fun p hp => by
    by_contra hge
    have h1 : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hge)
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Set.disjoint_left.mp hBdy hp ⟨q, (C.disc.agrees_boundary q).symm⟩
  by_cases hne : K_bad.Nonempty
  · obtain ⟨p_max, hp_mem, hp_max⟩ := hK_cl.isCompact.exists_isMaxOn hne
      ((continuous_subtype_val.comp continuous_fst).norm).continuousOn
    let r_near : ℝ := (max r_lo ‖(p_max.1 : Euc 2)‖ + 1) / 2
    have hm1 : max r_lo ‖(p_max.1 : Euc 2)‖ < 1 := max_lt hrlo (hlt1 p_max hp_mem)
    refine ⟨r_near, by dsimp [r_near]; linarith [le_max_left r_lo ‖(p_max.1 : Euc 2)‖],
      by dsimp [r_near]; linarith, ?_⟩
    rw [Set.disjoint_left]; rintro _ hZ ⟨p, hp, rfl⟩
    have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(p_max.1 : Euc 2)‖ := hp_max hZ
    have hp' : r_near ≤ ‖(p.1 : Euc 2)‖ := hp
    dsimp only [r_near] at hp'
    linarith [le_max_right r_lo ‖(p_max.1 : Euc 2)‖]
  · refine ⟨(r_lo + 1) / 2, by linarith, by linarith, ?_⟩
    rw [Set.disjoint_left]; rintro _ hZ ⟨p, _, rfl⟩; exact hne ⟨p, hZ⟩

/-- **Tubular Injectivity from Core Injectivity (`swFinalGroupA5_exists_injOn_tubular_of_coreInj`)**:
For ANY `C : SmoothCap4D b` and compact `K_u : Set ClosedD2` with `Set.InjOn C.disc.core K_u`,
there exists `ε ∈ (0, 1]` such that `C.disc.framing` is globally injective on
`{p : StandardHandle | p.1 ∈ K_u ∧ ‖p.2‖ ≤ ε}`! -/
theorem swFinalGroupA5_exists_injOn_tubular_of_coreInj
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {K_u : Set ClosedD2} (hKu : IsCompact K_u) (hCore_inj : Set.InjOn C.disc.core K_u) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      Set.InjOn C.disc.framing {p : StandardHandle | p.1 ∈ K_u ∧ ‖(p.2 : Euc 2)‖ ≤ ε} := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hLoc (u : ClosedD2) : ∃ r_u : ℝ, 0 < r_u ∧
      Set.InjOn C.disc.framing (Metric.ball u r_u ×ˢ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) r_u) := by
    obtain ⟨V, hV, hVinj⟩ := C.disc.locally_injective (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨r_u, hr0, hrsub⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨r_u, hr0, hVinj.mono fun p hp => hrsub ?_⟩
    exact Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2))
  choose r_u hr_pos hr_inj using hLoc
  obtain ⟨t, ht⟩ := hKu.elim_nhds_subcover (fun u => Metric.ball u (r_u u / 2))
    fun u _ => Metric.ball_mem_nhds u (half_pos (hr_pos u))
  by_cases hte : t.Nonempty
  · let r_min : ℝ := t.inf' hte fun u => r_u u / 2
    have hrmin_pos : 0 < r_min := (Finset.lt_inf'_iff hte).mpr fun u _ => half_pos (hr_pos u)
    have hNear_inj : ∀ p₁ p₂ : StandardHandle, p₁.1 ∈ K_u → p₂.1 ∈ K_u →
        dist p₁.1 p₂.1 < r_min → ‖(p₁.2 : Euc 2)‖ < r_min → ‖(p₂.2 : Euc 2)‖ < r_min →
        C.disc.framing p₁ = C.disc.framing p₂ → p₁ = p₂ := by
      intro p₁ p₂ hp1K _ hd h1v h2v hEq
      rcases Set.mem_iUnion₂.mp (ht.2 hp1K) with ⟨u, hut, hp1u⟩
      have hru_le : r_min ≤ r_u u / 2 := Finset.inf'_le (fun w => r_u w / 2) hut
      have h1in : p₁ ∈ Metric.ball u (r_u u) ×ˢ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) (r_u u) := by
        refine ⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hp1u) (half_lt_self (hr_pos u))), ?_⟩
        rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]; linarith [hr_pos u]
      have h2in : p₂ ∈ Metric.ball u (r_u u) ×ˢ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) (r_u u) := by
        refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
        · calc dist p₂.1 u ≤ dist p₂.1 p₁.1 + dist p₁.1 u := dist_triangle _ _ _
            _ = dist p₁.1 p₂.1 + dist p₁.1 u := by rw [dist_comm p₂.1 p₁.1]
            _ < r_u u / 2 + r_u u / 2 := add_lt_add (hd.trans_le hru_le) (Metric.mem_ball.mp hp1u)
            _ = r_u u := add_halves _
        · rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]; linarith [hr_pos u]
      exact hr_inj u h1in h2in hEq
    let A : Set StandardHandle := K_u ×ˢ Set.univ
    let Bad : Set (StandardHandle × StandardHandle) :=
      (A ×ˢ A) ∩ {q | r_min ≤ dist q.1.1 q.2.1 ∧ C.disc.framing q.1 = C.disc.framing q.2}
    have hBad_cpt : IsCompact Bad := ((hKu.prod isCompact_univ).prod (hKu.prod isCompact_univ)).inter_right <|
      (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd))).inter
        (isClosed_eq (C.disc.framing.continuous.comp continuous_fst) (C.disc.framing.continuous.comp continuous_snd))
    let φ : StandardHandle × StandardHandle → ℝ := fun q => max ‖(q.1.2 : Euc 2)‖ ‖(q.2.2 : Euc 2)‖
    have hφ_cont : Continuous φ :=
      ((continuous_subtype_val.comp continuous_snd).comp continuous_fst).norm.max
        ((continuous_subtype_val.comp continuous_snd).comp continuous_snd).norm
    by_cases hne : Bad.Nonempty
    · obtain ⟨q₀, hq₀, hmin⟩ := hBad_cpt.exists_isMinOn hne hφ_cont.continuousOn
      have hpos : 0 < φ q₀ := by
        by_contra hle; push Not at hle
        have h1 : (q₀.1.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (norm_nonneg _))
        have h2 : (q₀.2.2 : Euc 2) = 0 := norm_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (norm_nonneg _))
        have hq1 : q₀.1 = (q₀.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext h1)
        have hq2 : q₀.2 = (q₀.2.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext h2)
        have hEq : C.disc.core q₀.1.1 = C.disc.core q₀.2.1 := by
          have h := hq₀.2.2; rw [hq1, hq2] at h; exact h
        have huEq := hCore_inj hq₀.1.1.1 hq₀.1.2.1 hEq
        have hd0 : dist q₀.1.1 q₀.2.1 = 0 := by rw [huEq, dist_self]
        linarith [hq₀.2.1]
      let ε : ℝ := min 1 (min (r_min / 2) (φ q₀ / 2))
      have hε0 : 0 < ε := lt_min zero_lt_one (lt_min (half_pos hrmin_pos) (half_pos hpos))
      refine ⟨ε, hε0, min_le_left _ _, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
      by_cases hd : dist p₁.1 p₂.1 < r_min
      · exact hNear_inj p₁ p₂ hp₁.1 hp₂.1 hd
          (hp₁.2.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrmin_pos)))
          (hp₂.2.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrmin_pos))) hEq
      · push Not at hd
        have hmem : (p₁, p₂) ∈ Bad := ⟨⟨⟨hp₁.1, trivial⟩, ⟨hp₂.1, trivial⟩⟩, hd, hEq⟩
        have hle : φ q₀ ≤ φ (p₁, p₂) := hmin hmem
        have hmax : φ (p₁, p₂) ≤ φ q₀ / 2 := max_le (hp₁.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
          (hp₂.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
        linarith
    · refine ⟨min 1 (r_min / 2), lt_min zero_lt_one (half_pos hrmin_pos), min_le_left _ _, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
      by_cases hd : dist p₁.1 p₂.1 < r_min
      · exact hNear_inj p₁ p₂ hp₁.1 hp₂.1 hd
          (hp₁.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrmin_pos)))
          (hp₂.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hrmin_pos))) hEq
      · exact (hne ⟨(p₁, p₂), ⟨⟨⟨hp₁.1, trivial⟩, ⟨hp₂.1, trivial⟩⟩, le_of_not_gt hd, hEq⟩⟩).elim
  · rw [Finset.not_nonempty_iff_eq_empty] at hte; subst hte
    refine ⟨1, zero_lt_one, le_rfl, fun p₁ hp₁ => ?_⟩
    have := ht.2 hp₁.1; simp at this

/-- Helper constructing the radially-thinned cap `C'` from `swFPatchRadScale ε r_in r_fix`. -/
private def swFinalGroupA5_mkRadThinnedCap
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {ε r_in r_fix : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrin0 : 0 < r_in) (hrlt : r_in < r_fix) (hrfix1 : r_fix < 1) :
    SmoothCap4D b := by
  let ρ : Euc 2 → ℝ := fun u =>
    ε + (1 - ε) * Real.smoothTransition ((‖u‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
  have hρ_bd (u : Euc 2) : 0 < ρ u ∧ ρ u ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
  have hρ_fix (u : Euc 2) (hu : r_fix ≤ ‖u‖) : ρ u = 1 := by
    have hden : 0 < r_fix ^ 2 - r_in ^ 2 := by nlinarith
    have hge : 1 ≤ (‖u‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2) :=
      (one_le_div hden).mpr (by nlinarith [norm_nonneg u])
    dsimp only [ρ]; rw [Real.smoothTransition.one_of_one_le hge]; ring
  let S := swFPatchRadScale ε r_in r_fix
  let fExt : Euc4 → M := C.disc.extMap ∘ S
  have hfExt_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fExt :=
    C.disc.contMDiff_extMap.comp (swFPatchRadScale_contDiff ε r_in r_fix).contMDiff
  have hSp (p : StandardHandle) : ∃ q : StandardHandle, q.1 = p.1 ∧ S (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle := (p.1, ⟨ρ p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd p.1.1).1.le]
      nlinarith [(hρ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    exact ⟨q, rfl, by simp [S, swFPatchRadScale, ρ, handleToEuc4, q, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4]⟩
  have hbij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (fExt (handleToEuc4 p)) ∘ fExt) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, _, hSq⟩ := hSp p
    have hD1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap)
        (S (handleToEuc4 p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (S (handleToEuc4 p))) ∘ C.disc.extMap) ∘ S)
      (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD1 ((swFPatchRadScale_contDiff ε r_in r_fix).differentiable (by simp) _)]
    exact (hSq ▸ C.bij_fderiv q).comp (swFPatchRadScale_bijective_fderiv hε0 hε1 (handleToEuc4 p))
  exact
    { disc :=
        { framing := ⟨fun p => fExt (handleToEuc4 p),
            hfExt_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            change C.disc.extMap (S (handleToEuc4 p.1)) = b.map p
            have h1 : ρ p.1.1.1 = 1 := hρ_fix _ (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hrfix1.le)
            have hS1 : S (handleToEuc4 p.1) = handleToEuc4 p.1 := by
              simp [S, swFPatchRadScale, ρ, handleToEuc4, euc4FstCLM, euc4SndCLM,
                euc4ToEuc2Prod_euc2ProdToEuc4, h1]
            rw [hS1, C.disc.extMap_eq, C.disc.agrees_boundary]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            obtain ⟨q, _, hSq⟩ := hSp p
            change C.disc.extMap (S (handleToEuc4 p)) ∈ L at hK
            rw [hSq, C.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
          locally_injective := fun p => by
            obtain ⟨V, hVp, hVinj⟩ := swFPatch_locally_inj_of_bijective_fderiv isOpen_univ
              (Set.mem_univ (handleToEuc4 p)) hfExt_cd.contMDiffOn (hbij p)
            refine ⟨handleToEuc4 ⁻¹' V, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hVp,
              fun x hx y hy hEq => isEmbedding_handleToEuc4.injective (hVinj hx hy hEq)⟩
          extMap := fExt
          contMDiff_extMap := hfExt_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        obtain ⟨q, hq1, hSq⟩ := hSp p
        change C.disc.extMap (S (handleToEuc4 p)) ∈ Set.range b.map at hb
        rw [hSq, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨q, by change (q.1 : Euc 2) ∈ OpenD2; rw [hq1]; exact hp, rfl⟩ hb }

/-- **Global Tubular-Collar Injectivity Thinning (`swFinalGroupA5_thinCap_global_injOn_of_coreInj_and_outerCollarInj`)**:
Given ANY `C : SmoothCap4D b`, closed `E ⊆ Euc 2`, `0 < r_c < 1`,
with 2D-core injectivity on `E` and outer-collar framing injectivity on `{r_c ≤ ‖p.1‖}`,
produces a radially thinned `C'` (preserving `core`, fixing `{r_fix ≤ ‖p.1‖}`, fiberwise inside `C`,
and bounded by any requested `ε_cap > 0` on `{‖u‖ ≤ r_near}`) satisfying
**`Set.InjOn C'.disc.extMap (handleToEuc4 '' {p | p.1.1 ∈ E})`**! -/
theorem swFinalGroupA5_thinCap_global_injOn_of_coreInj_and_outerCollarInj
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {E : Set (Euc 2)} (hE : IsClosed E) {r_c ε_cap : ℝ}
    (hrc0 : 0 < r_c) (hrc1 : r_c < 1) (hεcap : 0 < ε_cap)
    (hCore_inj : Set.InjOn C.disc.core {u : ClosedD2 | u.1 ∈ E})
    (hCol_inj : Set.InjOn C.disc.framing {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖}) :
    ∃ (ε r_near r_fix : ℝ) (C' : SmoothCap4D b),
      0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε_cap ∧ r_c < r_near ∧ r_near < r_fix ∧ r_fix < 1 ∧
      (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap (swFPatchRadScale ε r_near r_fix z)) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ p : StandardHandle, r_fix ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, ∃ v' : ClosedD2, C'.disc.framing p = C.disc.framing (p.1, v') ∧
        (‖(p.1 : Euc 2)‖ ≤ r_near → v'.1 = ε • p.2.1)) ∧
      Set.InjOn C'.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let K_in : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ E ∧ ‖(u : Euc 2)‖ ≤ r_c}
  have hKin_cpt : IsCompact K_in :=
    ((hE.preimage continuous_subtype_val).inter (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact
  have hKin_bdy : Disjoint (id '' (C.disc.core '' K_in)) (Set.range b.map) := by
    rw [Set.image_id, Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hb
    exact Set.disjoint_left.mp C.open_disj_bdy
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (hu.2.trans_lt hrc1), rfl⟩ hb
  obtain ⟨r_near, hrc_lt, hrnear1, hDisj_core_col⟩ :=
    swFinalGroupA5_exists_rnear_disj_bdyCollar C id continuous_id hKin_cpt hKin_bdy hrc1
  rw [Set.image_id] at hDisj_core_col
  let K_near : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ E ∧ ‖(u : Euc 2)‖ ≤ r_near}
  have hKnear_cpt : IsCompact K_near :=
    ((hE.preimage continuous_subtype_val).inter (isClosed_le continuous_subtype_val.norm continuous_const)).isCompact
  obtain ⟨ε₁, hε10, hε11, hInj_near⟩ :=
    swFinalGroupA5_exists_injOn_tubular_of_coreInj C hKnear_cpt (hCore_inj.mono fun _ h => h.1)
  have hCol_cl : IsClosed (C.disc.framing '' {p : StandardHandle | r_near ≤ ‖(p.1 : Euc 2)‖}) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      C.disc.framing.continuous).isClosed
  obtain ⟨ε₂, hε20, _, hDisj_tube_col⟩ :=
    swFinalGroupA5_exists_eps_tube_disj_closed C hKin_cpt hCol_cl hDisj_core_col
  let ε : ℝ := min (min ε₁ ε₂) (min 1 ε_cap)
  have hε0 : 0 < ε := lt_min (lt_min hε10 hε20) (lt_min zero_lt_one hεcap)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let r_fix : ℝ := (r_near + 1) / 2
  have hrin0 : 0 < r_near := hrc0.trans hrc_lt
  have hrlt : r_near < r_fix := by dsimp [r_fix]; linarith
  have hrfix1 : r_fix < 1 := by dsimp [r_fix]; linarith
  let C' := swFinalGroupA5_mkRadThinnedCap C hε0 hε1 hrin0 hrlt hrfix1
  let ρ : Euc 2 → ℝ := fun u =>
    ε + (1 - ε) * Real.smoothTransition ((‖u‖ ^ 2 - r_near ^ 2) / (r_fix ^ 2 - r_near ^ 2))
  have hρ_bd (u : Euc 2) : 0 < ρ u ∧ ρ u ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - r_near ^ 2) / (r_fix ^ 2 - r_near ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - r_near ^ 2) / (r_fix ^ 2 - r_near ^ 2))
    dsimp only [ρ]; exact ⟨by nlinarith, by nlinarith⟩
  have hρ_in (u : Euc 2) (hu : ‖u‖ ≤ r_near) : ρ u = ε := by
    have hden : 0 < r_fix ^ 2 - r_near ^ 2 := by nlinarith
    have hle : (‖u‖ ^ 2 - r_near ^ 2) / (r_fix ^ 2 - r_near ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hden.le
    dsimp only [ρ]; rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hρ_fix (u : Euc 2) (hu : r_fix ≤ ‖u‖) : ρ u = 1 := by
    have hden : 0 < r_fix ^ 2 - r_near ^ 2 := by nlinarith
    have hge : 1 ≤ (‖u‖ ^ 2 - r_near ^ 2) / (r_fix ^ 2 - r_near ^ 2) :=
      (one_le_div hden).mpr (by nlinarith [norm_nonneg u])
    dsimp only [ρ]; rw [Real.smoothTransition.one_of_one_le hge]; ring
  have hFib (p : StandardHandle) :
      ∃ v' : ClosedD2, v'.1 = ρ p.1.1 • p.2.1 ∧ C'.disc.framing p = C.disc.framing (p.1, v') := by
    let v' : ClosedD2 := ⟨ρ p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ_bd p.1.1).1.le]
      nlinarith [(hρ_bd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    refine ⟨v', rfl, ?_⟩
    change C.disc.extMap (swFPatchRadScale ε r_near r_fix (handleToEuc4 p)) = C.disc.framing (p.1, v')
    rw [← C.disc.extMap_eq (p.1, v')]
    congr 1; simp [swFPatchRadScale, ρ, handleToEuc4, v', euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨ε, r_near, r_fix, C', hε0, hε1, (min_le_right _ _).trans (min_le_right _ _), hrc_lt, hrlt, hrfix1,
    fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨v', hv', hF⟩ := hFib (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    change C'.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = C.disc.core u
    rw [hF]; have hv0 : v' = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by simp [hv'])
    rw [hv0]; rfl
  · intro p hp
    obtain ⟨v', hv', hF⟩ := hFib p
    rw [hF]; have hv1 : v' = p.2 := Subtype.ext (by rw [hv', hρ_fix p.1.1 hp, one_smul])
    rw [hv1]
  · intro p
    obtain ⟨v', hv', hF⟩ := hFib p
    exact ⟨v', hF, fun hle => by rw [hv', hρ_in p.1.1 hle]⟩
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [C'.disc.extMap_eq, C'.disc.extMap_eq] at hEq
    obtain ⟨v₁, hv₁, hF₁⟩ := hFib p₁
    obtain ⟨v₂, hv₂, hF₂⟩ := hFib p₂
    rw [hF₁, hF₂] at hEq
    have hVnorm (p : StandardHandle) (v' : ClosedD2) (hv : v'.1 = ρ p.1.1 • p.2.1) (hle : ‖(p.1 : Euc 2)‖ ≤ r_near) :
        ‖(v' : Euc 2)‖ ≤ ε := by
      rw [hv, hρ_in p.1.1 hle, norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.mp p.2.2)
    have hEq_of_pair (hp : (p₁.1, v₁) = (p₂.1, v₂)) : handleToEuc4 p₁ = handleToEuc4 p₂ := by
      have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hp).1
      have h2v : ρ p₁.1.1 • p₁.2.1 = ρ p₂.1.1 • p₂.2.1 := by
        rw [← hv₁, ← hv₂]; exact congrArg (fun q : StandardHandle => (q.2 : Euc 2)) hp
      rw [h1] at h2v
      have h2 : p₁.2 = p₂.2 := Subtype.ext (smul_right_injective (Euc 2) (hρ_bd p₂.1.1).1.ne' h2v)
      rw [Prod.ext h1 h2]
    by_cases h1n : ‖(p₁.1 : Euc 2)‖ ≤ r_near
    · by_cases h2n : ‖(p₂.1 : Euc 2)‖ ≤ r_near
      · exact hEq_of_pair <| @hInj_near (p₁.1, v₁)
          ⟨⟨hp₁, h1n⟩, (hVnorm p₁ v₁ hv₁ h1n).trans ((min_le_left _ _).trans (min_le_left _ _))⟩
          (p₂.1, v₂)
          ⟨⟨hp₂, h2n⟩, (hVnorm p₂ v₂ hv₂ h2n).trans ((min_le_left _ _).trans (min_le_left _ _))⟩ hEq
      · push Not at h2n
        by_cases h1c : r_c ≤ ‖(p₁.1 : Euc 2)‖
        · exact hEq_of_pair <| @hCol_inj (p₁.1, v₁) h1c (p₂.1, v₂) (hrc_lt.trans h2n).le hEq
        · exfalso
          exact Set.disjoint_left.mp hDisj_tube_col
            ⟨(p₁.1, v₁), ⟨⟨hp₁, (not_le.mp h1c).le⟩,
              (hVnorm p₁ v₁ hv₁ h1n).trans ((min_le_left _ _).trans (min_le_right _ _))⟩, rfl⟩
            ⟨(p₂.1, v₂), h2n.le, hEq.symm⟩
    · push Not at h1n
      by_cases h2c : r_c ≤ ‖(p₂.1 : Euc 2)‖
      · exact hEq_of_pair <| @hCol_inj (p₁.1, v₁) (hrc_lt.trans h1n).le (p₂.1, v₂) h2c hEq
      · exfalso
        have h2n : ‖(p₂.1 : Euc 2)‖ ≤ r_near := (not_le.mp h2c).le.trans hrc_lt.le
        exact Set.disjoint_left.mp hDisj_tube_col
          ⟨(p₂.1, v₂), ⟨⟨hp₂, (not_le.mp h2c).le⟩,
            (hVnorm p₂ v₂ hv₂ h2n).trans ((min_le_left _ _).trans (min_le_right _ _))⟩, rfl⟩
          ⟨(p₁.1, v₁), h1n.le, hEq⟩

/-- **Self-Hit-Safe Multi-Crossing Replacement with Automatic `#9 hC_inj` (`swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj`)**:
Combines `swFinalGroupA5_thinCap_global_injOn_of_coreInj_and_outerCollarInj` with
`SwFinal_GroupA0.swFinalGroupA0_source_local_fullFrame_push_selfHitSafe` & `piecewise_injOn_puncturedBase`:
requires ZERO `Disjoint (S i) (range b.map)` (100% self-hit safe!) and ONLY 2D-core separation +
outer-collar injectivity, outputting a pushed cap `D` ALREADY satisfying **`#9 hC_inj`** on `E_punc`
AND fiberwise native-collar containment inside `C₀` on `r_c ≤ ‖p.1‖`! -/
theorem swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj
    {L : Set M} {b : FramedDiskBoundary M L} (C₀ : SmoothCap4D b)
    {n : ℕ} (c : Fin n → Euc 2) (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    {r_c : ℝ} (hrc0 : 0 < r_c) (hrc1 : r_c < 1)
    (hIn_rc : ∀ i, ‖c i‖ + 2 * a i < r_c)
    (hSep : Pairwise fun i j : Fin n => Disjoint (Metric.ball (c i) (2 * a i)) (Metric.ball (c j) (2 * a j)))
    {E_punc : Set (Euc 2)} (hE_cl : IsClosed E_punc)
    (hCore_inj_half : Set.InjOn C₀.disc.core {u : ClosedD2 | ∀ i, a i / 2 ≤ ‖u.1 - c i‖})
    (hCore_inj_in : ∀ i, Set.InjOn C₀.disc.core {u : ClosedD2 | u.1 ∈ E_punc ∧ ‖u.1 - c i‖ ≤ a i})
    (hCol_inj : Set.InjOn C₀.disc.framing {p : StandardHandle | r_c ≤ ‖(p.1 : Euc 2)‖})
    (S : Fin n → Set M) (Φ : Fin n → SmoothDiffeo4D M) (hClosed : ∀ i, IsClosed (S i))
    (hCleanK : ∀ i, Disjoint (S i) L)
    (hFix : ∀ i x, x ∉ S i → Φ i x = x)
    (hAnn : ∀ i (x : ClosedD2), a i / 2 ≤ ‖x.1 - c i‖ → ‖x.1 - c i‖ ≤ a i → C₀.disc.core x ∉ S i)
    (hPush_bdy : ∀ i (x : ClosedD2), ‖x.1 - c i‖ < a i → Φ i (C₀.disc.core x) ∉ Set.range b.map)
    (hCore_in_away : ∀ i, Disjoint
      (Φ i '' (C₀.disc.core '' {u : ClosedD2 | u.1 ∈ E_punc ∧ ‖u.1 - c i‖ ≤ a i / 2}))
      (C₀.disc.core '' {u : ClosedD2 | u.1 ∈ E_punc ∧ a i ≤ ‖u.1 - c i‖}))
    (hCore_in_pw : Pairwise fun i j : Fin n => Disjoint
      (Φ i '' (C₀.disc.core '' {u : ClosedD2 | u.1 ∈ E_punc ∧ ‖u.1 - c i‖ ≤ a i / 2}))
      (Φ j '' (C₀.disc.core '' {u : ClosedD2 | u.1 ∈ E_punc ∧ ‖u.1 - c j‖ ≤ a j / 2})))
    (limit : Fin n → ℝ) (hlim : ∀ i, 0 < limit i) :
    ∃ (D : SmoothCap4D b) (ρ_eff : Fin n → ℝ),
      (∀ i, 0 < ρ_eff i ∧ ρ_eff i ≤ 1 ∧ ρ_eff i ≤ limit i) ∧
      (∀ i (p : StandardHandle), ‖p.1.1 - c i‖ < a i →
        D.disc.framing p = Φ i (C₀.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ_eff i • p.2.1)))) ∧
      (∀ i (x : ClosedD2), ‖x.1 - c i‖ < a i → D.disc.core x = Φ i (C₀.disc.core x)) ∧
      (∀ x : ClosedD2, (∀ i, a i ≤ ‖x.1 - c i‖) → D.disc.core x = C₀.disc.core x) ∧
      (∀ p : StandardHandle, (∀ i, a i ≤ ‖p.1.1 - c i‖) →
        ∃ v' : ClosedD2, D.disc.framing p = C₀.disc.framing (p.1, v')) ∧
      (∀ p : StandardHandle, r_c ≤ ‖p.1.1‖ →
        ∃ v' : ClosedD2, D.disc.framing p = C₀.disc.framing (p.1, v')) ∧
      Set.InjOn D.disc.extMap (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let E_half : Set (Euc 2) := {u : Euc 2 | ∀ i : Fin n, a i / 2 ≤ ‖u - c i‖}
  have hEhalf_cl : IsClosed E_half := by
    rw [show E_half = ⋂ i : Fin n, {u : Euc 2 | a i / 2 ≤ ‖u - c i‖} by ext u; simp [E_half]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  let K_in (i : Fin n) : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ E_punc ∧ ‖u.1 - c i‖ ≤ a i / 2}
  let K_away (i : Fin n) : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ E_punc ∧ a i ≤ ‖u.1 - c i‖}
  let K_ball (i : Fin n) : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ E_punc ∧ ‖u.1 - c i‖ ≤ a i}
  let K_ann (i : Fin n) : Set ClosedD2 := {u : ClosedD2 | a i / 2 ≤ ‖u.1 - c i‖ ∧ ‖u.1 - c i‖ ≤ a i}
  have hKin_cpt (i : Fin n) : IsCompact (K_in i) :=
    ((hE_cl.preimage continuous_subtype_val).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
  have hKaway_cpt (i : Fin n) : IsCompact (K_away i) :=
    ((hE_cl.preimage continuous_subtype_val).inter
      (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm))).isCompact
  have hKball_cpt (i : Fin n) : IsCompact (K_ball i) :=
    ((hE_cl.preimage continuous_subtype_val).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
  have hKann_cpt (i : Fin n) : IsCompact (K_ann i) :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).inter
      (isClosed_le ((continuous_subtype_val.sub continuous_const).norm) continuous_const)).isCompact
  -- Step 1: Collect finite compactness thresholds `r_bdy ∈ (r_c, 1)` & `ε_cap ∈ (0, 1]` before thinning `C₀`.
  choose r_bdy hr_bdy_lo hr_bdy_1 hDisj_bdy using fun i : Fin n =>
    swFinalGroupA5_exists_rnear_disj_bdyCollar C₀ (Φ i) (Φ i).continuous (hKin_cpt i) (by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ hb
      exact hPush_bdy i u (hu.2.trans_lt (half_lt_self (ha i))) hb) hrc1
  let r_max : ℝ := if hne : (Finset.univ : Finset (Fin n)).Nonempty then
      max r_c (Finset.univ.sup' hne r_bdy) else r_c
  have hrmax_ge : r_c ≤ r_max := by dsimp [r_max]; split_ifs; exact le_max_left _ _; exact le_rfl
  have hrmax_lt1 : r_max < 1 := by
    dsimp [r_max]; split_ifs with hne
    · exact max_lt hrc1 ((Finset.sup'_lt_iff hne).mpr fun i _ => hr_bdy_1 i)
    · exact hrc1
  have hrbdy_le (i : Fin n) : r_bdy i ≤ r_max := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
    dsimp only [r_max]; simp only [hne, ↓reduceDIte]
    exact (Finset.le_sup' r_bdy (Finset.mem_univ i)).trans (le_max_right _ _)
  choose ε_in hεin0 _ hInj_ball using fun i : Fin n =>
    swFinalGroupA5_exists_injOn_tubular_of_coreInj C₀ (hKball_cpt i) (hCore_inj_in i)
  choose ε_ann hεann0 _ hDisj_ann using fun i : Fin n =>
    swFinalGroupA5_exists_eps_tube_disj_closed C₀ (hKann_cpt i) (hClosed i)
      (by rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hS; exact hAnn i u hu.1 hu.2 hS)
  choose ε_aw hεaw0 _ hDisj_aw using fun i : Fin n =>
    swFinalGroupA5_exists_eps_twoTubes_disj C₀ (Φ i) id (Φ i).continuous continuous_id
      (hKin_cpt i) (hKaway_cpt i) (by simpa only [Set.image_id] using hCore_in_away i)
  choose ε_bdy hεbdy0 _ hDisj_bdy_t using fun i : Fin n =>
    swFinalGroupA5_exists_eps_tube_disj_closed C₀ (hKin_cpt i)
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        C₀.disc.framing.continuous).image (Φ i).toHomeomorph.symm.continuous).isClosed (by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, hEq⟩
        have hyE : Φ i (C₀.disc.core u) = y := by rw [← hEq]; exact (Φ i).toHomeomorph.apply_symm_apply y
        exact Set.disjoint_left.mp (hDisj_bdy i) ⟨_, ⟨u, hu, rfl⟩, hyE⟩ hy)
  have hPW_ex (p : {p : Fin n × Fin n // p.1 ≠ p.2}) :=
    swFinalGroupA5_exists_eps_twoTubes_disj C₀ (Φ p.1.1) (Φ p.1.2) (Φ p.1.1).continuous (Φ p.1.2).continuous
      (hKin_cpt p.1.1) (hKin_cpt p.1.2) (hCore_in_pw p.2)
  choose ε_pw hεpw0 _ hDisj_pw using hPW_ex
  let S_eps : Finset ℝ := ({1} : Finset ℝ) ∪
    (Finset.univ.image ε_in) ∪ (Finset.univ.image ε_ann) ∪
    (Finset.univ.image ε_aw) ∪ (Finset.univ.image ε_bdy) ∪
    (Finset.univ.image fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => ε_pw p)
  have hSeps_ne : S_eps.Nonempty := ⟨1, by simp [S_eps]⟩
  have hSeps_pos : ∀ s ∈ S_eps, 0 < s := by
    intro s hs
    simp only [S_eps, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with (((((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨p, rfl⟩)
    · exact zero_lt_one
    · exact hεin0 i
    · exact hεann0 i
    · exact hεaw0 i
    · exact hεbdy0 i
    · exact hεpw0 p
  let ε_cap : ℝ := S_eps.min' hSeps_ne
  have hεcap0 : 0 < ε_cap := hSeps_pos _ (Finset.min'_mem S_eps hSeps_ne)
  have hεcap_in (i : Fin n) : ε_cap ≤ ε_in i := Finset.min'_le _ _ (by simp [S_eps])
  have hεcap_ann (i : Fin n) : ε_cap ≤ ε_ann i := Finset.min'_le _ _ (by simp [S_eps])
  have hεcap_aw (i : Fin n) : ε_cap ≤ ε_aw i := Finset.min'_le _ _ (by simp [S_eps])
  have hεcap_bdy (i : Fin n) : ε_cap ≤ ε_bdy i := Finset.min'_le _ _ (by simp [S_eps])
  have hεcap_pw {i j : Fin n} (hij : i ≠ j) : ε_cap ≤ ε_pw ⟨(i, j), hij⟩ :=
    Finset.min'_le _ _ (by simp [S_eps])
  -- Step 2: Radially thin `C₀ → C₀'` with `r_max < r_near < r_fix < 1` and `ε ≤ ε_cap`.
  obtain ⟨ε, r_near, r_fix, C₀', hε0, hε1, hε_le_cap, hrmax_lt, _, _, hC₀'_ext, hC₀'_core, _, hC₀'_fib, hC₀'_inj_half⟩ :=
    swFinalGroupA5_thinCap_global_injOn_of_coreInj_and_outerCollarInj C₀ hEhalf_cl
      (hrc0.trans_le hrmax_ge) hrmax_lt1 hεcap0 hCore_inj_half
      (hCol_inj.mono fun _ hp => hrmax_ge.trans hp)
  have hBall_lt_rnear (i : Fin n) (u : Euc 2) (hu : ‖u - c i‖ < 2 * a i) : ‖u‖ < r_near := by
    have htri := norm_add_le (u - c i) (c i); rw [sub_add_cancel] at htri
    linarith [hIn_rc i, hrmax_ge, hrmax_lt]
  -- Step 3: Self-hit-safe multi-push on `C₀'` via `SwFinal_GroupA0`!
  obtain ⟨D, ρ, scaleF, hρ, hScale, hD_in, hD_out, hD_ci, hD_co, _, _⟩ :=
    swFinalGroupA0_source_local_fullFrame_push_selfHitSafe C₀' c a ha
      (fun i x hx => mem_ball_zero_iff.mpr (by
        have h1 : ‖x - c i‖ < 2 * a i := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        exact (hBall_lt_rnear i x h1).trans (by linarith)))
      hSep S Φ hClosed hCleanK hFix
      (fun i x h1 h2 => by rw [hC₀'_core x]; exact hAnn i x h1 h2)
      (fun i x hx => by rw [hC₀'_core x]; exact hPush_bdy i x hx)
      limit hlim
  have hBall_sep_dist {i j : Fin n} (hij : i ≠ j) {u : Euc 2} (hu : ‖u - c j‖ < a j) : a i < ‖u - c i‖ := by
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp (hSep hij)
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha i]))
      (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ha j]))
  have hC₀'_on_near (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ r_near) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
      C₀'.disc.extMap (euc2ProdToEuc4 (p.1.1, s • p.2.1)) =
        C₀.disc.extMap (euc2ProdToEuc4 (p.1.1, (ε * s) • p.2.1)) := by
    let p_s : StandardHandle := (p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    obtain ⟨v', hv'F, hv'eq⟩ := hC₀'_fib p_s
    change C₀'.disc.extMap (handleToEuc4 p_s) = _
    rw [C₀'.disc.extMap_eq, hv'F, ← C₀.disc.extMap_eq, handleToEuc4, hv'eq hp]
    congr 1; simp [p_s, mul_smul]
  have hD_in_eq (i : Fin n) (p : StandardHandle) (hp : ‖p.1.1 - c i‖ < a i) :
      D.disc.framing p = Φ i (C₀.disc.extMap (euc2ProdToEuc4 (p.1.1, (ε * ρ i) • p.2.1))) := by
    rw [hD_in i p hp, hC₀'_on_near p (hBall_lt_rnear i p.1.1 (by linarith [ha i])).le (ρ i) (hρ i).1 (hρ i).2.1]
  have hD_ann_fix (i : Fin n) (p : StandardHandle) (hlo : a i / 2 ≤ ‖p.1.1 - c i‖) (hhi : ‖p.1.1 - c i‖ < a i) :
      D.disc.framing p = C₀'.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ i • p.2.1)) := by
    rw [hD_in i p hhi]
    have hns : C₀'.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ i • p.2.1)) ∉ S i := by
      rw [hC₀'_on_near p (hBall_lt_rnear i p.1.1 (by linarith [ha i])).le (ρ i) (hρ i).1 (hρ i).2.1]
      have hvn : ‖(ε * ρ i) • p.2.1‖ ≤ ε := by
        rw [norm_smul, Real.norm_of_nonneg (mul_pos hε0 (hρ i).1).le]
        have hm : ε * ρ i ≤ ε := mul_le_of_le_one_right hε0.le (hρ i).2.1
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
      let q : StandardHandle := (p.1, ⟨(ε * ρ i) • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans hε1)⟩)
      change C₀.disc.extMap (handleToEuc4 q) ∉ S i; rw [C₀.disc.extMap_eq]
      exact Set.disjoint_left.mp (hDisj_ann i) ⟨q, ⟨⟨hlo, hhi.le⟩, hvn.trans (hε_le_cap.trans (hεcap_ann i))⟩, rfl⟩
    exact hFix i _ hns
  have hD_in_tube (i : Fin n) (p : StandardHandle) (hpE : p.1.1 ∈ E_punc) (hhi : ‖p.1.1 - c i‖ ≤ a i / 2) :
      D.disc.framing p ∈ Φ i '' (C₀.disc.framing '' {q : StandardHandle | q.1 ∈ K_in i ∧ ‖(q.2 : Euc 2)‖ ≤ ε}) := by
    have hlt : ‖p.1.1 - c i‖ < a i := hhi.trans_lt (half_lt_self (ha i))
    have hvn : ‖(ε * ρ i) • p.2.1‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg (mul_pos hε0 (hρ i).1).le]
      have hm : ε * ρ i ≤ ε := mul_le_of_le_one_right hε0.le (hρ i).2.1
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    let q : StandardHandle := (p.1, ⟨(ε * ρ i) • p.2.1, mem_closedBall_zero_iff.mpr (hvn.trans hε1)⟩)
    refine ⟨C₀.disc.framing q, ⟨q, ⟨⟨hpE, hhi⟩, hvn⟩, rfl⟩, ?_⟩
    rw [hD_in_eq i p hlt, ← C₀.disc.extMap_eq q]; rfl
  -- Step 4: Discharge `hInj_out`, `hInj_in`, `hDisj_in_out`, `hDisj_in_pw` for `SwFinal_GroupA0.piecewise_injOn`!
  have hInj_out : Set.InjOn C₀'.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ∀ i, a i ≤ ‖p.1.1 - c i‖}) :=
    hC₀'_inj_half.mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, fun i => by linarith [hp.2 i, ha i], rfl⟩)
  have hInj_in (i : Fin n) : Set.InjOn C₀'.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c i‖ < a i}) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [C₀'.disc.extMap_eq, C₀'.disc.extMap_eq] at hEq
    obtain ⟨v₁, hv₁F, hv₁e⟩ := hC₀'_fib p₁
    obtain ⟨v₂, hv₂F, hv₂e⟩ := hC₀'_fib p₂
    rw [hv₁F, hv₂F] at hEq
    have h1r := (hBall_lt_rnear i p₁.1.1 (by linarith [hp₁.2, ha i])).le
    have h2r := (hBall_lt_rnear i p₂.1.1 (by linarith [hp₂.2, ha i])).le
    have h1v : ‖(v₁ : Euc 2)‖ ≤ ε_in i := by
      rw [hv₁e h1r, norm_smul, Real.norm_of_nonneg hε0.le]
      exact (mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.mp p₁.2.2)).trans (hε_le_cap.trans (hεcap_in i))
    have h2v : ‖(v₂ : Euc 2)‖ ≤ ε_in i := by
      rw [hv₂e h2r, norm_smul, Real.norm_of_nonneg hε0.le]
      exact (mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans (hε_le_cap.trans (hεcap_in i))
    have hpeq := @hInj_ball i (p₁.1, v₁) ⟨⟨hp₁.1, hp₁.2.le⟩, h1v⟩ (p₂.1, v₂) ⟨⟨hp₂.1, hp₂.2.le⟩, h2v⟩ hEq
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hpeq).1
    have h2v' : ε • p₁.2.1 = ε • p₂.2.1 := by
      rw [← hv₁e h1r, ← hv₂e h2r]; exact congrArg (fun q : StandardHandle => (q.2 : Euc 2)) hpeq
    exact congrArg handleToEuc4 (Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hε0.ne' h2v')))
  have hDisj_in_out (i : Fin n) : Disjoint
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c i‖ < a i})
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ∀ k, a k ≤ ‖p.1.1 - c k‖}) := by
    rw [Set.disjoint_left]; rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
    by_cases h1h : a i / 2 ≤ ‖p₁.1.1 - c i‖
    · rw [hD_ann_fix i p₁ h1h hp₁.2, hD_out p₂ hp₂.2] at hEq
      let q₁ : StandardHandle := (p₁.1, ⟨ρ i • p₁.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ i).1.le]
        exact (mul_le_of_le_one_right (hρ i).1.le (mem_closedBall_zero_iff.mp p₁.2.2)).trans (hρ i).2.1⟩)
      let q₂ : StandardHandle := (p₂.1, ⟨scaleF p₂.1.1 • p₂.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hScale _).1.le]
        exact (mul_le_of_le_one_right (hScale _).1.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans (hScale _).2⟩)
      have hq1_in : q₁.1.1 ∈ E_half := fun k => by
        by_cases hki : k = i
        · subst hki; exact h1h
        · linarith [hBall_sep_dist hki hp₁.2, ha k]
      have hq2_in : q₂.1.1 ∈ E_half := fun k => by linarith [hp₂.2 k, ha k]
      have hqEq := hC₀'_inj_half ⟨q₁, hq1_in, rfl⟩ ⟨q₂, hq2_in, rfl⟩ hEq.symm
      have hp12 : p₁.1.1 = p₂.1.1 := by
        have := congrArg euc4FstCLM hqEq; simpa [q₁, q₂, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      linarith [hp₁.2, hp12 ▸ hp₂.2 i]
    · push Not at h1h
      have h1t := hD_in_tube i p₁ hp₁.1 h1h.le
      rw [hD_out p₂ hp₂.2] at hEq
      let q₂s : StandardHandle := (p₂.1, ⟨scaleF p₂.1.1 • p₂.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hScale _).1.le]
        exact (mul_le_of_le_one_right (hScale _).1.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans (hScale _).2⟩)
      obtain ⟨v₂, hv₂F, hv₂e⟩ := hC₀'_fib q₂s
      have hD2 : D.disc.framing p₁ = C₀.disc.framing (p₂.1, v₂) :=
        hEq.symm.trans ((C₀'.disc.extMap_eq q₂s).trans hv₂F)
      by_cases h2n : ‖(p₂.1 : Euc 2)‖ ≤ r_near
      · have hv2le : ‖(v₂ : Euc 2)‖ ≤ ε_aw i := by
          rw [hv₂e h2n, norm_smul, Real.norm_of_nonneg hε0.le]
          exact (mul_le_of_le_one_right hε0.le (mem_closedBall_zero_iff.mp q₂s.2.2)).trans
            (hε_le_cap.trans (hεcap_aw i))
        have h1m : D.disc.framing p₁ ∈ Φ i '' (C₀.disc.framing '' {q : StandardHandle | q.1 ∈ K_in i ∧ ‖(q.2 : Euc 2)‖ ≤ ε_aw i}) := by
          rcases h1t with ⟨_, ⟨q, hq, rfl⟩, hy⟩
          exact ⟨C₀.disc.framing q, ⟨q, ⟨hq.1, hq.2.trans (hε_le_cap.trans (hεcap_aw i))⟩, rfl⟩, hy⟩
        exact Set.disjoint_left.mp (hDisj_aw i) h1m ⟨_, ⟨(p₂.1, v₂), ⟨⟨hp₂.1, hp₂.2 i⟩, hv2le⟩, rfl⟩, hD2.symm⟩
      · push Not at h2n
        rcases h1t with ⟨_, ⟨q₁, ⟨hq1K, hq1v⟩, rfl⟩, hq1Eq⟩
        have hmem_symm : C₀.disc.framing q₁ ∈ (Φ i).toHomeomorph.symm ''
            (C₀.disc.framing '' {p : StandardHandle | r_bdy i ≤ ‖(p.1 : Euc 2)‖}) := by
          refine ⟨C₀.disc.framing (p₂.1, v₂), ⟨(p₂.1, v₂), (hrbdy_le i).trans (hrmax_lt.trans h2n).le, rfl⟩, ?_⟩
          rw [← hD2, ← hq1Eq]; exact (Φ i).toHomeomorph.symm_apply_apply _
        exact Set.disjoint_left.mp (hDisj_bdy_t i) ⟨q₁, ⟨hq1K, hq1v.trans (hε_le_cap.trans (hεcap_bdy i))⟩, rfl⟩ hmem_symm
  have hDisj_in_pw : Pairwise fun i j : Fin n => Disjoint
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c i‖ < a i})
      (D.disc.framing '' {p : StandardHandle | p.1.1 ∈ E_punc ∧ ‖p.1.1 - c j‖ < a j}) := by
    intro i j hij; rw [Set.disjoint_left]; rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
    by_cases h1h : a i / 2 ≤ ‖p₁.1.1 - c i‖
    · by_cases h2h : a j / 2 ≤ ‖p₂.1.1 - c j‖
      · rw [hD_ann_fix i p₁ h1h hp₁.2, hD_ann_fix j p₂ h2h hp₂.2] at hEq
        let q₁ : StandardHandle := (p₁.1, ⟨ρ i • p₁.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ i).1.le]
          exact (mul_le_of_le_one_right (hρ i).1.le (mem_closedBall_zero_iff.mp p₁.2.2)).trans (hρ i).2.1⟩)
        let q₂ : StandardHandle := (p₂.1, ⟨ρ j • p₂.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ j).1.le]
          exact (mul_le_of_le_one_right (hρ j).1.le (mem_closedBall_zero_iff.mp p₂.2.2)).trans (hρ j).2.1⟩)
        have hq1_in : q₁.1.1 ∈ E_half := fun k => by
          by_cases hki : k = i; · subst hki; exact h1h
          · linarith [hBall_sep_dist hki hp₁.2, ha k]
        have hq2_in : q₂.1.1 ∈ E_half := fun k => by
          by_cases hkj : k = j; · subst hkj; exact h2h
          · linarith [hBall_sep_dist hkj hp₂.2, ha k]
        have hqEq := hC₀'_inj_half ⟨q₁, hq1_in, rfl⟩ ⟨q₂, hq2_in, rfl⟩ hEq.symm
        have hp12 : p₁.1.1 = p₂.1.1 := by
          have := congrArg euc4FstCLM hqEq; simpa [q₁, q₂, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact Set.disjoint_left.mp (hSep hij)
          (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [hp₁.2, ha i]))
          (Metric.mem_ball.mpr (by rw [dist_eq_norm, hp12]; linarith [hp₂.2, ha j]))
      · push Not at h2h
        have h2t := hD_in_tube j p₂ hp₂.1 h2h.le
        rw [hD_ann_fix i p₁ h1h hp₁.2, hC₀'_on_near p₁ (hBall_lt_rnear i p₁.1.1 (by linarith [hp₁.2, ha i])).le
          (ρ i) (hρ i).1 (hρ i).2.1] at hEq
        have hv1le : ‖(ε * ρ i) • p₁.2.1‖ ≤ ε_aw j := by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos hε0 (hρ i).1).le]
          have hm : ε * ρ i ≤ ε := mul_le_of_le_one_right hε0.le (hρ i).2.1
          exact (mul_le_of_le_one_right (mul_pos hε0 (hρ i).1).le (mem_closedBall_zero_iff.mp p₁.2.2)).trans
            (hm.trans (hε_le_cap.trans (hεcap_aw j)))
        let q₁ : StandardHandle := (p₁.1, ⟨(ε * ρ i) • p₁.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos hε0 (hρ i).1).le]
          exact (mul_le_of_le_one_right (mul_pos hε0 (hρ i).1).le (mem_closedBall_zero_iff.mp p₁.2.2)).trans
            ((mul_le_of_le_one_right hε0.le (hρ i).2.1).trans hε1))⟩)
        have h2m : D.disc.framing p₂ ∈ Φ j '' (C₀.disc.framing '' {q : StandardHandle | q.1 ∈ K_in j ∧ ‖(q.2 : Euc 2)‖ ≤ ε_aw j}) := by
          rcases h2t with ⟨_, ⟨q, hq, rfl⟩, hy⟩
          exact ⟨C₀.disc.framing q, ⟨q, ⟨hq.1, hq.2.trans (hε_le_cap.trans (hεcap_aw j))⟩, rfl⟩, hy⟩
        exact Set.disjoint_left.mp (hDisj_aw j) h2m
          ⟨_, ⟨q₁, ⟨⟨hp₁.1, (hBall_sep_dist hij.symm hp₁.2).le⟩, hv1le⟩, rfl⟩,
           by change C₀.disc.framing q₁ = D.disc.framing p₂; rw [← C₀.disc.extMap_eq q₁]; exact hEq.symm⟩
    · push Not at h1h
      by_cases h2h : a j / 2 ≤ ‖p₂.1.1 - c j‖
      · have h1t := hD_in_tube i p₁ hp₁.1 h1h.le
        rw [hD_ann_fix j p₂ h2h hp₂.2, hC₀'_on_near p₂ (hBall_lt_rnear j p₂.1.1 (by linarith [hp₂.2, ha j])).le
          (ρ j) (hρ j).1 (hρ j).2.1] at hEq
        have hv2le : ‖(ε * ρ j) • p₂.2.1‖ ≤ ε_aw i := by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos hε0 (hρ j).1).le]
          have hm : ε * ρ j ≤ ε := mul_le_of_le_one_right hε0.le (hρ j).2.1
          exact (mul_le_of_le_one_right (mul_pos hε0 (hρ j).1).le (mem_closedBall_zero_iff.mp p₂.2.2)).trans
            (hm.trans (hε_le_cap.trans (hεcap_aw i)))
        let q₂ : StandardHandle := (p₂.1, ⟨(ε * ρ j) • p₂.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (mul_pos hε0 (hρ j).1).le]
          exact (mul_le_of_le_one_right (mul_pos hε0 (hρ j).1).le (mem_closedBall_zero_iff.mp p₂.2.2)).trans
            ((mul_le_of_le_one_right hε0.le (hρ j).2.1).trans hε1))⟩)
        have h1m : D.disc.framing p₁ ∈ Φ i '' (C₀.disc.framing '' {q : StandardHandle | q.1 ∈ K_in i ∧ ‖(q.2 : Euc 2)‖ ≤ ε_aw i}) := by
          rcases h1t with ⟨_, ⟨q, hq, rfl⟩, hy⟩
          exact ⟨C₀.disc.framing q, ⟨q, ⟨hq.1, hq.2.trans (hε_le_cap.trans (hεcap_aw i))⟩, rfl⟩, hy⟩
        exact Set.disjoint_left.mp (hDisj_aw i) h1m
          ⟨_, ⟨q₂, ⟨⟨hp₂.1, (hBall_sep_dist hij hp₂.2).le⟩, hv2le⟩, rfl⟩,
           by change C₀.disc.framing q₂ = D.disc.framing p₁; rw [← C₀.disc.extMap_eq q₂]; exact hEq⟩
      · push Not at h2h
        have h1t := hD_in_tube i p₁ hp₁.1 h1h.le
        have h2t := hD_in_tube j p₂ hp₂.1 h2h.le
        have h1m : D.disc.framing p₁ ∈ Φ i '' (C₀.disc.framing '' {q : StandardHandle | q.1 ∈ K_in i ∧ ‖(q.2 : Euc 2)‖ ≤ ε_pw ⟨(i, j), hij⟩}) := by
          rcases h1t with ⟨_, ⟨q, hq, rfl⟩, hy⟩
          exact ⟨C₀.disc.framing q, ⟨q, ⟨hq.1, hq.2.trans (hε_le_cap.trans (hεcap_pw hij))⟩, rfl⟩, hy⟩
        have h2m : D.disc.framing p₁ ∈ Φ j '' (C₀.disc.framing '' {q : StandardHandle | q.1 ∈ K_in j ∧ ‖(q.2 : Euc 2)‖ ≤ ε_pw ⟨(i, j), hij⟩}) := by
          rw [← hEq]; rcases h2t with ⟨_, ⟨q, hq, rfl⟩, hy⟩
          exact ⟨C₀.disc.framing q, ⟨q, ⟨hq.1, hq.2.trans (hε_le_cap.trans (hεcap_pw hij))⟩, rfl⟩, hy⟩
        exact Set.disjoint_left.mp (hDisj_pw ⟨(i, j), hij⟩) h1m h2m
  have hD_inj := swFinalGroupA0_piecewise_injOn_puncturedBase (C₀ := C₀') (D := D)
    (fun i => ⟨(hρ i).1, (hρ i).2.1⟩) hScale hD_in hD_out hInj_out hInj_in hDisj_in_out hDisj_in_pw
  have hD_fib_out (p : StandardHandle) (hp : ∀ i, a i ≤ ‖p.1.1 - c i‖) :
      ∃ v' : ClosedD2, D.disc.framing p = C₀.disc.framing (p.1, v') := by
    let q : StandardHandle := (p.1, ⟨scaleF p.1.1 • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hScale _).1.le]
      exact (mul_le_of_le_one_right (hScale _).1.le (mem_closedBall_zero_iff.mp p.2.2)).trans (hScale _).2⟩)
    obtain ⟨v', hv'F, _⟩ := hC₀'_fib q
    exact ⟨v', (hD_out p hp).trans ((C₀'.disc.extMap_eq q).trans hv'F)⟩
  refine ⟨D, fun i => ε * ρ i,
    fun i => ⟨mul_pos hε0 (hρ i).1, (mul_le_of_le_one_right hε0.le (hρ i).2.1).trans hε1,
      (mul_le_of_le_one_left (hρ i).1.le hε1).trans (hρ i).2.2⟩,
    hD_in_eq, fun i x hx => (hD_ci i x hx).trans (by rw [hC₀'_core]),
    fun x hx => (hD_co x hx).trans (hC₀'_core x), hD_fib_out,
    fun p hp => hD_fib_out p fun i => by
      have htri := norm_add_le (p.1.1 - c i) (c i); rw [sub_add_cancel] at htri; linarith [hIn_rc i, ha i],
    hD_inj⟩

end TubularInjectivityEngine

/-! ## Section 3: Centered `#475`/`#476` Patch Clearance & 1-Shot `#9–#11` Closure -/

section CloseFields9_10_11

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Centered `#475`/`#476` Torus-Dock Patch Clearance (`swFinalGroupA5_centeredPatch_clear_ownStage1_and_v6`)**:
Works uniformly for ANY `c₁`-centered A-partner (`c₁ = 0`) OR B-partner (`c₁ = 57/200`) torus dock
chart `Φ_sub : U_sub → M`: any point `w ∈ U_sub` with `1 < ‖euc4SndCLM w‖` (in particular
`17/16 ≤ ‖euc4SndCLM w‖`) and wall-clearance clause `((3/8 ≤ |w 1| ≤ 5/8) ∨ |w 3| ≤ 1/2)` clears
BOTH `(S1.T x.1.1).stage.toThickened.thickening` AND `v6StepDKbB Qv`! -/
theorem swFinalGroupA5_centeredPatch_clear_ownStage1_and_v6
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {U_sub : Set Euc4} {Φ_sub : Euc4 → M} {T_y : Set M} {k : Qv.Q.S.κ}
    (hΦ_mod : ∀ z ∈ U_sub, Φ_sub z ∈ T_y ↔ ‖euc4SndCLM z‖ ≤ 1)
    (hDock_otherS1 : Disjoint (Φ_sub '' U_sub) ((S1.T k).stage.toThickened.thickening \ T_y))
    (hDock_v6 : ∀ z ∈ U_sub,
      ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) →
        Φ_sub z ∉ v6StepDKbB Qv)
    {w : Euc4} (hwU : w ∈ U_sub) (hsnd : 1 < ‖euc4SndCLM w‖)
    (hw_wall : (3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8) ∨ |w 3| ≤ 1 / 2) :
    Φ_sub w ∉ (S1.T k).stage.toThickened.thickening ∧ Φ_sub w ∉ v6StepDKbB Qv := by
  refine ⟨fun hS1 => ?_, hDock_v6 w hwU (hw_wall.imp id fun h3 => ⟨hsnd, h3⟩)⟩
  have hnotT : Φ_sub w ∉ T_y := by rw [hΦ_mod w hwU]; linarith
  exact Set.disjoint_left.mp hDock_otherS1 ⟨w, hwU, rfl⟩ ⟨hS1, hnotT⟩

/-- **Single-Branch 1-Shot Closure of Verbatim Fields `#9`, `#10`, `#11` (plus optional `Z_cl`)**:
Takes ANY punctured-base-injective cap `D : SmoothCap4D (extra05E_sub25_parBdry x.1)` (e.g. from
`swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj`) that stays fiberwise inside `G.C x.1` on
`G.r_col x.1 ≤ ‖p.1‖`, clears `(S1.T x.1.1) ∪ v6StepDKbB Qv` (and optional `Z_cl`) on its punctured
2D core & `P_keep` puncture collars inside `closedBall 0 (G.r_col x.1)` (note: untouched `G.C x.1`
core is already cleared by `swFinalGroupA5_genericCore_clear_ownStage1_and_v6`!), and upgrades it
via `SwFinal_GroupA0.swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade` + native-collar
theorems to a cap `C'` closing `#9`, `#10`, `#11` verbatim while preserving `core`, `P_keep` rims
(`#17 hRim_in`), native outer collar, and punctured-base carrier inclusions! -/
theorem swFinalGroupA5_singleBranch_close_fields_9_10_11
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (x : SwFinalGroupFPosIdx Sel)
    (D : SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : ℕ} (u_p : Fin g → Euc 2) (δ_p ε_p : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ_p j) (hε0 : ∀ j, 0 < ε_p j)
    {Z_cl : Set M} (hZcl : IsClosed Z_cl)
    (hD_inj : Set.InjOn D.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}))
    (hD_col_fib : ∀ p : StandardHandle, G.r_col x.1 ≤ ‖(p.1 : Euc 2)‖ →
      ∃ v' : ClosedD2, D.disc.framing p = (G.C x.1).disc.framing (p.1, v'))
    (hCore_cl : ∀ u' : ClosedD2, (∀ j : Fin g, δ_p j ≤ ‖u'.1 - u_p j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      D.disc.core u' ∉ Z_cl)
    (hKeep_cl : ∀ (j : Fin g) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u_p j) ((1 + ε_p j) * δ_p j) →
      (∀ l : Fin g, δ_p l ≤ ‖p.1.1 - u_p l‖) → ‖p.1.1‖ ≤ G.r_col x.1 → D.disc.framing p ∉ Z_cl)
    (hCol_cl : ∀ p : StandardHandle, G.r_col x.1 ≤ ‖p.1.1‖ → D.disc.framing p ∉ Z_cl)
    (hCore_op : ∀ u' : ClosedD2, (∀ j : Fin g, δ_p j ≤ ‖u'.1 - u_p j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      D.disc.core u' ∉ (S1.T x.1.1).stage.toThickened.thickening ∧ D.disc.core u' ∉ v6StepDKbB Qv)
    (hKeep_op : ∀ (j : Fin g) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u_p j) ((1 + ε_p j) * δ_p j) →
      (∀ l : Fin g, δ_p l ≤ ‖p.1.1 - u_p l‖) → ‖p.1.1‖ ≤ G.r_col x.1 →
      D.disc.framing p ∉ (S1.T x.1.1).stage.toThickened.thickening ∧ D.disc.framing p ∉ v6StepDKbB Qv) :
    ∃ C' : SmoothCap4D (extra05E_sub25_parBdry x.1),
      (∀ u' : ClosedD2, C'.disc.core u' = D.disc.core u') ∧
      (∀ p : StandardHandle, G.r_col x.1 ≤ ‖p.1.1‖ → C'.disc.framing p = D.disc.framing p) ∧
      (∀ (j : Fin g) (q : attachingRegion),
        C'.disc.extMap (euc2ProdToEuc4 (u_p j + δ_p j • q.1.1.1, q.1.2.1)) =
          D.disc.extMap (euc2ProdToEuc4 (u_p j + δ_p j • q.1.1.1, q.1.2.1))) ∧
      C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖} ⊆
        D.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖} ∧
      Disjoint (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}) Z_cl ∧
      -- Verbatim #9 (`hC_inj`):
      Set.InjOn C'.disc.extMap
        (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖}) ∧
      -- Verbatim #10 (`hC_punc_lower`):
      Disjoint
        (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g, δ_p j ≤ ‖(p.1 : Euc 2) - u_p j‖})
        (S1.T x.1.1).stage.toThickened.thickening ∧
      -- Verbatim #11 (`hZeroWall`):
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ_p j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) := by
  let Z_open : Set M := (S1.T x.1.1).stage.toThickened.thickening ∪ v6StepDKbB Qv
  have hZopen_cl : IsClosed Z_open :=
    (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed.union (bdyV2_v6StepDKbB_isClosed Qv)
  have hCol_op : ∀ p : StandardHandle, G.r_col x.1 ≤ ‖p.1.1‖ → ‖p.1.1‖ < 1 → D.disc.framing p ∉ Z_open := by
    intro p hlo hlt hm
    obtain ⟨v', hv'⟩ := hD_col_fib p hlo
    rw [hv'] at hm
    rcases hm with hS1 | hv6
    · exact swFinalGroupA5_nativeCollar_clear_ownStage1 hFull h04A x.1 (p.1, v') hlo hlt hS1
    · exact swFinalGroupA5_nativeCollar_clear_v6StepDKbB sep G x.1 (p.1, v') hlo hlt hv6
  obtain ⟨C', hcore, hcol, hrim, hinj, hsubCl, _, hdisjCl, hdisjOp, hZeroOp⟩ :=
    swFinalGroupA0_dualGate_closedAndOpen_puncturedBase_upgrade D hZcl hZopen_cl u_p δ_p ε_p hδ0 hε0
      (G.hr_col x.1).2 hCore_cl hKeep_cl hCol_cl
      (fun u' hu hr hmem => hmem.elim (hCore_op u' hu hr).1 (hCore_op u' hu hr).2)
      (fun j p hp hE hr hmem => hmem.elim (hKeep_op j p hp hE hr).1 (hKeep_op j p hp hE hr).2)
      hCol_op hD_inj
  exact ⟨C', hcore, hcol, hrim, hsubCl, hdisjCl, hinj,
    hdisjOp.mono_right Set.subset_union_left,
    fun u' hu1 hE v hv6 => hZeroOp u' hu1 hE v (Or.inr hv6)⟩

/-- **All-Positive-Branches 1-Shot Closure of Verbatim Fields `#9`, `#10`, `#11`
(`swFinalGroupA5_allPosBranches_close_fields_9_10_11`)**:
Upgrades any `∀ x : SwFinalGroupFPosIdx Sel` family of punctured-base-injective pushed caps `D x`
directly into **`SwFinalGroupA5LocalFields sep Sel C' u δ`** (verbatim `#9 hC_inj`, `#10 hC_punc_lower`,
`#11 hZeroWall`), simultaneously clearing `Z_cl x` and preserving verbatim `#17 hRim_in`, `core`,
native outer collar, and `swFinalBasePunc C' u δ x ⊆ swFinalBasePunc D u δ x`! -/
theorem swFinalGroupA5_allPosBranches_close_fields_9_10_11
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (D : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : SwFinalGroupFPosIdx Sel → ℕ}
    (u_p : ∀ x, Fin (g x) → Euc 2) (δ_p ε_p : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ_p x j) (hε0 : ∀ x j, 0 < ε_p x j)
    (Z_cl : SwFinalGroupFPosIdx Sel → Set M) (hZcl : ∀ x, IsClosed (Z_cl x))
    (hD_inj : ∀ x, Set.InjOn (D x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ_p x j ≤ ‖(p.1 : Euc 2) - u_p x j‖}))
    (hD_col_fib : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖(p.1 : Euc 2)‖ →
      ∃ v' : ClosedD2, (D x).disc.framing p = (G.C x.1).disc.framing (p.1, v'))
    (hCore_cl : ∀ x (u' : ClosedD2), (∀ j : Fin (g x), δ_p x j ≤ ‖u'.1 - u_p x j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (D x).disc.core u' ∉ Z_cl x)
    (hKeep_cl : ∀ x (j : Fin (g x)) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u_p x j) ((1 + ε_p x j) * δ_p x j) →
      (∀ l : Fin (g x), δ_p x l ≤ ‖p.1.1 - u_p x l‖) → ‖p.1.1‖ ≤ G.r_col x.1 → (D x).disc.framing p ∉ Z_cl x)
    (hCol_cl : ∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ → (D x).disc.framing p ∉ Z_cl x)
    (hCore_op : ∀ x (u' : ClosedD2), (∀ j : Fin (g x), δ_p x j ≤ ‖u'.1 - u_p x j‖) → ‖u'.1‖ ≤ G.r_col x.1 →
      (D x).disc.core u' ∉ (S1.T x.1.1).stage.toThickened.thickening ∧ (D x).disc.core u' ∉ v6StepDKbB Qv)
    (hKeep_op : ∀ x (j : Fin (g x)) (p : StandardHandle),
      p.1.1 ∈ Metric.closedBall (u_p x j) ((1 + ε_p x j) * δ_p x j) →
      (∀ l : Fin (g x), δ_p x l ≤ ‖p.1.1 - u_p x l‖) → ‖p.1.1‖ ≤ G.r_col x.1 →
      (D x).disc.framing p ∉ (S1.T x.1.1).stage.toThickened.thickening ∧ (D x).disc.framing p ∉ v6StepDKbB Qv) :
    ∃ C' : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1),
      SwFinalGroupA5LocalFields sep Sel C' u_p δ_p ∧
      (∀ x (u' : ClosedD2), (C' x).disc.core u' = (D x).disc.core u') ∧
      (∀ x (p : StandardHandle), G.r_col x.1 ≤ ‖p.1.1‖ → (C' x).disc.framing p = (D x).disc.framing p) ∧
      (∀ x (j : Fin (g x)) (q : attachingRegion),
        (C' x).disc.extMap (euc2ProdToEuc4 (u_p x j + δ_p x j • q.1.1.1, q.1.2.1)) =
          (D x).disc.extMap (euc2ProdToEuc4 (u_p x j + δ_p x j • q.1.1.1, q.1.2.1))) ∧
      (∀ x, swFinalBasePunc C' u_p δ_p x ⊆ swFinalBasePunc D u_p δ_p x) ∧
      (∀ x, Disjoint (swFinalBasePunc C' u_p δ_p x) (Z_cl x)) := by
  classical
  choose C' hSpec using fun x =>
    swFinalGroupA5_singleBranch_close_fields_9_10_11 hFull h04A x (D x) (u_p x) (δ_p x) (ε_p x)
      (hδ0 x) (hε0 x) (hZcl x) (hD_inj x) (hD_col_fib x) (hCore_cl x) (hKeep_cl x) (hCol_cl x)
      (hCore_op x) (hKeep_op x)
  exact ⟨C',
    ⟨fun x => (hSpec x).2.2.2.2.2.1,
     fun x => (hSpec x).2.2.2.2.2.2.1,
     fun x => (hSpec x).2.2.2.2.2.2.2⟩,
    fun x => (hSpec x).1,
    fun x => (hSpec x).2.1,
    fun x => (hSpec x).2.2.1,
    fun x => (hSpec x).2.2.2.1,
    fun x => (hSpec x).2.2.2.2.1⟩

end CloseFields9_10_11

#print axioms Poincare4DModern.Core.swFinalGroupA5_nativeCollar_injOn
#print axioms Poincare4DModern.Core.swFinalGroupA5_nativeCollar_clear_ownStage1
#print axioms Poincare4DModern.Core.swFinalGroupA5_nativeCollar_clear_v6StepDKbB
#print axioms Poincare4DModern.Core.swFinalGroupA5_genericCore_clear_ownStage1_and_v6
#print axioms Poincare4DModern.Core.swFinalGroupA5_exists_injOn_tubular_of_coreInj
#print axioms Poincare4DModern.Core.swFinalGroupA5_thinCap_global_injOn_of_coreInj_and_outerCollarInj
#print axioms Poincare4DModern.Core.swFinalGroupA5_multiPush_selfHitSafe_with_hC_inj
#print axioms Poincare4DModern.Core.swFinalGroupA5_centeredPatch_clear_ownStage1_and_v6
#print axioms Poincare4DModern.Core.swFinalGroupA5_singleBranch_close_fields_9_10_11
#print axioms Poincare4DModern.Core.swFinalGroupA5_allPosBranches_close_fields_9_10_11

end Poincare4DModern.Core
