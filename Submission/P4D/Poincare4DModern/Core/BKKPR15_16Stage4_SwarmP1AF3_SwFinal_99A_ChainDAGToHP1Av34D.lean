/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_03_CanonicalQvParamsAndPoleData4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_CrossAB_BaseDisjInOut4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamBC_ExactPoleSeamAlignment4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_ConcreteIncomingTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA5_ZeroWallAndPuncLowerLocal4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Master 4-Step Non-Circular Static-Envelope DAG → `Poincare4DModern.Core.hP1A_v3` (`SwFinal_99A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99A_ChainDAGToHP1Av34D`)

Compact (`≤ 26 KB`), zero-new-reduction endgame assembly bridge locking the swarm's verified `#517`
4-step strictly acyclic quantifier order over compiled **`SwFinal_03`** + **`SwFinal_98`** +
**`SwFinal_CrossAB`** + **`SwFinal_InstCross`**:

`SwFinal_03 (tightened pure-Qv params + SwFinalCanonical08F2Good)`
`→ Step 0 (SwFinal_OutEnv): static closed Z_out_env clearing AllCores & all Stage-1 thickenings`
`→ Step 1 (InstA(Z_out_env)): concrete C + (R_src, u, δ, ε_p), 17 fields + BasePunc ⊥ Z_out_env → Z_bases`
`→ Step 2 (InstB(Z_bases)): concrete A_in₀ + existential (flipW_eff, b_pole, b_u, ρ_0, R_0, r_u_ceil, δ_ceil)`
`→ Step 3 (InstC(b_pole, R_hi, ρ_w) ⊆ Z_out_env + InstCross): aligned (A_in, A_out, b_q, b_w)`
`→ SwFinal_98.swFinal98_hP1A_v3_of_instPacks → untouched frozen Poincare4DModern.Core.hP1A_v3`!

Also exports:
- `swFinal99A_step1_Zbases_clear` (unconditional Step 1 → Step 2 `W1` `Z_bases` certificate);
- `SwFinal99AStep0Out4Pack` + `swFinal99A_out4_ZoutD4_clear` + `swFinal99A_out4_select_instCPack`
  (4-fold `(f, b) : Bool × Bool` companion selector over `SwFinal_GroupC1.W_out`);
- `swFinal99A_hP1A_v3_of_staticEnv_4step_DAG` (main 1-shot `#517` closer into `Poincare4DModern.Core.hP1A_v3`);
- `swFinal99A_hP1A_v3_of_4fold_3step_DAG` (companion 1-shot `#513` closer into `Poincare4DModern.Core.hP1A_v3`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChainDAGContracts

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-! ## Section 1: Cross-Step Closed-Obstacle Certificates (`Z_out_env` & `Z_bases`) -/

/-- Exact 5-property static closed-obstacle certificate passed from Step 0 (`SwFinal_OutEnv`) into
Step 1 (`InstA` / `SwFinal_GroupA4` `Z_user`), independent of `(b_pole, flipW, R_0, R_hi, ρ_w, A_out)`. -/
structure SwFinal99AZOutEnvClear
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Z_out_env : Set M) : Prop where
  hClosed : IsClosed Z_out_env
  hAllCores : Disjoint Z_out_env (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Set.range (G.C y).disc.core)
  hStage1 : ∀ k : Qv.Q.S.κ, Disjoint Z_out_env (S1.T k).stage.toThickened.thickening
  hParBdry : ∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
    Disjoint Z_out_env (Set.range (extra05E_sub25_parBdry y).map)
  hStage1Tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g),
    Disjoint Z_out_env ((S1.t k).torusMap j '' modelPuncturedTorus4D)

/-- Exact 3-property `SwP1Wire_03B/03C` `W1` closed-obstacle certificate passed from Step 1 (`InstA`)
into Step 2 (`InstB`). -/
structure SwFinal99AZBasesClear
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (Z_bases : Set M) : Prop where
  hClosed : IsClosed Z_bases
  hRetHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_bases
  hOpenTor : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) Z_bases

/-! ## Section 2: Step 1 (`InstA`), Step 2 (`InstB` Raw + Pole Arrival), Step 3 (`InstC + InstCross`) -/

/-- **Step 1 Contract (`SwFinal99AStep1InstAPack` — Target for `InstA` / `InstA_01`)**:
Concrete positive-branch base caps `C` + `(R_src, u, δ, ε_p)` satisfying ALL 17 fields of
`SwFinalInstAPack` (`#2–#16, #38, #39`) AND clearing Step 0's static closed `Z_out_env` (`#32`)! -/
structure SwFinal99AStep1InstAPack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (Z_out_env : Set M)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (R_src : SwFinalGroupFPosIdx Sel → ℝ)
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ) : Prop where
  hInstA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p
  hBase_clear_Zout : ∀ x : SwFinalGroupFPosIdx Sel, Disjoint (swFinalBasePunc C u δ x) Z_out_env

/-- **Step 2 Contract (`SwFinal99AStep2RawInPack` — Target for `InstB` / `InstB_02` + `SwP1Wire_03C`)**:
Concrete raw incoming tubes `A_in₀` (clearing `Z_bases`!) together with their exact existential pole
arrival data `(flipW_eff, b_pole, b_u, ρ_0, R_0, r_u_ceil, δ_ceil)` handed to Step 3 (`InstC` + `InstCross`). -/
structure SwFinal99AStep2RawInPack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool)
    (ρ_0 R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ)
    (A_in₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  hInstB_raw : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in₀
  hρ0_pos : ∀ i, 0 < ρ_0 i
  hR0_gt1 : ∀ i, 1 < R_0 i
  hR0_lt98 : ∀ i, R_0 i < 9 / 8
  hru_pos : ∀ i, 0 < r_u_ceil i
  hδc_pos : ∀ i, 0 < δ_ceil i
  hIn₀_poleRim : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
    let l := cdxAstra25_partnerBase Sel i.2
    (A_in₀ i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4
        ((swFinal03_z_p R i).1 + ρ_0 i • tgReflY2D (flipW_eff i) (tgReflX2D (b_pole i) q.1.2.1),
          R_0 i • tgReflX2D (b_u i) q.1.1.1))
  hIn₀_cylCeiling : ∀ i : Bool × S2BPuncIdx Sel,
    let l := cdxAstra25_partnerBase Sel i.2
    ∀ u' ∈ Metric.closedBall (swFinal03_z_p R i).1 (r_u_ceil i), ∀ v' : Euc 2,
      R_0 i < ‖v'‖ → ‖v'‖ ≤ R_0 i + δ_ceil i →
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u', v')) ∉ (A_in₀ i).F '' cdx25B_annulus

/-- **Step 3 Contract (`SwFinal99AStep3OutAndCrossPack` — Target for `InstC` + `SwFinal_InstCross`)**:
Given Step 0's `Z_out_env`, Step 1's `(C, u, δ)`, and Step 2's concrete `(A_in₀, flipW_eff, b_pole, b_u,
ρ_0, R_0, r_u_ceil, δ_ceil)`, outputs aligned `(b_q, b_w, A_in, A_out)` with `OutUnion A_out ⊆ Z_out_env`
(automatically closing `#32`!) plus `SwFinalInstBPack`, `SwFinalInstCPack`, `#26`, `#36`, and `#37`! -/
structure SwFinal99AStep3OutAndCrossPack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (Z_out_env : Set M)
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
    (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Prop where
  hInstB : SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in
  hInstC : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out
  hOut_sub_Zenv : swFinalCrossABOutUnion A_out ⊆ Z_out_env
  hSeam : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
    (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_out i).F (handleToEuc4 q.1)
  hIn_open_ownOut : ∀ i : Bool × S2BPuncIdx Sel,
    Disjoint ((A_in i).F '' cdx25B_openAnnulus) ((A_out i).F '' cdx25B_annulus)
  hIn_otherOut : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
    Disjoint ((A_in i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)

/-- **Unconditional Step 1 → Step 2 Bridge (`swFinal99A_step1_Zbases_clear`)**:
Derives `SwFinal99AZBasesClear (swFinalCrossABAllBasePunc C u δ)` directly from `h04A.hHalf` and
`SwFinalInstAPack` (via `SwFinal_CrossAB.swFinalCrossAB_allBasePunc_closed_and_clear_wire03B`)! -/
theorem swFinal99A_step1_Zbases_clear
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
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hInstA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p) :
    SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) := by
  obtain ⟨hCl, hRet, hTor⟩ :=
    swFinalCrossAB_allBasePunc_closed_and_clear_wire03B h04A.hHalf C u δ
      hInstA.hC_punc_lower hInstA.hBase_lf hInstA.hBase_P1
  exact ⟨hCl, hRet, hTor⟩

/-! ## Section 3: Companion 4-Fold `(f, b) : Bool × Bool` Outgoing-Candidate Selector (`SwFinal_GroupC1`) -/

/-- 4-fold closed outgoing-tube + thin-donor union across `(f, b) : Bool × Bool`. -/
abbrev swFinal99AZOutD4
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (A_out₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M) : Set M :=
  (⋃ p : Bool × Bool, swFinalCrossABOutUnion (A_out₀ p.1 p.2)) ∪ swFinalE1ThinDonorUnion R

/-- Pointwise sign-selected and flank-reflected outgoing tube (`tgRefl4D (b_u i) true`). -/
def swFinal99ASelectOut
    {J : Type} (A_out₀ : Bool → Bool → J → Cdx25B2RegularAnnulus M)
    (f b b_u : J → Bool) (i : J) : Cdx25B2RegularAnnulus M :=
  swFinalGroupB_precompRefl4D (A_out₀ (f i) (b i) i) (b_u i) true

/-- Companion 4-fold `(f, b) : Bool × Bool` candidate outgoing family over shared `W_out` corridors. -/
structure SwFinal99AStep0Out4Pack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (W_out : Bool × S2BPuncIdx Sel → Set M)
    (A_out₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (b_q₀ b_w₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Bool) : Prop where
  hWout_pw : Pairwise (Disjoint on W_out)
  hWout_lf : LocallyFinite W_out
  hWout_N : ∀ i, W_out i ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel i)
  hWout_obs : ∀ i, Disjoint (W_out i) (swFinalSlotObs sep (swFinalGroupF_owner Sel i).1)
  hWout_zero : ∀ i, Disjoint (W_out i) (swFinalZeroCores G Sel)
  hWout_allCores : ∀ i,
    Disjoint (W_out i) (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, Set.range (G.C y).disc.core)
  hWout_top : ∀ i, Disjoint (W_out i) (swFinalTopAll CA_ext CB_ext)
  hWout_forD : ∀ i j, j ≠ i → Disjoint (W_out i) (swFinalE1FullDonor R j)
  hOut_in_W : ∀ (f b : Bool) i, (A_out₀ f b i).F '' cdx25B_annulus ⊆ W_out i
  hOut_ownD : ∀ (f b : Bool) i, Disjoint ((A_out₀ f b i).F '' cdx25B_openAnnulus) (swFinalThinDonor R i)
  hOut_rim : ∀ (f b : Bool) i (q : attachingRegion),
    (A_out₀ f b i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ f b i) q.1.1.1,
          tgReflX2D (b_w₀ f b i) q.1.2.1))

/-- Certifies `SwFinal99AZOutEnvClear (swFinal99AZOutD4 R A_out₀)` unconditionally from `SwFinal99AStep0Out4Pack`. -/
theorem swFinal99A_out4_ZoutD4_clear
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
    {W_out : Bool × S2BPuncIdx Sel → Set M}
    {A_out₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {b_q₀ b_w₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Bool}
    (h0 : SwFinal99AStep0Out4Pack sep Sel R CA_ext CB_ext W_out A_out₀ b_q₀ b_w₀) :
    SwFinal99AZOutEnvClear sep G (swFinal99AZOutD4 R A_out₀) := by
  have hEach (p : Bool × Bool) :=
    swFinalCrossAB_outAndThinDonorUnion_closed_and_clear h04A (A_out₀ p.1 p.2)
      (h0.hWout_lf.subset (h0.hOut_in_W p.1 p.2))
      (fun x j => by
        have h := (h0.hWout_obs (swFinalGroupF_slot Sel x j)).mono_left (h0.hOut_in_W p.1 p.2 _)
        rwa [swFinalGroupF_owner_slot] at h)
      (fun i => (h0.hWout_allCores i).mono_left (h0.hOut_in_W p.1 p.2 i))
  have hEq : swFinal99AZOutD4 R A_out₀ =
      ⋃ p : Bool × Bool, swFinalCrossABOutAndThinDonorUnion R (A_out₀ p.1 p.2) := by
    ext y; simp only [swFinal99AZOutD4, mem_union, mem_iUnion]
    constructor
    · rintro (⟨p, hp⟩ | hD)
      · exact ⟨p, Or.inl hp⟩
      · exact ⟨(false, false), Or.inr hD⟩
    · rintro ⟨p, hp | hD⟩
      · exact Or.inl ⟨p, hp⟩
      · exact Or.inr hD
  rw [hEq]
  exact
    { hClosed := isClosed_iUnion_of_finite fun p => (hEach p).1
      hAllCores := Set.disjoint_iUnion_left.mpr fun p => (hEach p).2.1
      hStage1 := fun k => Set.disjoint_iUnion_left.mpr fun p => (hEach p).2.2.1 k
      hParBdry := fun y => Set.disjoint_iUnion_left.mpr fun p => (hEach p).2.2.2.1 y
      hStage1Tori := fun k j => Set.disjoint_iUnion_left.mpr fun p => (hEach p).2.2.2.2 k j }

/-- Pointwise sign selector certifying `SwFinalInstCPack` + `OutUnion ⊆ swFinal99AZOutD4` for ANY `(f, b, b_u)`. -/
theorem swFinal99A_out4_select_instCPack
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {W_out : Bool × S2BPuncIdx Sel → Set M}
    {A_out₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    {b_q₀ b_w₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Bool}
    (h0 : SwFinal99AStep0Out4Pack sep Sel R CA_ext CB_ext W_out A_out₀ b_q₀ b_w₀)
    (f b b_u : Bool × S2BPuncIdx Sel → Bool) :
    let A_out := swFinal99ASelectOut A_out₀ f b b_u
    let b_q : Bool × S2BPuncIdx Sel → Bool := fun i => (b_q₀ (f i) (b i) i == b_u i)
    let b_w : Bool × S2BPuncIdx Sel → Bool := fun i => b_w₀ (f i) (b i) i
    SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out ∧
    swFinalCrossABOutUnion A_out ⊆ swFinal99AZOutD4 R A_out₀ := by
  intro A_out b_q b_w
  have hImg (i : Bool × S2BPuncIdx Sel) :
      (A_out i).F '' cdx25B_annulus = (A_out₀ (f i) (b i) i).F '' cdx25B_annulus :=
    swFinalGroupB_precompRefl4D_image_annulus (A_out₀ (f i) (b i) i) (b_u i) true
  have hOpenImg (i : Bool × S2BPuncIdx Sel) :
      (A_out i).F '' cdx25B_openAnnulus = (A_out₀ (f i) (b i) i).F '' cdx25B_openAnnulus :=
    swFinalGroupB_precompRefl4D_image_openAnnulus (A_out₀ (f i) (b i) i) (b_u i) true
  have hInW (i : Bool × S2BPuncIdx Sel) : (A_out i).F '' cdx25B_annulus ⊆ W_out i := by
    rw [hImg i]; exact h0.hOut_in_W (f i) (b i) i
  obtain ⟨hPw, hLf, hOtherD, hObs, hZero, hN, hTop⟩ :=
    swFinalC1_close_groupC_7fields_of_in_Wout (swFinalGroupF_g Sel) (swFinalGroupF_slot Sel)
      (fun _ _ => rfl) (swFinalRoom01_N_br Sel R) W_out h0.hWout_pw h0.hWout_lf
      h0.hWout_N h0.hWout_obs h0.hWout_zero h0.hWout_top h0.hWout_forD A_out hInW
  refine ⟨?_, Set.iUnion_subset fun i => ?_⟩
  · refine
      { hRim_out := fun x j q => ?_
        hOut_pw := hPw
        hOut_lf := hLf
        hOut_disj_ownD := fun i => by rw [hOpenImg i]; exact h0.hOut_ownD (f i) (b i) i
        hOut_disj_otherD := hOtherD
        hOut_obs := hObs
        hOut_zero := hZero
        hOut_N := hN
        hTop_core_out := hTop }
    set i := swFinalGroupF_slot Sel x j
    rw [show (A_out i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (A_out₀ (f i) (b i) i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • tgReflX2D (b_u i) q.1.1.1,
          tgReflY2D true q.1.2.1)) from
      swFinalGroupB_precompRefl4D_apply_outer (A_out₀ (f i) (b i) i) (b_u i) true q]
    rw [swFinalSeamBC_tgReflY_true]
    let qRefl : attachingRegion :=
      ⟨(⟨tgReflX2D (b_u i) q.1.1.1,
          mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩,
        q.1.2), mem_sphere_zero_iff_norm.mpr (by
          change ‖tgReflX2D (b_u i) q.1.1.1‖ = 1; rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
    have hR := h0.hOut_rim (f i) (b i) i qRefl
    change (A_out₀ (f i) (b i) i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • tgReflX2D (b_u i) q.1.1.1, q.1.2.1)) =
      ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q₀ (f i) (b i) i) (tgReflX2D (b_u i) q.1.1.1),
          tgReflX2D (b_w₀ (f i) (b i) i) q.1.2.1)) at hR
    rw [hR, swFinalSeamBC_tgReflX_comp]
  · rw [hImg i]
    exact ((Set.subset_iUnion (fun k : Bool × S2BPuncIdx Sel =>
        (A_out₀ (f i) (b i) k).F '' cdx25B_annulus) i).trans
      (Set.subset_iUnion (fun p : Bool × Bool => swFinalCrossABOutUnion (A_out₀ p.1 p.2)) (f i, b i))).trans
      Set.subset_union_left

end ChainDAGContracts

/-! ## Section 4: Master 1-Shot Non-Circular DAG Closers → Untouched Frozen `Poincare4DModern.Core.hP1A_v3` -/

section MasterClosers

/-- **Master `#517` 4-Step Non-Circular Static-Envelope DAG Closer (`swFinal99A_hP1A_v3_of_staticEnv_4step_DAG`)**:
Directly wires `SwFinal_03` (`SwFinal03MidJ02DQvParams` + `SwFinalCanonical08F2Good`) +
- **Step 0 (`SwFinal_OutEnv`)**: static closed `Z_out_env` (`SwFinal99AZOutEnvClear`),
- **Step 1 (`InstA`)**: `SwFinal99AStep1InstAPack` on `Z_out_env` → automatic `SwFinal99AZBasesClear Z_bases`,
- **Step 2 (`InstB` + `03C`)**: `SwFinal99AStep2RawInPack` on `Z_bases` → concrete `(b_pole, R_0, δ_ceil)`,
- **Step 3 (`InstC` + `InstCross`)**: `SwFinal99AStep3OutAndCrossPack` with `OutUnion A_out ⊆ Z_out_env`
straight through `SwFinal_03.swFinal03_hP1A_v3_of_midJ02D_and_instPacks` → `SwFinal_98` into untouched
frozen **`Poincare4DModern.Core.hP1A_v3`**! -/
theorem swFinal99A_hP1A_v3_of_staticEnv_4step_DAG
    (hStep0 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ},
        SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
          δ_W δ_far c_z L_φ L_αv →
        ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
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
          {b_clif : Qv.Q.S.κ → ℝ},
          SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
          ∃ Z_out_env : Set M, SwFinal99AZOutEnvClear sep G Z_out_env)
    (hStep1 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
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
        {b_clif : Qv.Q.S.κ → ℝ},
        SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
        ∀ (Z_out_env : Set M), SwFinal99AZOutEnvClear sep G Z_out_env →
        ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
          (R_src : SwFinalGroupFPosIdx Sel → ℝ)
          (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
          (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ),
          SwFinal99AStep1InstAPack sep Sel R CA_ext CB_ext Z_out_env C R_src u δ ε_p)
    (hStep2 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ},
        SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
          δ_W δ_far c_z L_φ L_αv →
        ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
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
          {b_clif : Qv.Q.S.κ → ℝ},
          SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
          ∀ {Z_out_env : Set M}
            {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
            {R_src : SwFinalGroupFPosIdx Sel → ℝ}
            {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
            {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ},
            SwFinal99AStep1InstAPack sep Sel R CA_ext CB_ext Z_out_env C R_src u δ ε_p →
            SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) →
            ∃ (flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool)
              (ρ_0 R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ)
              (A_in₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
              SwFinal99AStep2RawInPack sep Sel R CA_ext CB_ext C u δ
                flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀)
    (hStep3 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ},
        SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
          δ_W δ_far c_z L_φ L_αv →
        ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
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
          {b_clif : Qv.Q.S.κ → ℝ},
          SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
          ∀ {Z_out_env : Set M}
            {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
            {R_src : SwFinalGroupFPosIdx Sel → ℝ}
            {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
            {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ},
            SwFinal99AStep1InstAPack sep Sel R CA_ext CB_ext Z_out_env C R_src u δ ε_p →
            ∀ {flipW_eff b_pole b_u : Bool × S2BPuncIdx Sel → Bool}
              {ρ_0 R_0 r_u_ceil δ_ceil : Bool × S2BPuncIdx Sel → ℝ}
              {A_in₀ : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M},
              SwFinal99AStep2RawInPack sep Sel R CA_ext CB_ext C u δ
                flipW_eff b_pole b_u ρ_0 R_0 r_u_ceil δ_ceil A_in₀ →
              ∃ (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
                (A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
                SwFinal99AStep3OutAndCrossPack sep Sel R CA_ext CB_ext Z_out_env C u δ b_q b_w A_in A_out) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swFinal03_hP1A_v3_of_midJ02D_and_instPacks ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨_, _, α_cut, _, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
      _, _, _, _, _, hCut0, hProp, _⟩ :=
    swP1MidJ_02D_pureQv_params_for_04A Qv hLift hEx.toFull
  let hP := swFinal03_tighten_midJ02D_qvParams (Qv := Qv)
    (fun l => (hCut0 l).1) (fun l => (hCut0 l).2)
    (fun l => (hProp l).2.1) (fun l => (hProp l).2.2.1)
    (fun l => (hProp l).2.2.2.1) (fun l => (hProp l).2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.2.2.1)
  refine ⟨fun l => r_unell l / 2,
    fun l => min (1 / 4 : ℝ)
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l)))),
    fun l => α_cut l / 2, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, hP,
    fun oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif hGood => ?_⟩
  obtain ⟨Z_out_env, hZenv⟩ := hStep0 η_fill Qv hLift hEx hP hGood
  obtain ⟨C, R_src, u, δ, ε_p, hP1⟩ := hStep1 η_fill Qv hLift hEx hGood Z_out_env hZenv
  have hZbases := swFinal99A_step1_Zbases_clear hGood.h04A hP1.hInstA
  obtain ⟨flipW_eff, b_pole, b_u, ρ_0, R_0, r_u_ceil, δ_ceil, A_in₀, hP2⟩ :=
    hStep2 η_fill Qv hLift hEx hP hGood hP1 hZbases
  obtain ⟨b_q, b_w, A_in, A_out, hP3⟩ := hStep3 η_fill Qv hLift hEx hP hGood hP1 hP2
  have hCross : SwFinalInstCrossPack sep Sel C u δ A_in A_out :=
    swFinalCrossAB_instCrossPack_of_seam_and_outClear C u δ A_in A_out
      hP3.hSeam (fun x => (hP1.hBase_clear_Zout x).mono_right hP3.hOut_sub_Zenv)
      hP3.hIn_open_ownOut hP3.hIn_otherOut
  exact ⟨C, R_src, u, δ, ε_p, b_q, b_w, A_in, A_out, hP1.hInstA, hP3.hInstB, hP3.hInstC, hCross⟩

/-- **Companion 4-Fold 3-Step DAG Closer (`swFinal99A_hP1A_v3_of_4fold_3step_DAG`)**:
Alternative 1-shot closer using `SwFinal99AStep0Out4Pack` → `Z_outD4` → `Step 1 (InstA)` →
`Z_bases` → `Step 2/3 (InstB + pointwise sign selection + InstCross)` into `Poincare4DModern.Core.hP1A_v3`. -/
theorem swFinal99A_hP1A_v3_of_4fold_3step_DAG
    (hStep0 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ},
        SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
          δ_W δ_far c_z L_φ L_αv →
        ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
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
          {b_clif : Qv.Q.S.κ → ℝ},
          SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
          ∃ (W_out : Bool × S2BPuncIdx Sel → Set M)
            (A_out₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
            (b_q₀ b_w₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Bool),
            SwFinal99AStep0Out4Pack sep Sel R CA_ext CB_ext W_out A_out₀ b_q₀ b_w₀)
    (hStep1 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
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
        {b_clif : Qv.Q.S.κ → ℝ},
        SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
        ∀ (Z_out_env : Set M), SwFinal99AZOutEnvClear sep G Z_out_env →
        ∃ (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
          (R_src : SwFinalGroupFPosIdx Sel → ℝ)
          (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2)
          (δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ),
          SwFinal99AStep1InstAPack sep Sel R CA_ext CB_ext Z_out_env C R_src u δ ε_p)
    (hStep23 :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv)
        (_hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
        {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ},
        SwFinal03MidJ02DQvParams (Qv := Qv) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
          δ_W δ_far c_z L_φ L_αv →
        ∀ {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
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
          {b_clif : Qv.Q.S.κ → ℝ},
          SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif →
          ∀ {W_out : Bool × S2BPuncIdx Sel → Set M}
            {A_out₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
            {b_q₀ b_w₀ : Bool → Bool → Bool × S2BPuncIdx Sel → Bool},
            SwFinal99AStep0Out4Pack sep Sel R CA_ext CB_ext W_out A_out₀ b_q₀ b_w₀ →
          ∀ {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
            {R_src : SwFinalGroupFPosIdx Sel → ℝ}
            {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
            {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ},
            SwFinal99AStep1InstAPack sep Sel R CA_ext CB_ext (swFinal99AZOutD4 R A_out₀) C R_src u δ ε_p →
            SwFinal99AZBasesClear (S1 := S1) (swFinalCrossABAllBasePunc C u δ) →
            ∃ (f b b_u : Bool × S2BPuncIdx Sel → Bool)
              (A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M),
              SwFinalInstBPack sep Sel R CA_ext CB_ext C u δ A_in ∧
              (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
                (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
                  (swFinal99ASelectOut A_out₀ f b b_u i).F (handleToEuc4 q.1)) ∧
              (∀ i : Bool × S2BPuncIdx Sel,
                Disjoint ((A_in i).F '' cdx25B_openAnnulus)
                  ((swFinal99ASelectOut A_out₀ f b b_u i).F '' cdx25B_annulus)) ∧
              (∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
                Disjoint ((A_in i).F '' cdx25B_annulus)
                  ((swFinal99ASelectOut A_out₀ f b b_u j).F '' cdx25B_annulus))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swFinal03_hP1A_v3_of_midJ02D_and_instPacks ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨_, _, α_cut, _, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv,
      _, _, _, _, _, hCut0, hProp, _⟩ :=
    swP1MidJ_02D_pureQv_params_for_04A Qv hLift hEx.toFull
  let hP := swFinal03_tighten_midJ02D_qvParams (Qv := Qv)
    (fun l => (hCut0 l).1) (fun l => (hCut0 l).2)
    (fun l => (hProp l).2.1) (fun l => (hProp l).2.2.1)
    (fun l => (hProp l).2.2.2.1) (fun l => (hProp l).2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.1) (fun l => (hProp l).2.2.2.2.2.2.2.2.1)
    (fun l => (hProp l).2.2.2.2.2.2.2.2.2.1)
  refine ⟨fun l => r_unell l / 2,
    fun l => min (1 / 4 : ℝ)
      ((1 / 2 : ℝ) * min (min (R_col l) (c_z l / (4 * L_αv l))) (δ_far l / (8 * (1 + L_φ l)))),
    fun l => α_cut l / 2, α_cut, r_pole, R_col, r_unell, δ_W, δ_far, c_z, L_φ, L_αv, hP,
    fun oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif hGood => ?_⟩
  obtain ⟨W_out, A_out₀, b_q₀, b_w₀, hP0⟩ := hStep0 η_fill Qv hLift hEx hP hGood
  have hZout4 := swFinal99A_out4_ZoutD4_clear hGood.h04A hP0
  obtain ⟨C, R_src, u, δ, ε_p, hP1⟩ := hStep1 η_fill Qv hLift hEx hGood (swFinal99AZOutD4 R A_out₀) hZout4
  have hZbases := swFinal99A_step1_Zbases_clear hGood.h04A hP1.hInstA
  obtain ⟨f, b, b_u, A_in, hInstB, hSeam, hOwnOut, hOtherOut⟩ :=
    hStep23 η_fill Qv hLift hEx hP hGood hP0 hP1 hZbases
  obtain ⟨hInstC, hOutSub⟩ := swFinal99A_out4_select_instCPack hP0 f b b_u
  have hCross : SwFinalInstCrossPack sep Sel C u δ A_in (swFinal99ASelectOut A_out₀ f b b_u) :=
    swFinalCrossAB_instCrossPack_of_seam_and_outClear C u δ A_in (swFinal99ASelectOut A_out₀ f b b_u)
      hSeam (fun x => (hP1.hBase_clear_Zout x).mono_right hOutSub) hOwnOut hOtherOut
  exact ⟨C, R_src, u, δ, ε_p, fun i => (b_q₀ (f i) (b i) i == b_u i), fun i => b_w₀ (f i) (b i) i,
    A_in, swFinal99ASelectOut A_out₀ f b b_u, hP1.hInstA, hInstB, hInstC, hCross⟩

end MasterClosers

#print axioms Poincare4DModern.Core.swFinal99A_step1_Zbases_clear
#print axioms Poincare4DModern.Core.swFinal99A_out4_ZoutD4_clear
#print axioms Poincare4DModern.Core.swFinal99A_out4_select_instCPack
#print axioms Poincare4DModern.Core.swFinal99A_hP1A_v3_of_staticEnv_4step_DAG
#print axioms Poincare4DModern.Core.swFinal99A_hP1A_v3_of_4fold_3step_DAG

end Poincare4DModern.Core
