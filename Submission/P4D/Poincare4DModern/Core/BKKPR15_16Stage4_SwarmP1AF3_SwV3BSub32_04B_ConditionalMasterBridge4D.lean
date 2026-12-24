/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04A_BalancedGapGenericAndDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_02_ControlledSupplyTopDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_04B_SimultaneousPositiveCapCoreClearance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `V3B` Canonical Single-Instance Master Bridge (`SwV3BSub32_04B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BSub32_04B_ConditionalMasterBridge4D`)

Compact (`≤ 18 KB`) single-canonical-instance conditional master bridge directly closing untouched
frozen `Poincare4DModern.Core.hP1A_v3` from `SwV3BSub32_04A` (ZERO `∀ S1, sep, G, Sel` overhead,
ZERO `hGap` assumption, `#416` #1 punctured-base compliant, `#429/#432` zero-wall-hit A/B unified):

1. **`SwV3BSub32Canonical04AGood`** & **`swV3BSub32_04B_canonical04A_exists`**:
   Packages the single canonical `SwV3BSub32_04A` tuple `(oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext)`
   for ANY `Qv`-chosen `(r_res, ρ_user, cut_extra)` with unconditional `hGap`, literal `d = 1/2` two-bank
   donors & top caps clearing ALL original cores + ALL `swM1Donor_staticObs Qv S1`.
2. **`swV3BSub32_04B_topAll_isClosed_and_clear`** & **`swV3BSub32_04B_staticObs_unpack`**:
   Proves `TopAll := ⋃ i, range (CA_ext i).disc.framing ∪ range (CB_ext i).disc.framing` is closed
   and disjoint from `swM1Donor_staticObs Qv S1 ∪ AllCores`, and unpacks `swM1Donor_staticObs` into
   all 4 `Sub24_08D` obstacle clearances (`S1.T`, `s2bLocalFillGropeUnion`, own/foreign `outerCollar`).
3. **`swV3BSub32_04B_hP1A_v3_of_exists_controlledInvariant`**:
   Direct 1-shot root closer from ANY single `(ε, S1, Z, hClear, S2_r1, CdxAstraV3BControlledInvariant)`
   per `(η_fill, Qv, hLift, hEx : Sub24ProtStage3Extra)` into untouched frozen **`Poincare4DModern.Core.hP1A_v3`**
   via `sub24Prot_hP1A_v3_of_torusExtraBodyDisc` + `SwV3BSub32_01` + `Sub3.3..Sub6`.
4. **`swV3BSub32_04B_hP1A_v3_of_canonical04A_positiveBranches`**:
   Feeds positive-crossing `CdxSolUltraHalfBranch`s on the single canonical `04A` instance with
   **open-core-only** top-cap clearance through `CdxSolUltra_04B` directly into **`Poincare4DModern.Core.hP1A_v3`**.
5. **`swV3BSub32_04B_positiveBranches_of_puncturedBases_and_tubeArms`** (general `m x : ℕ`, `#416` #1
   punctured-base compliant) &
   **`swV3BSub32_04B_positiveBranches_of_zeroWall_puncturedBases_and_tubeArms`** (`m x = 0`, `#429/#432`
   zero-`v6StepDKbB`-hit A/B unified) & **`swV3BSub32_04B_hP1A_v3_of_canonical04A_zeroWall_supply`**:
   Direct punctured-base + tube-arms → `CdxSolUltra_04B` → **`Poincare4DModern.Core.hP1A_v3`** bridges!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CanonicalBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Single-instance `Prop`-valued package of all canonical `SwV3BSub32_04A` Stage-1,
balanced-locus-clear `(G, Sel)`, and literal `d = 1/2` two-bank donor & top-cap guarantees. -/
structure SwV3BSub32Canonical04AGood
    (r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (Z_res : Set M)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)) : Prop where
  hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4
  hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2
  hZsub : cdxUltra25B_angularReserveUnion Qv ⊆ Z_res
  hClear : V0Stage1ClearV3_ClosedLoc ε
    ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) S1
  hHalf : Sub24ProtStage1HalfwayNeck Qv hLift S1
  hExtra : SwM1DonorSepExtra sep
  hρ : ∀ k : Qv.Q.S.κ, (S1.ρ k).1 ≤ ρ_user k
  hRet : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) Z_res
  hCont : ∀ (l : Qv.Q.S.κ) (sgn : Bool) {α w : ℝ} (_hα0 : 0 < α) (_hα_hi : α ≤ 1 / 200)
    (hw0 : 0 < w) (_hw_le : w ≤ α / 8) (hα16 : |α| ≤ 1 / 16) (hw32 : w ≤ 1 / 32)
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn α w hα16 hw0 hw32)
    {z : Euc4}, r_res l ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → T.torusMap (torusChordMap z) ∈ Z_res
  hGap : ∀ l : Qv.Q.S.κ,
    Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed '' swV3BSub32ModelBalancedLocus)
      (⋃ x, Set.range (G.C x).disc.core)
  hCut : ∀ i : Bool × S2BPuncIdx Sel, (R i.1).num.offset i.2 ≤ cut_extra (cdxAstra25_partnerBase Sel i.2)
  hR_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
    ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)
  hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
    ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D)
  hTop_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
    Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing)
  hDon : ∀ i : Bool × S2BPuncIdx Sel,
    let D_thin : Set M := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    let TopFull : Set M := Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
    CdxUltra25TopCapGood (sep := sep) (CA_ext i) ∧
    CdxUltra25TopCapGood (sep := sep) (CB_ext i) ∧
    (CA_ext i).disc.doublePoints.Finite ∧
    (CB_ext i).disc.doublePoints.Finite ∧
    Disjoint D_thin (v6StepDKbB Qv) ∧
    Disjoint D_thin (swM1Donor_staticObs Qv S1) ∧
    Disjoint (((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D) (⋃ x, Set.range (G.C x).disc.core) ∧
    Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) D_thin ∧
    Disjoint ((CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) D_thin ∧
    Disjoint TopFull (swM1Donor_staticObs Qv S1 ∪ ⋃ x, Set.range (G.C x).disc.core) ∧
    (∀ j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint TopFull (((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D))

/-- 1-call existence of the single canonical `SwV3BSub32_04A` tuple directly from `Sub24ProtStage3Extra`. -/
theorem swV3BSub32_04B_canonical04A_exists
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (r_res : Qv.Q.S.κ → ℝ) (hr_pos : ∀ l, 0 < r_res l) (hr_le : ∀ l, r_res l ≤ 1 / 4)
    (ρ_user : Qv.Q.S.κ → ℝ) (hρ_user : ∀ k, 0 < ρ_user k)
    (cut_extra : Qv.Q.S.κ → ℝ) (hcut : ∀ l, 0 < cut_extra l) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
      (Z_res : Set M)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (R : Bool → CdxAstraV3BDonorFamily Sel)
      (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
      (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
        SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)),
      SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext := by
  obtain ⟨oc, probe, ε, hε, hεA, S1, sep, Z_res, G, Sel,
    hZsub, hClear, hHalf, hExtra, hρ, hRet, hCont, hGap,
    R, CA_ext, CB_ext, hCut, hR_pw, hR_lf, hTop_lf, hDon⟩ :=
    swV3BSub32_04A_canonical_stage1_generic_and_donors_uncond η_fill Qv hLift hEx
      r_res hr_pos hr_le ρ_user hρ_user cut_extra hcut
  exact ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext,
    ⟨hε, hεA, hZsub, hClear, hHalf, hExtra, hρ, hRet, hCont, hGap, hCut, hR_pw, hR_lf, hTop_lf, hDon⟩⟩

/-- Unpacks `Disjoint S (swM1Donor_staticObs Qv S1)` into all four `Sub24_08D` static-obstacle
clearances (`S1.T l`, `s2bLocalFillGropeUnion S1`, own `outerCollarClosedHalf`, foreign `outerCollar`). -/
theorem swV3BSub32_04B_staticObs_unpack
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) {S : Set M}
    (hS : Disjoint S (swM1Donor_staticObs Qv S1)) :
    (∀ l : Qv.Q.S.κ, Disjoint S (S1.T l).stage.toThickened.thickening) ∧
    Disjoint S (s2bLocalFillGropeUnion S1) ∧
    (∀ k : Qv.Q.S.κ, Disjoint S ((Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf)) ∧
    (∀ l : Qv.Q.S.κ, Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap)) := by
  refine ⟨fun l => hS.mono_right (Set.subset_union_of_subset_left
      (Set.subset_union_of_subset_left (Set.subset_iUnion (fun k => (S1.T k).stage.toThickened.thickening) l) _) _),
    hS.mono_right (Set.subset_union_of_subset_left
      (Set.subset_union_of_subset_right (swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion S1) _) _),
    fun k => hS.mono_right (Set.subset_union_of_subset_right
      ((Set.image_subset_range _ _).trans
        (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) k)) _),
    fun l => hS.mono_right (Set.subset_union_of_subset_right
      (Set.subset_iUnion (fun m => Set.range (Qv.Q.S.outerCollar m).collarMap) l) _)⟩

/-- From `SwV3BSub32Canonical04AGood`, proves `TopAll` (the union of ALL donor top-cap framings
across both banks) is **closed** and **disjoint** from `swM1Donor_staticObs Qv S1 ∪ AllCores`
(ready to pass directly as `Z_extra := TopAll` in Gap #1 / Gap #2!). -/
theorem swV3BSub32_04B_topAll_isClosed_and_clear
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    let TopAll : Set M :=
      ⋃ i : Bool × S2BPuncIdx Sel, Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing
    IsClosed TopAll ∧
    Disjoint TopAll (swM1Donor_staticObs Qv S1 ∪ ⋃ x, Set.range (G.C x).disc.core) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  refine ⟨h04A.hTop_lf.isClosed_iUnion fun i =>
      (isCompact_range (CA_ext i).disc.framing.continuous).isClosed.union
        (isCompact_range (CB_ext i).disc.framing.continuous).isClosed,
    disjoint_iUnion_left.mpr fun i => (h04A.hDon i).2.2.2.2.2.2.2.2.2.1⟩

/-- Punctured base + `g` tube-arm carrier upper bound matching `Sub24_08D` verbatim. -/
abbrev swV3BSub32BranchBodyBound
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    {g : ℕ} (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (A : Fin g → Cdx25B2RegularAnnulus M) (V_in V_out : Fin g → Set M)
    (T_map : Fin g → Euc4 → M) : Set M :=
  C.disc.framing '' {p : StandardHandle | ∀ j : Fin g, δ j ≤ ‖(p.1 : Euc 2) - u j‖} ∪
    ⋃ j : Fin g, ((A j).F '' cdx25B_annulus ∪ V_in j ∪ V_out j ∪ T_map j '' modelPuncturedTorus4D)

/-- **Per-Instance Punctured-Base + Tube-Arms → `CdxSolUltra_04B` Positive Branches (General `m x : ℕ`, `#416` #1 Compliant)**:
All clearances are required ONLY on the punctured base `BasePunc x` (`∀ j, δ x j ≤ ‖p.1 - u x j‖`)
plus arms `A x j, V_in x j, V_out x j, T_map x j`. -/
theorem swV3BSub32_04B_positiveBranches_of_puncturedBases_and_tubeArms
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (hg : ∀ x, 1 ≤ g x)
    (R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc0 : ∀ x, 0 < R_src x) (hRsrc1 : ∀ x, R_src x < 1)
    (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε_p x j) (hε_le : ∀ x j, ε_p x j ≤ 1 / 2)
    (hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x)
    (hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
      (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (m : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (w : ∀ x, Fin (m x) → Euc 2) (r_bad R_bad : ∀ x, Fin (m x) → ℝ)
    (hr0 : ∀ x i, 0 < r_bad x i) (hrR : ∀ x i, r_bad x i < R_bad x i)
    (hw_in : ∀ x i, ‖w x i‖ + R_bad x i < R_src x)
    (hw_disj : ∀ x, Pairwise fun i₁ i₂ => R_bad x i₁ + R_bad x i₂ < ‖w x i₁ - w x i₂‖)
    (hw_avoid_col : ∀ x (i : Fin (m x)) (j : Fin (g x)), R_bad x i + (1 + ε_p x j) * δ x j < ‖w x i - u x j‖)
    (l_of : ∀ x, Fin (m x) → Qv.Q.S.κ) (θ_of θ₀_of e_of : ∀ x, Fin (m x) → ℝ)
    (hθ_of : ∀ x i, |θ_of x i| ≤ 3 / 4) (he_of : ∀ x i, |e_of x i| ≤ 1 / 4)
    (ru_of ww_of : ∀ x, Fin (m x) → Euc 2 → ℝ)
    (hru_pos : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → 0 < ru_of x i u')
    (hru_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ru_of x i u' ≤ 3 / 2)
    (hww_le : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → |ww_of x i u'| ≤ 2)
    (hPatch_fiberImg : ∀ x i u', u' ∈ closedBall (w x i) (r_bad x i) → ∀ v : ClosedD2,
      ∃ n : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) =
        swCaseAAltRealWallChart Qv (l_of x i) (θ_of x i) (θ₀_of x i) (e_of x i)
          (WithLp.toLp 2 ![ru_of x i u', ww_of x i u', n.1 0, n.1 1]))
    (hBad_conv : ∀ x (i : Fin (m x)), Convex ℝ
      {u' : Euc 2 | u' ∈ closedBall (w x i) (r_bad x i) ∧
        ru_of x i u' = 1 ∧ ww_of x i u' ^ 2 + Real.sin (θ_of x i) ^ 2 ≤ 1})
    (hOutside_clear : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
      (∀ i : Fin (m x), u' ∉ closedBall (w x i) (r_bad x i)) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (A : ∀ x, Fin (g x) → Cdx25B2RegularAnnulus M)
    (T_map : ∀ x, Fin (g x) → Euc4 → M) (U_T : ∀ x, Fin (g x) → Set Euc4)
    (hUT_open : ∀ x j, IsOpen (U_T x j))
    (hT_cd : ∀ x j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map x j) (U_T x j))
    (hT_bij : ∀ x j, ∀ z ∈ U_T x j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map x j z) ∘ T_map x j) z))
    (hT_dom : ∀ x j, modelPuncturedTorus4D ⊆ U_T x j)
    (hT_inj : ∀ x j, Set.InjOn (T_map x j) modelPuncturedTorus4D)
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A x j).F (handleToEuc4 q.1) = (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A x j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map x j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : ∀ x, Fin (g x) → Set M)
    (hVin_open : ∀ x j, IsOpen (V_in x j))
    (hVin_rim : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) ∈ V_in x j)
    (hVout_open : ∀ x j, IsOpen (V_out x j))
    (hVout_rim : ∀ x (j : Fin (g x)) (q : attachingRegion),
      T_map x j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out x j)
    (hDisj_A_T : ∀ x j, Disjoint ((A x j).F '' cdx25B_openAnnulus ∪ V_in x j) (T_map x j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ x j,
      Disjoint ((A x j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out x j ∪
        T_map x j '' modelPuncturedTorus4D)
        ((C x).disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})))
    (hArm_pw : ∀ x, Pairwise fun j₁ j₂ : Fin (g x) =>
      Disjoint ((A x j₁).F '' cdx25B_annulus ∪ V_in x j₁ ∪ V_out x j₁ ∪ T_map x j₁ '' modelPuncturedTorus4D)
        ((A x j₂).F '' cdx25B_annulus ∪ V_in x j₂ ∪ V_out x j₂ ∪ T_map x j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ x j, Disjoint ((A x j).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ T_map x j '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hArm_wall : ∀ x j, Disjoint ((A x j).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ T_map x j '' modelPuncturedTorus4D)
      (v6StepDKbB Qv))
    (hArm_ownS1 : ∀ x j, Disjoint ((A x j).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ T_map x j '' modelPuncturedTorus4D)
      (S1.T x.1.1).stage.toThickened.thickening)
    (bA bB : ∀ x, Fin (g x) → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ x j (p : attachingRegion), (bA x j).map p = T_map x j (torusBasisAMap p))
    (hbB_eq : ∀ x j (p : attachingRegion), (bB x j).map p = T_map x j (torusBasisBMap p))
    (CA : ∀ x j, SmoothCap4D (bA x j)) (CB : ∀ x j, SmoothCap4D (bB x j))
    (hCA_fin : ∀ x j, (CA x j).disc.doublePoints.Finite)
    (hCB_fin : ∀ x j, (CB x j).disc.doublePoints.Finite)
    (hCA_good : ∀ x j, CdxUltra25TopCapGood (sep := sep) (CA x j))
    (hCB_good : ∀ x j, CdxUltra25TopCapGood (sep := sep) (CB x j))
    (hCA_disj_own : ∀ x j, Disjoint ((CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hCB_disj_own : ∀ x j, Disjoint ((CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hBody_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hBody_forS1 : ∀ x (l : Qv.Q.S.κ), x.1.1 ≠ l →
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (S1.T l).stage.toThickened.thickening)
    (hBody_locFill : ∀ x,
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (s2bLocalFillGropeUnion S1))
    (hBody_ownCol : ∀ x,
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf))
    (hBody_forCol : ∀ x (l : Qv.Q.S.κ), x.1.1 ≠ l →
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hBody_exact : ∀ x (m' : Qv.Q.S.κ),
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m')))
    (hBody_cres : ∀ x (m' : Qv.Q.S.κ),
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent))
    (hOpen_static : ∀ x, Disjoint
      ((⋃ j : Fin (g x), (CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin (g x), (CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (swM1Donor_staticObs Qv S1))
    (hBody_pw : Pairwise (Disjoint on fun x =>
      swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hEmp_body : ∀ (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅})
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint (Set.range (G.C z.1).disc.core)
        (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hOpen_forBody : ∀ x y, x ≠ y → Disjoint
      ((⋃ j : Fin (g x), (CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin (g x), (CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (swV3BSub32BranchBodyBound (C y) (u y) (δ y) (A y) (V_in y) (V_out y) (T_map y)))
    (hOpen_emp : ∀ x (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅}), Disjoint
      ((⋃ j : Fin (g x), (CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin (g x), (CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (Set.range (G.C z.1).disc.core)) :
    let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
    let Ipos := {x : I // Sel.P x ≠ ∅}
    ∃ Bpos : ∀ x : Ipos, CdxSolUltraHalfBranch (sep := sep) x.1,
      Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier) ∧
      (∀ z : {z : I // Sel.P z = ∅}, ∀ x : Ipos,
        Disjoint (Set.range (G.C z.1).disc.core) (Bpos x).1.bodyCarrier) ∧
      (∀ x j, Disjoint (((Bpos x).1.childA j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) ∧
      (∀ x j, Disjoint (((Bpos x).1.childB j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) := by
  classical
  have hEach (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) := by
    obtain ⟨hS1, hLF, hOwnC, hForC⟩ := swV3BSub32_04B_staticObs_unpack S1 (hOpen_static x)
    exact sub24_08D_positiveBranch_halfBranch_of_tubeArms (sep := sep) hCorner_pw x.1 (C x) (hg x)
      (hRsrc0 x) (hRsrc1 x) (u x) (δ x) (ε_p x) (hδ0 x) (hε0 x) (hε_le x) (hu_col_in x) (hu_col_disj x)
      (hC_inj x) (hC_punc_lower x) (w x) (r_bad x) (R_bad x) (hr0 x) (hrR x) (hw_in x) (hw_disj x)
      (hw_avoid_col x) (l_of x) (θ_of x) (θ₀_of x) (e_of x) (hθ_of x) (he_of x) (ru_of x) (ww_of x)
      (hru_pos x) (hru_le x) (hww_le x) (hPatch_fiberImg x) (hBad_conv x) (hOutside_clear x)
      (A x) (T_map x) (U_T x) (hUT_open x) (hT_cd x) (hT_bij x) (hT_dom x) (hT_inj x)
      (hRim_in x) (hRim_out x) (V_in x) (V_out x) (hVin_open x) (hVin_rim x) (hVout_open x) (hVout_rim x)
      (hDisj_A_T x) (hDisj_tube_base x) (hArm_pw x) (hArm_K x) (hArm_wall x) (hArm_ownS1 x)
      (bA x) (bB x) (hbA_eq x) (hbB_eq x) (CA x) (CB x) (hCA_disj_own x) (hCB_disj_own x)
      (hCA_fin x) (hCB_fin x) (hCA_good x) (hCB_good x)
      (hBody_small x) (hBody_forS1 x) (hBody_locFill x) (hBody_ownCol x) (hBody_forCol x)
      (hBody_exact x) (hBody_cres x) hS1 hLF (hOwnC x.1.1) (fun l _ => hForC l)
  choose Bpos _ hBodySub hOpenEq using hEach
  have hOpenObs (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) :
      Disjoint (Bpos x).1.openCapsCarrier (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) := by
    rw [hOpenEq x]
    exact Disjoint.union_right
      (disjoint_iUnion_right.mpr fun y => (hOpen_forBody x y.1 (fun h => y.2 h.symm)).mono_right (hBodySub y.1))
      (disjoint_iUnion_right.mpr fun z => hOpen_emp x z)
  refine ⟨Bpos,
    fun x y hxy => (hBody_pw hxy).mono (hBodySub x) (hBodySub y),
    fun z x => (hEmp_body z x).mono_right (hBodySub x),
    fun x j => (hOpenObs x).mono_left (by
      rintro _ ⟨u', hu', rfl⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, (u', ⟨0, mem_closedBall_self zero_le_one⟩), hu', rfl⟩)),
    fun x j => (hOpenObs x).mono_left (by
      rintro _ ⟨u', hu', rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, (u', ⟨0, mem_closedBall_self zero_le_one⟩), hu', rfl⟩))⟩

/-- **Zero-Wall-Hit (`m x = 0`, `#429/#432` A/B Unified) Punctured-Base + Tube-Arms Bridge**:
Eliminates ALL signed-wall patch data when the punctured base clears `v6StepDKbB Qv` directly
(e.g. unified A-partner `SwAlphaBody_09/10` + B-partner `SwV3BGlue_06` actual-torus finger pushes!). -/
theorem swV3BSub32_04B_positiveBranches_of_zeroWall_puncturedBases_and_tubeArms
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    (g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ)
    (hg : ∀ x, 1 ≤ g x)
    (R_src : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℝ)
    (hRsrc0 : ∀ x, 0 < R_src x) (hRsrc1 : ∀ x, R_src x < 1)
    (u : ∀ x, Fin (g x) → Euc 2) (δ ε_p : ∀ x, Fin (g x) → ℝ)
    (hδ0 : ∀ x j, 0 < δ x j) (hε0 : ∀ x j, 0 < ε_p x j) (hε_le : ∀ x j, ε_p x j ≤ 1 / 2)
    (hu_col_in : ∀ x j, ‖u x j‖ + (1 + ε_p x j) * δ x j < R_src x)
    (hu_col_disj : ∀ x, Pairwise fun j₁ j₂ =>
      (1 + ε_p x j₁) * δ x j₁ + (1 + ε_p x j₂) * δ x j₂ < ‖u x j₁ - u x j₂‖)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hBase_wall_clear : ∀ x (u' : Euc 2), ‖u'‖ < 1 →
      (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (A : ∀ x, Fin (g x) → Cdx25B2RegularAnnulus M)
    (T_map : ∀ x, Fin (g x) → Euc4 → M) (U_T : ∀ x, Fin (g x) → Set Euc4)
    (hUT_open : ∀ x j, IsOpen (U_T x j))
    (hT_cd : ∀ x j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (T_map x j) (U_T x j))
    (hT_bij : ∀ x j, ∀ z ∈ U_T x j, Function.Bijective (fderiv ℝ (chartAt Euc4 (T_map x j z) ∘ T_map x j) z))
    (hT_dom : ∀ x j, modelPuncturedTorus4D ⊆ U_T x j)
    (hT_inj : ∀ x j, Set.InjOn (T_map x j) modelPuncturedTorus4D)
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A x j).F (handleToEuc4 q.1) = (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A x j).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        T_map x j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))))
    (V_in V_out : ∀ x, Fin (g x) → Set M)
    (hVin_open : ∀ x j, IsOpen (V_in x j))
    (hVin_rim : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) ∈ V_in x j)
    (hVout_open : ∀ x j, IsOpen (V_out x j))
    (hVout_rim : ∀ x (j : Fin (g x)) (q : attachingRegion),
      T_map x j (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ V_out x j)
    (hDisj_A_T : ∀ x j, Disjoint ((A x j).F '' cdx25B_openAnnulus ∪ V_in x j) (T_map x j '' modelPuncturedTorus4D))
    (hDisj_tube_base : ∀ x j,
      Disjoint ((A x j).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖} ∪ V_out x j ∪
        T_map x j '' modelPuncturedTorus4D)
        ((C x).disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖})))
    (hArm_pw : ∀ x, Pairwise fun j₁ j₂ : Fin (g x) =>
      Disjoint ((A x j₁).F '' cdx25B_annulus ∪ V_in x j₁ ∪ V_out x j₁ ∪ T_map x j₁ '' modelPuncturedTorus4D)
        ((A x j₂).F '' cdx25B_annulus ∪ V_in x j₂ ∪ V_out x j₂ ∪ T_map x j₂ '' modelPuncturedTorus4D))
    (hArm_K : ∀ x j, Disjoint ((A x j).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ T_map x j '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hArm_wall : ∀ x j, Disjoint ((A x j).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ T_map x j '' modelPuncturedTorus4D)
      (v6StepDKbB Qv))
    (hArm_ownS1 : ∀ x j, Disjoint ((A x j).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ T_map x j '' modelPuncturedTorus4D)
      (S1.T x.1.1).stage.toThickened.thickening)
    (bA bB : ∀ x, Fin (g x) → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hbA_eq : ∀ x j (p : attachingRegion), (bA x j).map p = T_map x j (torusBasisAMap p))
    (hbB_eq : ∀ x j (p : attachingRegion), (bB x j).map p = T_map x j (torusBasisBMap p))
    (CA : ∀ x j, SmoothCap4D (bA x j)) (CB : ∀ x j, SmoothCap4D (bB x j))
    (hCA_fin : ∀ x j, (CA x j).disc.doublePoints.Finite)
    (hCB_fin : ∀ x j, (CB x j).disc.doublePoints.Finite)
    (hCA_good : ∀ x j, CdxUltra25TopCapGood (sep := sep) (CA x j))
    (hCB_good : ∀ x j, CdxUltra25TopCapGood (sep := sep) (CB x j))
    (hCA_disj_own : ∀ x j, Disjoint ((CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hCB_disj_own : ∀ x j, Disjoint ((CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hBody_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hBody_forS1 : ∀ x (l : Qv.Q.S.κ), x.1.1 ≠ l →
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (S1.T l).stage.toThickened.thickening)
    (hBody_locFill : ∀ x,
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (s2bLocalFillGropeUnion S1))
    (hBody_ownCol : ∀ x,
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        ((Qv.Q.S.outerCollar x.1.1).collarMap '' outerCollarClosedHalf))
    (hBody_forCol : ∀ x (l : Qv.Q.S.κ), x.1.1 ≠ l →
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hBody_exact : ∀ x (m' : Qv.Q.S.κ),
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m')))
    (hBody_cres : ∀ x (m' : Qv.Q.S.κ),
      Disjoint (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x))
        ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent))
    (hOpen_static : ∀ x, Disjoint
      ((⋃ j : Fin (g x), (CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin (g x), (CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (swM1Donor_staticObs Qv S1))
    (hBody_pw : Pairwise (Disjoint on fun x =>
      swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hEmp_body : ∀ (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅})
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint (Set.range (G.C z.1).disc.core)
        (swV3BSub32BranchBodyBound (C x) (u x) (δ x) (A x) (V_in x) (V_out x) (T_map x)))
    (hOpen_forBody : ∀ x y, x ≠ y → Disjoint
      ((⋃ j : Fin (g x), (CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin (g x), (CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (swV3BSub32BranchBodyBound (C y) (u y) (δ y) (A y) (V_in y) (V_out y) (T_map y)))
    (hOpen_emp : ∀ x (z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅}), Disjoint
      ((⋃ j : Fin (g x), (CA x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
       (⋃ j : Fin (g x), (CB x j).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
      (Set.range (G.C z.1).disc.core)) :
    let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
    let Ipos := {x : I // Sel.P x ≠ ∅}
    ∃ Bpos : ∀ x : Ipos, CdxSolUltraHalfBranch (sep := sep) x.1,
      Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier) ∧
      (∀ z : {z : I // Sel.P z = ∅}, ∀ x : Ipos,
        Disjoint (Set.range (G.C z.1).disc.core) (Bpos x).1.bodyCarrier) ∧
      (∀ x j, Disjoint (((Bpos x).1.childA j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) ∧
      (∀ x j, Disjoint (((Bpos x).1.childB j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) :=
  swV3BSub32_04B_positiveBranches_of_puncturedBases_and_tubeArms hCorner_pw Sel C g hg R_src hRsrc0 hRsrc1
    u δ ε_p hδ0 hε0 hε_le hu_col_in hu_col_disj hC_inj hC_punc_lower (fun _ => 0)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    (fun x u' hu' hp _ v => hBase_wall_clear x u' hu' hp v)
    A T_map U_T hUT_open hT_cd hT_bij hT_dom hT_inj hRim_in hRim_out
    V_in V_out hVin_open hVin_rim hVout_open hVout_rim hDisj_A_T hDisj_tube_base
    hArm_pw hArm_K hArm_wall hArm_ownS1 bA bB hbA_eq hbB_eq CA CB
    hCA_fin hCB_fin hCA_good hCB_good hCA_disj_own hCB_disj_own
    hBody_small hBody_forS1 hBody_locFill hBody_ownCol hBody_forCol hBody_exact hBody_cres
    hOpen_static hBody_pw hEmp_body hOpen_forBody hOpen_emp

end CanonicalBridge

section RootEndgame

/-- **Direct 1-Shot Root Endgame Theorem → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Closes `Poincare4DModern.Core.hP1A_v3` directly from ANY single `(ε, S1, Z, hClear, S2_r1, CdxAstraV3BControlledInvariant)`
per `Sub24ProtStage3Extra` input via `SwV3BSub32_01` + `Sub3.3..Sub6` (ZERO `∀ oc S1 sep G Sel` overhead!). -/
theorem swV3BSub32_04B_hP1A_v3_of_exists_controlledInvariant
    (hCtrl :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∃ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
          (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
          (Z : Set M),
          V0Stage1ClearV3_ClosedLoc ε Z S1 ∧
          ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
            CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2_r1) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨ε, S1, Z, hClear, S2_r1, ⟨W⟩, F⟩ := hCtrl η_fill Qv hLift hEx
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨D⟩ := swV3BSub32_finWhitney_of_v3b hEx.toFull ownProbe hS1_own
    hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 W
    (fun l j => F ⟨l, .inl j⟩) (fun l j => F ⟨l, .inr j⟩)
  obtain ⟨sep2⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  obtain ⟨U⟩ := swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

/-- **Canonical Single-Instance Positive-Branch Master Theorem → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Lets the prover pick ANY `Qv`-dependent `(r_res, ρ_user, cut_extra)` per `Sub24ProtStage3Extra` input,
instantiates the SINGLE canonical `SwV3BSub32_04A` tuple ONCE, and closes `Poincare4DModern.Core.hP1A_v3`
from positive-crossing `CdxSolUltraHalfBranch`s needing ONLY **open-core** top-cap clearance via `CdxSolUltra_04B`! -/
theorem swV3BSub32_04B_hP1A_v3_of_canonical04A_positiveBranches
    (hSupply :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        ∃ (r_res : Qv.Q.S.κ → ℝ) (_ : ∀ l, 0 < r_res l) (_ : ∀ l, r_res l ≤ 1 / 4)
          (ρ_user : Qv.Q.S.κ → ℝ) (_ : ∀ k, 0 < ρ_user k)
          (cut_extra : Qv.Q.S.κ → ℝ) (_ : ∀ l, 0 < cut_extra l),
        ∀ (oc : Sub24OutwardCaps Qv hLift)
          (probe : Sub24ForeignBaseProbe Qv hLift)
          (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
          (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
          (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
          (Z_res : Set M)
          (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
            (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
          (Sel : Extra05EPunctureSelection G)
          (R : Bool → CdxAstraV3BDonorFamily Sel)
          (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
            SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
              (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
          (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
            SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
              (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)),
          SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext →
          let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
          let Ipos := {x : I // Sel.P x ≠ ∅}
          ∃ Bpos : ∀ x : Ipos, CdxSolUltraHalfBranch (sep := sep) x.1,
            Pairwise (Disjoint on fun x => (Bpos x).1.bodyCarrier) ∧
            (∀ z : {z : I // Sel.P z = ∅}, ∀ x : Ipos,
              Disjoint (Set.range (G.C z.1).disc.core) (Bpos x).1.bodyCarrier) ∧
            (∀ x j, Disjoint (((Bpos x).1.childA j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
              (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x)) ∧
            (∀ x j, Disjoint (((Bpos x).1.childB j).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
              (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x))) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine swV3BSub32_04B_hP1A_v3_of_exists_controlledInvariant ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨r_res, hr0, hr14, ρ_user, hρ0, cut_extra, hcut0, hBuild⟩ := hSupply η_fill Qv hLift hEx
  obtain ⟨oc, probe, ε, S1, sep, Z_res, G, Sel, R, CA_ext, CB_ext, h04A⟩ :=
    swV3BSub32_04B_canonical04A_exists η_fill Qv hLift hEx r_res hr0 hr14 ρ_user hρ0 cut_extra hcut0
  obtain ⟨Bpos, hPosPW, hEmpBody, hA, hB⟩ :=
    hBuild oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext h04A
  have hClearAng : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1 :=
    v0Stage1ClearV3_closedLoc_mono_Z (Set.union_subset_union_right _ h04A.hZsub) h04A.hClear
  exact ⟨ε, S1, _, hClearAng,
    cdxSolUltra_controlledInvariant_of_positiveCapCoreClear hEx.toFull probe hClearAng Sel Bpos
      hPosPW hEmpBody hA hB⟩

end RootEndgame

#print axioms Poincare4DModern.Core.swV3BSub32_04B_canonical04A_exists
#print axioms Poincare4DModern.Core.swV3BSub32_04B_staticObs_unpack
#print axioms Poincare4DModern.Core.swV3BSub32_04B_topAll_isClosed_and_clear
#print axioms Poincare4DModern.Core.swV3BSub32_04B_positiveBranches_of_puncturedBases_and_tubeArms
#print axioms Poincare4DModern.Core.swV3BSub32_04B_positiveBranches_of_zeroWall_puncturedBases_and_tubeArms
#print axioms Poincare4DModern.Core.swV3BSub32_04B_hP1A_v3_of_exists_controlledInvariant
#print axioms Poincare4DModern.Core.swV3BSub32_04B_hP1A_v3_of_canonical04A_positiveBranches

end Poincare4DModern.Core
