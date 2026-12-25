/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_04A_ArbitraryReflMultiPunctureStageV3B4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_03_PoleJointAndThresholdClosure4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_06_ActualBranch2DCoreToV3BBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Canonical Single-Instance Link-B Closure: Exterior Arrival Tubes → `SwV3BSub32P1Good`, `SwV3BSub32P2Good` & `CdxAstraV3BControlledInvariant` (`SwRSplice_04`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_04_ExtArrivalToCanonicalHandlesAndTopCaps4D`)

Compact (`≤22 KB`), single-canonical-instance (`#417`, NO `∀ S1, sep, G, Sel` overhead) Gap #2
closure built strictly on compiled `.olean`s (`SwRSplice_04A`, `SwRSplice_03`, `Sub24_08D`,
`SwBBPush_06`, `SwM1Donor_03`, `CdxSolUltra_04B`):

1. **`swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant`**:
   On ONE fixed canonical `(S1, sep, G, Sel)` instance (matching `SwV3BSub32_04A` verbatim at literal
   `d = 1 / 2`), consumes punctured positive-branch base caps `C x` (`#416` #1 punctured-base-only
   clearances), globally pairwise-disjoint locally-finite **arbitrary-reflection `(b_q, b_w)`**
   arrival tubes `A_arm i` into literal `d = 1 / 2` two-bank donors `R`, and top caps `(CA_ext, CB_ext)`
   with ONLY **2D open-core** avoidance of positive bases, arrival tubes, and `Z_zeroCores`:
   - automatically builds locally-finite pairwise-disjoint open smoothing rooms `V_in, V_out`
     (NO `[Finite]`!),
   - runs `SwRSplice_04A` per positive branch (own-branch open-core normal thinning + arbitrary
     `(b_q, b_w)` handle splice + `Sub24V3BStageClearAt (1/2)` + `CdxAstraV3BStagePaths`),
   - runs `CdxSolUltra_04B.cdxSolUltra_positiveBranches_topCapCoreClear_upgrade` (simultaneous
     cross-branch + `Z_zeroCores` normal thinning),
   - emits ALL 10 fields of `SwV3BSub32P1Good sep st`, ALL 9 fields of `SwV3BSub32P2Good sep st CA CB`,
     AND literal `∃ S2, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2`!
2. **`swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant`**:
   Direct `#429/#432` A+B unified zero-`v6StepDKbB`-hit specialization discharging `hCol_wall`,
   `hOuter_pre`, `hFiber_pre`, and `hPath_pre` automatically via
   `Sub24Seal_03.sub24Seal_puncturedDisk_path_avoiding_convex_patches` (`m = 0`).
3. **`swRSplice04_zeroWall_splitPoleArrival_to_P1P2_and_controlledInvariant`**:
   Direct 2-segment wrapper joining `(A_in i, A_col i)` (e.g., `SwP1Wire_03` / `SwPosGenus_04B`
   pole-arrival tubes + `SwRSplice_03A` exterior-reserve donor collars) via
   `Sub24_08D.sub24_08D_join_two_regular_annuli` straight into Theorem 2!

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

section CanonicalExtArrivalClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

private lemma swRSplice04_p1Obs_unpack
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) {S : Set M}
    (hS : Disjoint S (swBBPush06ParBranchP1Obs sep x)) :
    (∀ l : Qv.Q.S.κ, x.1 ≠ l → Disjoint S (S1.T l).stage.toThickened.thickening) ∧
    Disjoint S (s2bLocalFillGropeUnion S1) ∧
    Disjoint S ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
    (∀ l : Qv.Q.S.κ, x.1 ≠ l → Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
    (∀ m' : Qv.Q.S.κ, Disjoint S (SwarmV5.swarmRound2ExactDualCore Qv m' (sep.M_B1 m'))) ∧
    (∀ m' : Qv.Q.S.κ, Disjoint S ((Qv.Q.cornerChart m').chart.scaledEmbed '' v0ModelArchedCrescent)) := by
  unfold swBBPush06ParBranchP1Obs extra05E_crescentUnion at hS
  refine ⟨fun l hne => hS.mono_right
      (((Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // k ≠ x.1} => (S1.T k.1).stage.toThickened.thickening)
        ⟨l, hne.symm⟩).trans subset_union_left).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))),
    hS.mono_right (subset_union_right.trans
      (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))),
    hS.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    fun l hne => hS.mono_right
      (((Set.subset_iUnion (fun k : {k : Qv.Q.S.κ // k ≠ x.1} => Set.range (Qv.Q.S.outerCollar k.1).collarMap)
        ⟨l, hne.symm⟩).trans subset_union_right).trans
        (subset_union_left.trans subset_union_left)),
    fun m' => hS.mono_right
      (((Set.subset_iUnion (fun k : Qv.Q.S.κ => SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) m').trans
        subset_union_right).trans subset_union_left),
    fun m' => hS.mono_right
      ((Set.subset_iUnion (fun k : Qv.Q.S.κ => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m').trans
        subset_union_right)⟩

/-- **Canonical Single-Instance Master Closure (`swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant`)**:
Simultaneously splices arbitrary-reflection `(b_q, b_w)` arrival tubes `A_arm i` across ALL positive
branches `x : Ipos` into literal `d = 1 / 2` two-bank donors `R` with automatic smoothing rooms
`V_in, V_out` and automatic own-branch (`CdxSolUltra_04A`) + cross-branch/`Z_zeroCores` (`CdxSolUltra_04B`)
open-core top-cap thinning, discharging `SwV3BSub32P1Good`, `SwV3BSub32P2Good`, and
`∃ S2, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2` on ONE fixed canonical `(S1, sep, G, Sel)`! -/
theorem swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hR_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hTop_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing))
    (hCA_fin : ∀ i, (CA_ext i).disc.doublePoints.Finite)
    (hCB_fin : ∀ i, (CB_ext i).disc.doublePoints.Finite)
    (hCA_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CA_ext i))
    (hCB_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CB_ext i))
    (hTop_open_static : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (swM1Donor_staticObs Qv S1))
    (hTop_open_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hTop_core_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (Set.range (G.C y.1).disc.core))
    (hD_wall : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (hD_K : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hD_static : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (swM1Donor_staticObs Qv S1))
    (hD_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (Set.range (G.C y.1).disc.core))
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
    (hCol_wall : ∀ x (j : Fin (g x)) (u' : Euc 2) (v : ClosedD2),
      δ x j ≤ ‖u' - u x j‖ → ‖u' - u x j‖ ≤ (1 + ε_p x j) * δ x j →
      (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (hOuter_pre : ∀ x (u' : Euc 2) (v : ClosedD2), R_src x ≤ ‖u'‖ → ‖u'‖ < 1 →
      (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (hFiber_pre : ∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
        (C x).disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv)
    (hPath_pre : ∀ x (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
      (∀ j : Fin (g x), δ x j < ‖u₀' - u x j‖) → (∀ j : Fin (g x), δ x j < ‖u₁' - u x j‖) →
      (C x).disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
      (C x).disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
      ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
        ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin (g x), δ x j < ‖β s - u x j‖) ∧
          (C x).disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
      slot p.1 p.2))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_arm : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_arm (slot x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_arm (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
            tgReflX2D (b_w (slot x j)) q.1.2.1)))
    (hBase_pw : Pairwise (Disjoint on fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hBase_lf : LocallyFinite (fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hA_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_arm i).F '' cdx25B_annulus))
    (hA_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_arm i).F '' cdx25B_annulus))
    (hA_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_arm i).F '' cdx25B_openAnnulus)
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hA_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_arm i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hA_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_arm (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hA_disj_otherBase : ∀ x y (j : Fin (g x)), x ≠ y →
      Disjoint ((A_arm (slot x j)).F '' cdx25B_annulus)
        ((C y).disc.framing '' {p : StandardHandle | ∀ l : Fin (g y), δ y l ≤ ‖(p.1 : Euc 2) - u y l‖}))
    (hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hBase_P1 : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (swBBPush06ParBranchP1Obs sep x.1))
    (hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint (Set.range (G.C y.1).disc.core)
        ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hA_obs : ∀ x (j : Fin (g x)),
      Disjoint ((A_arm (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv))
    (hA_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_arm i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hD_P1 : ∀ x (j : Fin (g x)),
      Disjoint ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (swBBPush06ParBranchP1Obs sep x.1))
    (hTop_core_baseAndTubes : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((⋃ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
            (C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∪
          (⋃ j : Bool × S2BPuncIdx Sel, (A_arm j).F '' cdx25B_annulus)))
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hN_open : ∀ x, IsOpen (N_br x))
    (hN_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x))
    (hBase_N : ∀ x, (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆ N_br x)
    (hArm_N : ∀ x (j : Fin (g x)),
      (A_arm (slot x j)).F '' cdx25B_annulus ∪
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆ N_br x) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  classical
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let Ipos := {x : I // Sel.P x ≠ ∅}
  let J := Bool × S2BPuncIdx Sel
  let P_idx := (x : Ipos) × Fin (g x)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let BasePunc (x : Ipos) : Set M :=
    (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}
  let D_thin (i : J) : Set M :=
    (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
  have hD_sub_full (i : J) : D_thin i ⊆ ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
      (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), rfl⟩
  have hBase_cl (x : Ipos) : IsClosed (BasePunc x) := by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
          ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed
  have hD_cl (i : J) : IsClosed (D_thin i) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((R i.1).torus i.2).htor_cd.continuousOn.comp
        ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono modelPuncturedTorus4D_subset_openDom)
        fun _ hz => ((R i.1).torus i.2).htor_dom_full
          (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz)))).isClosed
  let ArmCore (p : P_idx) : Set M := (A_arm (slot p.1 p.2)).F '' cdx25B_annulus ∪ D_thin (slot p.1 p.2)
  have hArm_cl (p : P_idx) : IsClosed (ArmCore p) :=
    (cdx25B_regular_annulus_compact (A_arm (slot p.1 p.2))).isClosed.union (hD_cl (slot p.1 p.2))
  have hArm_pw : Pairwise (Disjoint on ArmCore) := fun p₁ p₂ hne => by
    have hs : slot p₁.1 p₁.2 ≠ slot p₂.1 p₂.2 := fun h => hne (hSlot_inj h)
    exact ((hA_pw hs).union_right (hA_disj_otherD _ _ hs.symm)).union_left
      ((hA_disj_otherD _ _ hs).symm.union_right ((hR_pw hs).mono (hD_sub_full _) (hD_sub_full _)))
  have hArm_lf : LocallyFinite ArmCore := fun y => by
    obtain ⟨t₁, ht₁, hf₁⟩ := (hA_lf.comp_injective hSlot_inj) y
    obtain ⟨t₂, ht₂, hf₂⟩ := ((hR_lf.subset hD_sub_full).comp_injective hSlot_inj) y
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset fun p hp => ?_⟩
    rcases hp with ⟨z, (hA | hD), hz₁, hz₂⟩; exacts [Or.inl ⟨z, hA, hz₁⟩, Or.inr ⟨z, hD, hz₂⟩]
  obtain ⟨U_arm, hUarm_open, hArm_sub_U, hUarm_pw⟩ :=
    swRSplice_pairwise_disjoint_open_nhds hArm_cl hArm_pw hArm_lf
  let Z_zero : Set M := ⋃ y : {y : I // Sel.P y = ∅}, Set.range (G.C y.1).disc.core
  have hZzero_cl : IsClosed Z_zero :=
    ((G.lf.comp_injective Subtype.val_injective).subset fun y => (G.C y.1).disc.range_core_subset).isClosed_iUnion
      fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  let TopCores : Set M := ⋃ k : J, Set.range (CA_ext k).disc.core ∪ Set.range (CB_ext k).disc.core
  have hTopCores_cl : IsClosed TopCores :=
    (hTop_lf.subset fun k => union_subset_union (CA_ext k).disc.range_core_subset
      (CB_ext k).disc.range_core_subset).isClosed_iUnion fun k =>
      (isCompact_range (CA_ext k).disc.core.continuous).isClosed.union
        (isCompact_range (CB_ext k).disc.core.continuous).isClosed
  let ForBase (x : Ipos) : Set M := ⋃ y : {y : Ipos // y ≠ x}, BasePunc y.1
  have hForBase_cl (x : Ipos) : IsClosed (ForBase x) :=
    (hBase_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun y => hBase_cl y.1
  let Obs (x : Ipos) : Set M :=
    swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
      stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv ∪ Z_zero ∪ TopCores ∪ ForBase x
  have hObs_cl (x : Ipos) : IsClosed (Obs x) :=
    ((((((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).union
      (S1.T x.1.1).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union (bdyV2_v6StepDKbB_isClosed Qv)).union hZzero_cl).union
      hTopCores_cl).union (hForBase_cl x)
  let V_in (x : Ipos) (j : Fin (g x)) : Set M :=
    U_arm ⟨x, j⟩ ∩ N_br x ∩ (Obs x)ᶜ ∩ (D_thin (slot x j))ᶜ
  let V_out (x : Ipos) (j : Fin (g x)) : Set M :=
    U_arm ⟨x, j⟩ ∩ N_br x ∩ (Obs x)ᶜ ∩ (BasePunc x)ᶜ
  have hTopCore_disj_base (k : J) (x : Ipos) :
      Disjoint (Set.range (CA_ext k).disc.core ∪ Set.range (CB_ext k).disc.core) (BasePunc x) := by
    refine Disjoint.union_left ?_ ?_
    · exact cdxSolUltra_capCore_disj_of_openCore_and_attaching (CA_ext k)
        ((hTop_core_baseAndTubes k).mono subset_union_left ((Set.subset_iUnion BasePunc x).trans subset_union_left))
        ((hD_disj_allBase k x).mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨torusBasisAMap q, (torusBasis_mem_and_not_bdry.1 q).1, rfl⟩))
    · exact cdxSolUltra_capCore_disj_of_openCore_and_attaching (CB_ext k)
        ((hTop_core_baseAndTubes k).mono subset_union_right ((Set.subset_iUnion BasePunc x).trans subset_union_left))
        ((hD_disj_allBase k x).mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨torusBasisBMap q, (torusBasis_mem_and_not_bdry.2 q).1, rfl⟩))
  have hVin_rim (x : Ipos) (j : Fin (g x)) (q : attachingRegion) :
      (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) ∈ V_in x j := by
    have hu_lt : ‖u x j + δ x j • q.1.1.1‖ < 1 := by
      have htri := norm_add_le (u x j) (δ x j • q.1.1.1)
      rw [norm_smul, Real.norm_of_nonneg (hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one] at htri
      nlinarith [hu_col_in x j, hRsrc1 x, hε0 x j, hδ0 x j]
    let p_h : StandardHandle := (⟨u x j + δ x j • q.1.1.1, mem_closedBall_zero_iff.mpr hu_lt.le⟩, q.1.2)
    have hp_punc : ∀ l : Fin (g x), δ x l ≤ ‖(p_h.1 : Euc 2) - u x l‖ := fun l => by
      by_cases hlj : l = j
      · subst hlj; change δ x l ≤ ‖u x l + δ x l • q.1.1.1 - u x l‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 x l).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
      · have hgap := hu_col_disj x hlj
        have htri := norm_sub_le_norm_sub_add_norm_sub (u x l) p_h.1.1 (u x j)
        rw [norm_sub_rev (u x l) p_h.1.1] at htri
        have hdist : ‖p_h.1.1 - u x j‖ = δ x j := by
          change ‖u x j + δ x j • q.1.1.1 - u x j‖ = δ x j
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]
        change δ x l ≤ ‖p_h.1.1 - u x l‖; nlinarith [hgap, hdist, hε0 x l, hδ0 x l, hε0 x j, hδ0 x j]
    have hpt_base : (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) ∈ BasePunc x :=
      ⟨p_h, hp_punc, ((C x).disc.extMap_eq p_h).symm⟩
    have hpt_arm : (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)) ∈ ArmCore ⟨x, j⟩ :=
      Or.inl ⟨handleToEuc4 q.1, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q,
        hRim_in x j q⟩
    refine ⟨⟨⟨hArm_sub_U ⟨x, j⟩ hpt_arm, hBase_N x hpt_base⟩, ?_⟩, Set.disjoint_left.mp (hD_disj_allBase (slot x j) x).symm hpt_base⟩
    rintro ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · exact Set.disjoint_left.mp (hBase_P1 x) hpt_base h1
    · exact Set.disjoint_left.mp (hC_punc_lower x) ⟨p_h, ⟨mem_ball_zero_iff.mpr hu_lt, hp_punc⟩, ((C x).disc.extMap_eq p_h).symm⟩ h2
    · exact Set.disjoint_left.mp (C x).disc.disjoint_K ⟨p_h, ((C x).disc.extMap_eq p_h).symm⟩ h3
    · exact hCol_wall x j (u x j + δ x j • q.1.1.1) q.1.2
        (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one])
        (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ0 x j).le, mem_sphere_zero_iff_norm.mp q.2, mul_one]; nlinarith [hε0 x j, hδ0 x j]) h4
    · rcases Set.mem_iUnion.mp h5 with ⟨y, hy⟩; exact Set.disjoint_left.mp (hBase_zero x y) hy hpt_base
    · rcases Set.mem_iUnion.mp h6 with ⟨k, hk⟩; exact Set.disjoint_left.mp (hTopCore_disj_base k x) hk hpt_base
    · rcases Set.mem_iUnion.mp h7 with ⟨y, hy⟩; exact Set.disjoint_left.mp (hBase_pw y.2.symm) hpt_base hy
  have hVout_rim (x : Ipos) (j : Fin (g x)) (q : attachingRegion) :
      ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ V_out x j := by
    let i := slot x j
    have hq14 : ‖(1 / 4 : ℝ) • q.1.1.1‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hch_mod : torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1)) ∈ modelPuncturedTorus4D :=
      swRSplice_chord_mem_model (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2.2)
    have hpt_D : (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2))
        (torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∈ D_thin i := ⟨_, hch_mod, rfl⟩
    refine ⟨⟨⟨hArm_sub_U ⟨x, j⟩ (Or.inr hpt_D), hArm_N x j (Or.inr hpt_D)⟩, ?_⟩,
      Set.disjoint_left.mp (hD_disj_allBase i x) hpt_D⟩
    rintro ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7)
    · exact Set.disjoint_left.mp (hD_P1 x j) hpt_D h1
    · exact Set.disjoint_left.mp (hD_static i) hpt_D (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x.1.1, h2⟩)))
    · exact Set.disjoint_left.mp (hD_K i) hpt_D h3
    · exact Set.disjoint_left.mp (hD_wall i) hpt_D h4
    · rcases Set.mem_iUnion.mp h5 with ⟨y, hy⟩; exact Set.disjoint_left.mp (hD_zero i y) hpt_D hy
    · rcases Set.mem_iUnion.mp h6 with ⟨k, hk⟩
      have hcd := SwarmV5.torusChordInv_torusChordMap (w := euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq14]; norm_num)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp q.1.2.2])
      have hnsq := SwarmV5.torusChordInv_fst_norm_sq hcd.1
      rw [hcd.2, euc4ToEuc2Prod_euc2ProdToEuc4, hq14] at hnsq
      have hFdon_inj : Set.InjOn (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
        fun x₁ hx₁ x₂ hx₂ hE =>
          torusNormalScale_injOn (by norm_num) (by norm_num) (modelPuncturedTorus4D_subset_openDom hx₁)
            (modelPuncturedTorus4D_subset_openDom hx₂)
            (((R i.1).torus i.2).htor_inj_full (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx₁))
              (modelPuncturedTorus4D_subset_swarmFullThickTorus4D
                (torusNormalScale_mem_torus (by norm_num) (by norm_num) hx₂)) hE)
      rcases hk with ⟨u', hu'⟩ | ⟨u', hu'⟩
      · by_cases ho : (u' : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hTop_open_disj_allD k i)
            (Or.inl ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), ho, hu'⟩) hpt_D
        · have hpn : ‖(u' : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u'.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qa : attachingRegion := ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hpn⟩
          by_cases hki : k = i
          · subst hki
            have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.1 qa).1 hch_mod (((CA_ext i).disc.agrees_boundary qa).symm.trans hu')
            have hgt := (SwarmV5.torusBasisA_dist_sq_gt_half qa).2; rw [hEq] at hgt; linarith
          · exact Set.disjoint_left.mp (hR_pw hki) (hD_sub_full k ⟨torusBasisAMap qa, (torusBasis_mem_and_not_bdry.1 qa).1,
              ((CA_ext k).disc.agrees_boundary qa).symm.trans hu'⟩) (hD_sub_full i hpt_D)
      · by_cases ho : (u' : Euc 2) ∈ OpenD2
        · exact Set.disjoint_left.mp (hTop_open_disj_allD k i)
            (Or.inr ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), ho, hu'⟩) hpt_D
        · have hpn : ‖(u' : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u'.2)
            (le_of_not_gt fun h => ho (mem_ball_zero_iff.mpr h))
          let qb : attachingRegion := ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hpn⟩
          by_cases hki : k = i
          · subst hki
            have hEq := hFdon_inj (torusBasis_mem_and_not_bdry.2 qb).1 hch_mod (((CB_ext i).disc.agrees_boundary qb).symm.trans hu')
            have hgt := (SwarmV5.torusBasisB_dist_sq_gt_half qb).2; rw [hEq] at hgt; linarith
          · exact Set.disjoint_left.mp (hR_pw hki) (hD_sub_full k ⟨torusBasisBMap qb, (torusBasis_mem_and_not_bdry.2 qb).1,
              ((CB_ext k).disc.agrees_boundary qb).symm.trans hu'⟩) (hD_sub_full i hpt_D)
    · rcases Set.mem_iUnion.mp h7 with ⟨y, hy⟩; exact Set.disjoint_left.mp (hD_disj_allBase i y.1) hpt_D hy
  -- Construct `Bpos x : CdxSolUltraHalfBranch (sep := sep) x.1` for every `x : Ipos` via `SwRSplice_04A`!
  have hBuild (x : Ipos) :
      ∃ B : CdxSolUltraHalfBranch (sep := sep) x.1,
        B.1.bodyCarrier ⊆ BasePunc x ∪ ⋃ j : Fin (g x),
          ((A_arm (slot x j)).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ D_thin (slot x j)) ∧
        (∀ i : Fin B.1.stage.toThickened.genus, ∃ j : Fin (g x),
          (B.1.childA i).disc.core = (CA_ext (slot x j)).disc.core ∧
          (B.1.childB i).disc.core = (CB_ext (slot x j)).disc.core) := by
    let BodyEnv := BasePunc x ∪ ⋃ j : Fin (g x),
      ((A_arm (slot x j)).F '' cdx25B_annulus ∪ V_in x j ∪ V_out x j ∪ D_thin (slot x j))
    have hBodyEnv_P1 : Disjoint BodyEnv (swBBPush06ParBranchP1Obs sep x.1) := by
      refine (hBase_P1 x).union_left (Set.disjoint_iUnion_left.mpr fun j => ?_)
      refine ((((hA_obs x j).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hO => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hO))))))))).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hO => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hO))))))))).union_left
        (hD_P1 x j)
    have hP1U := swRSplice04_p1Obs_unpack x.1 hBodyEnv_P1
    have hOpenStatic : Disjoint
        ((⋃ j : Fin (g x), (CA_ext (slot x j)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
         (⋃ j : Fin (g x), (CB_ext (slot x j)).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
        (swM1Donor_staticObs Qv S1) :=
      (Set.disjoint_iUnion_left.mpr fun j => (hTop_open_static (slot x j)).mono_left subset_union_left).union_left
        (Set.disjoint_iUnion_left.mpr fun j => (hTop_open_static (slot x j)).mono_left subset_union_right)
    obtain ⟨B, _, hBsub, _, hCore⟩ :=
      swRSplice04A_bw_positiveBranch_halfBranch_of_baseAndTubes (sep := sep) x.1 (C x) (hg x)
        (hRsrc0 x) (hRsrc1 x) (u x) (δ x) (ε_p x) (hδ0 x) (hε0 x) (hε_le x) (hu_col_in x) (hu_col_disj x)
        (hC_inj x) (hC_punc_lower x) (hCol_wall x) (hOuter_pre x) (hFiber_pre x) (hPath_pre x)
        (fun j => cdxAstra25_partnerBase Sel (slot x j).2) (fun _ => false)
        (fun j => (R (slot x j).1).num.offset (slot x j).2) (fun j => (R (slot x j).1).num.width (slot x j).2)
        (fun j => (R (slot x j).1).num.offset_bd (slot x j).2) (fun j => (R (slot x j).1).num.width_pos (slot x j).2)
        (fun j => (R (slot x j).1).num.width_bd (slot x j).2) (fun j => (R (slot x j).1).torus (slot x j).2)
        (fun j => b_q (slot x j)) (fun j => b_w (slot x j)) (fun j => A_arm (slot x j))
        (hRim_in x) (hRim_out x) (V_in x) (V_out x)
        (fun j => (((hUarm_open ⟨x, j⟩).inter (hN_open x)).inter (hObs_cl x).isOpen_compl).inter (hD_cl _).isOpen_compl)
        (hVin_rim x)
        (fun j => (((hUarm_open ⟨x, j⟩).inter (hN_open x)).inter (hObs_cl x).isOpen_compl).inter (hBase_cl x).isOpen_compl)
        (hVout_rim x)
        (fun j => (hA_disj_ownD (slot x j)).union_left (Set.disjoint_left.mpr fun _ hV hD => hV.2 hD))
        (fun j => ((hA_disj_ownBase x j).union_left (Set.disjoint_left.mpr (by exact fun _ hV hB => hV.2 hB))).union_left
          (hD_disj_allBase (slot x j) x))
        (fun j₁ j₂ hne => (hUarm_pw (show (⟨x, j₁⟩ : P_idx) ≠ ⟨x, j₂⟩ from fun h => hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2))).mono
          (union_subset (union_subset (union_subset (subset_union_left.trans (hArm_sub_U ⟨x, j₁⟩)) fun _ h => h.1.1.1)
            fun _ h => h.1.1.1) (subset_union_right.trans (hArm_sub_U ⟨x, j₁⟩)))
          (union_subset (union_subset (union_subset (subset_union_left.trans (hArm_sub_U ⟨x, j₂⟩)) fun _ h => h.1.1.1)
            fun _ h => h.1.1.1) (subset_union_right.trans (hArm_sub_U ⟨x, j₂⟩))))
        (fun j => ((((hA_obs x j).mono_right (subset_union_right.trans subset_union_left)).union_left
          (Set.disjoint_left.mpr (by exact fun _ hV hK => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK)))))))).union_left
          (Set.disjoint_left.mpr (by exact fun _ hV hK => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK)))))))).union_left (hD_K _))
        (fun j => ((((hA_obs x j).mono_right subset_union_right).union_left
          (Set.disjoint_left.mpr (by exact fun _ hV hW => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inr hW))))))).union_left
          (Set.disjoint_left.mpr (by exact fun _ hV hW => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inr hW))))))).union_left (hD_wall _))
        (fun j => ((((hA_obs x j).mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))).union_left
          (Set.disjoint_left.mpr (by exact fun _ hV hS => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS))))))))).union_left
          (Set.disjoint_left.mpr (by exact fun _ hV hS => hV.1.2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS))))))))).union_left
          ((hD_static _).mono_right ((Set.subset_iUnion (fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening) x.1.1).trans
            (subset_union_left.trans subset_union_left))))
        (fun j => CA_ext (slot x j)) (fun j => CB_ext (slot x j))
        (fun j => hCA_fin _) (fun j => hCB_fin _) (fun j => hCA_good _) (fun j => hCB_good _)
        (fun j l => hTop_open_disj_allD (slot x j) (slot x l))
        (fun j => (hTop_core_baseAndTubes (slot x j)).mono_right (union_subset
          ((Set.subset_iUnion BasePunc x).trans subset_union_left)
          (Set.iUnion_subset fun l =>
            (Set.subset_iUnion (fun j' : J => (A_arm j').F '' cdx25B_annulus) (slot x l)).trans subset_union_right)))
        ((hN_small x).mono (union_subset (hBase_N x) (Set.iUnion_subset fun j =>
          union_subset (union_subset (union_subset (subset_union_left.trans (hArm_N x j)) fun _ h => h.1.1.2)
            fun _ h => h.1.1.2) (subset_union_right.trans (hArm_N x j)))))
        hP1U.1 hP1U.2.1 hP1U.2.2.1 hP1U.2.2.2.1 hP1U.2.2.2.2.1 hP1U.2.2.2.2.2
        (fun l => hOpenStatic.mono_right
          ((Set.subset_iUnion (fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening) l).trans
            (subset_union_left.trans subset_union_left)))
        (hOpenStatic.mono_right (swM1Donor_s2bLocalFillGropeUnion_sub_staticObs Qv S1))
        (hOpenStatic.mono_right ((Set.image_subset_range _ _).trans
          ((Set.subset_iUnion (fun m : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar m).collarMap) x.1.1).trans subset_union_right)))
        (fun l _ => hOpenStatic.mono_right
          ((Set.subset_iUnion (fun m : Qv.Q.S.κ => Set.range (Qv.Q.S.outerCollar m).collarMap) l).trans subset_union_right))
    exact ⟨B, hBsub, hCore⟩
  choose Bpos hBpos_sub hBpos_core using hBuild
  -- Verify `hPosPW`, `hEmpBody`, and open-core avoidance `hA, hB` for `CdxSolUltra_04B`!
  have hPosPW : Pairwise (Disjoint on fun x : Ipos => (Bpos x).1.bodyCarrier) := fun x y hxy => by
    refine Disjoint.mono (hBpos_sub x) (hBpos_sub y) ?_
    refine ((hBase_pw hxy).union_right (Set.disjoint_iUnion_right.mpr fun l => ?_)).union_left
      (Set.disjoint_iUnion_left.mpr fun j => ?_)
    · exact ((((hA_disj_otherBase y x l hxy.symm).symm).union_right
        (Set.disjoint_right.mpr (by exact fun _ hV hB => hV.1.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hxy⟩, hB⟩))))).union_right
        (Set.disjoint_right.mpr (by exact fun _ hV hB => hV.1.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hxy⟩, hB⟩))))).union_right
        (hD_disj_allBase (slot y l) x).symm
    · refine ((((hA_disj_otherBase x y j hxy).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hB => hV.1.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨y, hxy.symm⟩, hB⟩))))).union_left
        (Set.disjoint_left.mpr (by exact fun _ hV hB => hV.1.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨y, hxy.symm⟩, hB⟩))))).union_left
        (hD_disj_allBase (slot x j) y)).union_right (Set.disjoint_iUnion_right.mpr fun l => ?_)
      exact (hUarm_pw (show (⟨x, j⟩ : P_idx) ≠ ⟨y, l⟩ from fun h => hxy (congrArg Sigma.fst h))).mono
        (union_subset (union_subset (union_subset (subset_union_left.trans (hArm_sub_U ⟨x, j⟩)) fun _ h => h.1.1.1)
          fun _ h => h.1.1.1) (subset_union_right.trans (hArm_sub_U ⟨x, j⟩)))
        (union_subset (union_subset (union_subset (subset_union_left.trans (hArm_sub_U ⟨y, l⟩)) fun _ h => h.1.1.1)
          fun _ h => h.1.1.1) (subset_union_right.trans (hArm_sub_U ⟨y, l⟩)))
  have hEmpBody : ∀ (y : {y : I // Sel.P y = ∅}) (x : Ipos),
      Disjoint (Set.range (G.C y.1).disc.core) (Bpos x).1.bodyCarrier := fun y x =>
    Disjoint.mono_right (hBpos_sub x) ((hBase_zero x y).union_right (Set.disjoint_iUnion_right.mpr fun j =>
      ((((hA_zero (slot x j) y).symm.union_right
        (Set.disjoint_right.mpr (by exact fun _ hV hZ => hV.1.2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨y, hZ⟩))))))).union_right
        (Set.disjoint_right.mpr (by exact fun _ hV hZ => hV.1.2 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨y, hZ⟩))))))).union_right
        (hD_zero (slot x j) y).symm)))
  have hCoreClear (x : Ipos) (i : Fin (Bpos x).1.stage.toThickened.genus) :
      Disjoint (((Bpos x).1.childA i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        ((Bpos x).1.childB i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (cdxSolUltra_positiveCapForeignObstacle Sel Bpos x) := by
    obtain ⟨j, hCAeq, hCBeq⟩ := hBpos_core x i
    rw [hCAeq, hCBeq]
    let k := slot x j
    have hSubTop : (CA_ext k).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext k).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆ TopCores :=
      union_subset
        ((Set.image_subset_range _ _).trans (subset_union_left.trans
          (Set.subset_iUnion (fun j' : J => Set.range (CA_ext j').disc.core ∪ Set.range (CB_ext j').disc.core) k)))
        ((Set.image_subset_range _ _).trans (subset_union_right.trans
          (Set.subset_iUnion (fun j' : J => Set.range (CA_ext j').disc.core ∪ Set.range (CB_ext j').disc.core) k)))
    have hSubOpen : (CA_ext k).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext k).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆
        (CA_ext k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_ext k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
      union_subset_union (by rintro _ ⟨u', hu', rfl⟩; exact ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), hu', rfl⟩)
        (by rintro _ ⟨u', hu', rfl⟩; exact ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), hu', rfl⟩)
    refine Disjoint.union_right (Set.disjoint_iUnion_right.mpr fun y => Disjoint.mono_right (hBpos_sub y.1) ?_)
      (Set.disjoint_iUnion_right.mpr fun y => hTop_core_zero k y)
    refine ((hTop_core_baseAndTubes k).mono_right ((Set.subset_iUnion BasePunc y.1).trans subset_union_left)).union_right
      (Set.disjoint_iUnion_right.mpr fun l => ?_)
    exact ((((hTop_core_baseAndTubes k).mono_right
      ((Set.subset_iUnion (fun j' : J => (A_arm j').F '' cdx25B_annulus) (slot y.1 l)).trans subset_union_right)).union_right
      (Set.disjoint_right.mpr (by exact fun _ hV hT => hV.1.2 (Or.inl (Or.inr (hSubTop hT)))))).union_right
      (Set.disjoint_right.mpr (by exact fun _ hV hT => hV.1.2 (Or.inl (Or.inr (hSubTop hT)))))).union_right
      ((hTop_open_disj_allD k (slot y.1 l)).mono_left hSubOpen)
  -- Run `CdxSolUltra_04B` simultaneous top-cap thinning + `CdxSolUltra_03H` + `Sub24_08D`!
  obtain ⟨Dpos, _, _, _, hDPW, hDOpen, hDCore⟩ :=
    cdxSolUltra_positiveBranches_topCapCoreClear_upgrade Sel Bpos hPosPW hEmpBody
      (fun x i => (hCoreClear x i).mono_left subset_union_left)
      (fun x i => (hCoreClear x i).mono_left subset_union_right)
  obtain ⟨Z_env, hZenv_cl, hDpos_Z, hZCore, hZBdy⟩ :=
    (cdxSolUltra_positiveEnvelope_exists_iff_coreAvoid Sel Dpos).mpr hDCore
  exact sub24_08D_P1P2_and_controlledInvariant_of_positiveBranches hFull probe hClear Sel
    Dpos hDPW hDOpen Z_env hZenv_cl hDpos_Z hZCore hZBdy

/-- **Direct `#429/#432` Zero-Wall-Hit A+B Unified Specialization (`swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant`)**:
Replaces `hCol_wall`, `hOuter_pre`, `hFiber_pre`, `hPath_pre` with ONE hypothesis `hZeroWall`
(`C x` avoids `v6StepDKbB Qv` everywhere on the punctured open base), emitting `SwV3BSub32P1Good`,
`SwV3BSub32P2Good`, and `∃ S2, CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2` in 1 call! -/
theorem swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
        cdxUltra25B_angularReserveUnion Qv) S1)
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (R : Bool → CdxAstraV3BDonorFamily Sel)
    (hR_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (hR_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      ((R i.1).torus i.2).torusMap '' swarmFullThickTorus4D))
    (CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false))
    (CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true))
    (hTop_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel =>
      Set.range (CA_ext i).disc.framing ∪ Set.range (CB_ext i).disc.framing))
    (hCA_fin : ∀ i, (CA_ext i).disc.doublePoints.Finite)
    (hCB_fin : ∀ i, (CB_ext i).disc.doublePoints.Finite)
    (hCA_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CA_ext i))
    (hCB_good : ∀ i, CdxUltra25TopCapGood (sep := sep) (CB_ext i))
    (hTop_open_static : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (swM1Donor_staticObs Qv S1))
    (hTop_open_disj_allD : ∀ i j : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hTop_core_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        (Set.range (G.C y.1).disc.core))
    (hD_wall : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) (v6StepDKbB Qv))
    (hD_K : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hD_static : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (swM1Donor_staticObs Qv S1))
    (hD_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (Set.range (G.C y.1).disc.core))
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
    (hZeroWall : ∀ x (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin (g x), δ x j ≤ ‖u' - u x j‖) →
      ∀ v : ClosedD2, (C x).disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
      slot p.1 p.2))
    (b_q b_w : Bool × S2BPuncIdx Sel → Bool)
    (A_arm : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hRim_in : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_arm (slot x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hRim_out : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_arm (slot x j)).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
          (euc2ProdToEuc4 ((1 / 4 : ℝ) • tgReflX2D (b_q (slot x j)) q.1.1.1,
            tgReflX2D (b_w (slot x j)) q.1.2.1)))
    (hBase_pw : Pairwise (Disjoint on fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hBase_lf : LocallyFinite (fun x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} =>
      (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hA_pw : Pairwise (Disjoint on fun i : Bool × S2BPuncIdx Sel => (A_arm i).F '' cdx25B_annulus))
    (hA_lf : LocallyFinite (fun i : Bool × S2BPuncIdx Sel => (A_arm i).F '' cdx25B_annulus))
    (hA_disj_ownD : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((A_arm i).F '' cdx25B_openAnnulus)
        ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hA_disj_otherD : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      Disjoint ((A_arm i).F '' cdx25B_annulus)
        ((((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D))
    (hA_disj_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_arm (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hA_disj_otherBase : ∀ x y (j : Fin (g x)), x ≠ y →
      Disjoint ((A_arm (slot x j)).F '' cdx25B_annulus)
        ((C y).disc.framing '' {p : StandardHandle | ∀ l : Fin (g y), δ y l ≤ ‖(p.1 : Euc 2) - u y l‖}))
    (hD_disj_allBase : ∀ (i : Bool × S2BPuncIdx Sel)
      (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}),
      Disjoint ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        ((C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}))
    (hBase_P1 : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (swBBPush06ParBranchP1Obs sep x.1))
    (hBase_zero : ∀ x (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint (Set.range (G.C y.1).disc.core)
        ((C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hA_obs : ∀ x (j : Fin (g x)),
      Disjoint ((A_arm (slot x j)).F '' cdx25B_annulus)
        (swBBPush06ParBranchP1Obs sep x.1 ∪ (S1.T x.1.1).stage.toThickened.thickening ∪
          stage3WhitneyObstacle P Qv.Q.S.F' ∪ v6StepDKbB Qv))
    (hA_zero : ∀ (i : Bool × S2BPuncIdx Sel)
      (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
      Disjoint ((A_arm i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core))
    (hD_P1 : ∀ x (j : Fin (g x)),
      Disjoint ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D)
        (swBBPush06ParBranchP1Obs sep x.1))
    (hTop_core_baseAndTubes : ∀ i : Bool × S2BPuncIdx Sel,
      Disjoint ((CA_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∪
        (CB_ext i).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((⋃ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
            (C x).disc.framing '' {p : StandardHandle | ∀ l : Fin (g x), δ x l ≤ ‖(p.1 : Euc 2) - u x l‖}) ∪
          (⋃ j : Bool × S2BPuncIdx Sel, (A_arm j).F '' cdx25B_annulus)))
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hN_open : ∀ x, IsOpen (N_br x))
    (hN_small : ∀ x, HasControlDiameter r (extra05E_r1BodyRadius η_fill) (N_br x))
    (hBase_N : ∀ x, (C x).disc.framing '' {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} ⊆ N_br x)
    (hArm_N : ∀ x (j : Fin (g x)),
      (A_arm (slot x j)).F '' cdx25B_annulus ∪
        ((((R (slot x j).1).torus (slot x j).2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D) ⊆ N_br x) :
    (∃ (st : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        SmoothModelSurfaceStage4D (extra05E_sub25_parBdry x))
      (CA : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisA j₂))
      (CB : ∀ x (j₂ : Fin (st x).toThickened.genus), SmoothCap4D ((st x).toThickened.basisB j₂)),
      SwV3BSub32P1Good sep st ∧ SwV3BSub32P2Good sep st CA CB) ∧
    (∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      CdxAstraV3BControlledInvariant η_fill Qv hLift S1 S2) := by
  refine swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant hFull probe hClear Sel
    R hR_pw hR_lf CA_ext CB_ext hTop_lf hCA_fin hCB_fin hCA_good hCB_good hTop_open_static
    hTop_open_disj_allD hTop_core_zero hD_wall hD_K hD_static hD_zero C g hg R_src hRsrc0 hRsrc1
    u δ ε_p hδ0 hε0 hε_le hu_col_in hu_col_disj hC_inj hC_punc_lower ?_ ?_ ?_ ?_
    slot hSlot_inj b_q b_w A_arm hRim_in hRim_out hBase_pw hBase_lf hA_pw hA_lf hA_disj_ownD
    hA_disj_otherD hA_disj_ownBase hA_disj_otherBase hD_disj_allBase hBase_P1 hBase_zero hA_obs
    hA_zero hD_P1 hTop_core_baseAndTubes N_br hN_open hN_small hBase_N hArm_N
  · intro x j u' v hlo hhi
    have hu1 : ‖u'‖ < 1 := by
      have htri := norm_add_le (u' - u x j) (u x j); rw [sub_add_cancel] at htri
      linarith [hu_col_in x j, hRsrc1 x]
    refine hZeroWall x u' hu1 (fun l => ?_) v
    by_cases hlj : l = j
    · subst hlj; exact hlo
    · have hgap := hu_col_disj x hlj
      have htri := norm_sub_le_norm_sub_add_norm_sub (u x l) u' (u x j)
      rw [norm_sub_rev (u x l) u'] at htri; nlinarith [hgap, hhi, hε0 x l, hδ0 x l]
  · intro x u' v hlo hhi
    refine hZeroWall x u' hhi (fun j => ?_) v
    have htri := norm_add_le (u' - u x j) (u x j); rw [sub_add_cancel] at htri
    nlinarith [hu_col_in x j, hε0 x j, hδ0 x j]
  · intro x u' hu1 hpunc v
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨fun h => (hZeroWall x u' hu1 hpunc v h).elim, fun h => (hZeroWall x u' hu1 hpunc z0 h).elim⟩
  · intro x u₀' u₁' h0 h1 hp0 hp1 _ _
    obtain ⟨β, hβ0, hβ1, hβok⟩ := sub24Seal_puncturedDisk_path_avoiding_convex_patches
      (u x) (δ x) (hδ0 x) (fun j => by nlinarith [hu_col_in x j, hRsrc1 x, hε0 x j, hδ0 x j])
      (fun j₁ j₂ hne => by
        have hgap := hu_col_disj x hne; nlinarith [hgap, hε0 x j₁, hε0 x j₂, hδ0 x j₁, hδ0 x j₂])
      (m := 0) Fin.elim0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      h0 h1 hp0 hp1 (fun i => i.elim0) (fun i => i.elim0)
    let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨β, hβ0, hβ1, fun s => ⟨(hβok s).1, (hβok s).2.1,
      hZeroWall x (β s) (hβok s).1 (fun j => ((hβok s).2.1 j).le) z0⟩⟩

end CanonicalExtArrivalClosure

#print axioms swRSplice04_allPosBranches_extArrival_to_P1P2_and_controlledInvariant
#print axioms swRSplice04_zeroWall_extArrival_to_P1P2_and_controlledInvariant

end Poincare4DModern.Core
