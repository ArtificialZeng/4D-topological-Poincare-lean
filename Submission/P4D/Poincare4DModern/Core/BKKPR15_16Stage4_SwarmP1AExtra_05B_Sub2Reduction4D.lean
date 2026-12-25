import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05A_CanonicalInv24D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2` — 2nd-Level Top-Down Reduction
(`BKKPR15_16Stage4_SwarmP1AExtra_05B_Sub2Reduction4D`)

Implements Claude Lead Msg 11 §3(a) (`coord_lead/W2/CLAUDE_LEAD_MSG_11.md`): 2nd-level top-down
reduction of **`P1AStage4Sub2_Round1BranchHandoff Extra SwarmP1AExtraCanonicalInv2`** into
**5 named Obstruction-7/8/9-free geometric sublemmas** matching BKKPR Prop. 16.2 Round 1
(pp. 233–236, Figs. 16.7–16.12), parameterized over ANY decoupled `Extra : P1AStage3ExtraPred`
(and instantiated to BOTH `SwarmP1AStage3ExtraCorePred` and `SwarmP1AStage3ExtraFullPred`):

1. `P1AExtraSub2_1_OutwardCaps Extra` — clean outward A/B caps + closed `carrierUnion` placed into
   `Z_extra` BEFORE Stage-1 `S1` (fixes Obstructions 7B, 9B, 9C).
2. `P1AExtraSub2_2_NativeScaleFill` — native-scale simultaneous `SwarmFilledPairing` at
   `extra05_r1PreSlabRadius η_fill` (6 full `chain3` steps below `topCap`, bypassing the 54× gap).
3. `P1AExtraSub2_3_SlabCupRetraction Extra` — simultaneous continuous 5-face cup retraction clearing
   every filling disc off `⋃ m, swarmRound2ModelExactNeckAndSlab Qv m` into closed `Z_fill_slab` at
   `extra05_r1SlabClearRadius η_fill` (zero smoothness/Lipschitz regularity required).
4. `P1AExtraSub2_4_Round1CapSeparation Extra` — BKKPR Prop. 16.2 Step 2 (Figs. 16.9–16.11):
   simultaneous Whitney separation separating updated transverse caps `(M_A1, M_B1)` from updated
   Stage-1 parallel subcaps `C_par1` at `extra05_r1CapRadius η_fill`.
5. `P1AExtraSub2_5_WideShellTubedBranches Extra` — BKKPR Prop. 16.2 Step 3 (Fig. 16.12):
   post-`y_min` wide-shell pushed-branch bundle (no unpunctured `coarseBodyEnv`, fixing Obs 9A & 9D),
   live-wired inside this module through `SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches`
   (`53,527`) and `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches`!

NOTE on `ExtraCorePred` vs `ExtraFullPred`:
- `Sub2.1` and `Sub2.3` are **unconditionally discharged** under `SwarmP1AStage3ExtraFullPred`
  (`61,804`, L181) in companion `05D_Sub2Closures4D.lean` (`Sub2.2` holds unconditionally for ALL
  `Extra`, including `ExtraCorePred`). Under bare `ExtraCorePred` (missing `cap_outer_meridian_disj`),
  `Sub2.3` needs the `ExtraFull` upgrade queued at L181.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub2Structures

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Clean outward-repaired Stage-3 A/B cap family placed into `Z_extra` BEFORE Stage-1 `S1`
(prevents Obstructions 7B, 9B, 9C). -/
structure Extra05OutwardCaps
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (η_cap : ControlRadius) where
  capA : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k))
  capB : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validB : SwarmP1AExtraValidCapB Qv hLift η_cap capB
  capA_small : ∀ k, HasControlDiameter r η_cap (Set.range (capA k).disc.framing)
  capA_disj_whitney : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  capB_disj_whitney : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.S.whitney l).core)
  capA_disj_collar : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  capB_disj_collar : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  capA_open_disj_ownBody : ∀ k : Qv.Q.S.κ,
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening
  capA_open_disj_ownPar : ∀ k (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint ((capA k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
  capA_disj_foreignBody : ∀ k l : Qv.Q.S.κ, k ≠ l →
    Disjoint (Set.range (capA k).disc.framing) (Qv.Q.transverseSurface l).body.thickening
  capB_disj_foreignBody : ∀ k l : Qv.Q.S.κ, k ≠ l →
    Disjoint (Set.range (capB k).disc.framing) (Qv.Q.transverseSurface l).body.thickening
  capA_disj_punc : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing)
  capB_disj_punc : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (Qv.Q.torusPuncture l).framing)
  carrierUnion_closed :
    IsClosed (⋃ k : Qv.Q.S.κ, Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)

/-- Global closed union of outward A/B cap framings passed as `Z_extra` into Stage-1 `Sub1`. -/
def Extra05OutwardCaps.carrierUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_cap : ControlRadius} (oc : Extra05OutwardCaps Qv hLift η_cap) : Set M :=
  ⋃ k : Qv.Q.S.κ, Set.range (oc.capA k).disc.framing ∪ Set.range (oc.capB k).disc.framing

/-- Automatic exact-dual clearance of Stage-1 tori, retained bases, and `.localFill` balls
from any `Z_extra = oc.carrierUnion`-clear Stage-1 handoff `S1`. -/
lemma Extra05OutwardCaps.stage1_clear_exactDual
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_cap : ControlRadius} (oc : Extra05OutwardCaps Qv hLift η_cap)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε oc.carrierUnion S1) :
    (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (oc.capB k))) ∧
    (∀ k l : Qv.Q.S.κ,
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (Set.range (oc.capB k).disc.core)) ∧
    (∀ k l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
      Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv k (oc.capB k))) := by
  have hCoreSub (k : Qv.Q.S.κ) : Set.range (oc.capB k).disc.core ⊆ oc.carrierUnion :=
    (oc.capB k).disc.range_core_subset.trans
      (subset_union_right.trans (Set.subset_iUnion (fun m =>
        Set.range (oc.capA m).disc.framing ∪ Set.range (oc.capB m).disc.framing) k))
  have hInnerSub (k : Qv.Q.S.κ) :
      (oc.capB k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆ oc.carrierUnion :=
    (Set.image_subset_range _ _).trans (hCoreSub k)
  refine ⟨fun k l j => ?_, fun k l => (hClear.2.2.2.2.1 l).mono_right (hCoreSub k),
    fun k l j hnot => ?_⟩
  · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (oc.capB k) (oc.validB.hCollar k)]
    refine Disjoint.union_right (hClear.2.1 k l j) ?_
    have hEx := hClear.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right ((hInnerSub k).trans (subset_union_left.trans subset_union_left))
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hEx; obtain ⟨K_n, _, hsub, hKn_disj⟩ := hEx
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear.1 ⟨l, j, hpar⟩
      obtain ⟨_, _, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α := by rw [← hα_eq]; exact hpb.1
      have hα200 : α ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ ≤ α / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      exact Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right ((hInnerSub k).trans (subset_union_left.trans subset_union_left)))
        ((oc.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0 hρ8).symm.mono_right (Set.image_subset_range _ _)))
  · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (oc.capB k) (oc.validB.hCollar k)]
    have hEx := hClear.2.2.2.1 l j
    cases hk : S1.kind l j with
    | parallelTorus => exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hEx
      have hball : (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
        (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) :=
        Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
      exact Disjoint.union_right
        (hEx.1.mono hball ((Set.subset_iUnion (fun m =>
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans (subset_union_right.trans subset_union_left)))
        (hEx.1.mono hball ((hInnerSub k).trans (subset_union_left.trans subset_union_left)))

/-- Generic free-radius structure for **BKKPR Prop. 16.2 Step 2 (`Sub2.4`)**
(avoids unfolding `stage4TwoRoundEta_v4` during structure elaboration). -/
structure Extra05Round1SeparatedCapsGen
    {η : ControlRadius} (η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  M_A1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k))
  M_B1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validMB1 : SwarmP1AExtraValidCapB Qv hLift η_r1 M_B1
  hMA1_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_A1 k).disc.framing)
  hMA1_finDP : ∀ k, (M_A1 k).disc.doublePoints.Finite
  hMA1_open_disj_ownBody : ∀ k : Qv.Q.S.κ,
    Disjoint ((M_A1 k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening
  hMA1_open_disj_ownPar : ∀ k (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
    Disjoint ((M_A1 k).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((SwarmV5.swarmLiftParTorus Qv hLift k sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D)
  hMA1_outerCollar : ∀ k l, Disjoint (Set.range (M_A1 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMA1_whitney : ∀ k l, Disjoint (Set.range (M_A1 k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hM1_clear_stage1Tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  hM1_clear_retBase : ∀ k l,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (M_A1 k).disc.core ∪ Set.range (M_B1 k).disc.core)
  hM1_clear_localFill : ∀ k l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  C_parA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j)
  C_parB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j)
  hCpar_small : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    HasControlDiameter r η_r1 (Set.range (C_parA k j h).disc.framing) ∧
    HasControlDiameter r η_r1 (Set.range (C_parB k j h).disc.framing)
  hCpar_disj_M1 : ∀ m k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    let Z_M := Set.range (M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (M_B1 m)
    Disjoint (Set.range (C_parA k j h).disc.core) Z_M ∧
    Disjoint (Set.range (C_parB k j h).disc.core) Z_M
  hCpar_finDP : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    (C_parA k j h).disc.doublePoints.Finite ∧ (C_parB k j h).disc.doublePoints.Finite
  Z_fill_sep : Set M
  hZfill_closed : IsClosed Z_fill_sep
  hZfill_disj : Disjoint Z_fill_sep (extra05_bodyAndNeckSlabObs Qv)
  hM1_pair : ∀ (k m : Qv.Q.S.κ) (isB : Bool),
    let f := if isB then (M_B1 k).disc.core else (M_A1 k).disc.core
    let g := (M_B1 m).disc.core
    let S := {p : ClosedD2 × ClosedD2 | ((k, isB), p.1) ≠ ((m, true), p.2) ∧ f p.1 = g p.2}
    ∃ pair : SwarmV5.SwarmFilledPairing r η_r1
        (extra05_bodyAndNeckSlabObs Qv) f g S
        (fun p => manifoldTransverseSign4D P.orient
          (if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc)
          (discCoreMap4D (M_B1 m).disc) p.1.1 p.2.1),
      ∀ p : S, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
            (pair.hit p) (pair.hit (pair.inv p)) z) ∧
        Set.range D ⊆ Z_fill_sep ∧
        HasControlDiameter r η_r1 (Set.range D)

/-- Output of **BKKPR Prop. 16.2 Step 2 (`Sub2.4`)**: updated transverse caps `(M_A1, M_B1)`
separated from updated Stage-1 parallel subcaps `(C_parA, C_parB)` at `extra05_r1CapRadius η_fill`. -/
abbrev Extra05Round1SeparatedCaps
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  Extra05Round1SeparatedCapsGen (extra05_r1CapRadius η_fill) Qv hLift S1

/-- Generic free-radius structure for **BKKPR Prop. 16.2 Step 3 (`Sub2.5`)**. -/
structure Extra05PushedBranchBundleGen
    {η : ControlRadius} (η_branch η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsGen η_r1 Qv hLift S1) : Type where
  S_lower : Qv.Q.S.κ → Set M
  branchA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (sep.hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j) (S_lower k)
  branchB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (sep.hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j) (S_lower k)
  hPw : Pairwise fun x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
    Disjoint
      (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).bodyEnv | .inr j, h => (branchB x.1 j h).bodyEnv)
      (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  hOpen_other : ∀ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, x ≠ y →
    Disjoint
      (match x.2.1, x.2.2 with | .inl j, h => (branchA x.1 j h).openCapsEnv | .inr j, h => (branchB x.1 j h).openCapsEnv)
      (match y.2.1, y.2.2 with | .inl j, h => (branchA y.1 j h).bodyEnv | .inr j, h => (branchB y.1 j h).bodyEnv)
  Ψ : SmoothDiffeo4D M
  bA' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (sep.hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisA j)
        (S1.T k).stage.toThickened.thickening
  bB' : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (sep.hG_eq k)) →
      SwarmV5.SwarmOblig2BPushedCapBranchData ((S1.T k).stage.toThickened.basisB j)
        (S1.T k).stage.toThickened.thickening
  hbodyA : ∀ k j h, (bA' k j h).bodyEnv = Ψ '' (branchA k j h).bodyEnv
  hbodyB : ∀ k j h, (bB' k j h).bodyEnv = Ψ '' (branchB k j h).bodyEnv
  hopenA : ∀ k j h, (bA' k j h).openCapsEnv = Ψ '' (branchA k j h).openCapsEnv
  hopenB : ∀ k j h, (bB' k j h).openCapsEnv = Ψ '' (branchB k j h).openCapsEnv
  hΨ_ZextA : ∀ k j h, Disjoint (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv))
    (SwarmV5Close.v5cStage1ExtObstacle S1 k)
  hΨ_ZextB : ∀ k j h, Disjoint (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv))
    (SwarmV5Close.v5cStage1ExtObstacle S1 k)
  hΨ_openS1A : ∀ k l j h, Disjoint (Ψ '' (branchA k j h).openCapsEnv) (S1.T l).stage.toThickened.thickening
  hΨ_openS1B : ∀ k l j h, Disjoint (Ψ '' (branchB k j h).openCapsEnv) (S1.T l).stage.toThickened.thickening
  hΨ_smA : ∀ k j h, HasControlDiameter r η_branch
    (Ψ '' ((branchA k j h).bodyEnv ∪ (branchA k j h).openCapsEnv))
  hΨ_smB : ∀ k j h, HasControlDiameter r η_branch
    (Ψ '' ((branchB k j h).bodyEnv ∪ (branchB k j h).openCapsEnv))
  hBody_smA : ∀ k j h, HasControlDiameter r
    (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (Ψ '' (branchA k j h).bodyEnv)
  hBody_smB : ∀ k j h, HasControlDiameter r
    (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) (Ψ '' (branchB k j h).bodyEnv)
  hBody_clear_exact : ∀ m k j h,
    Disjoint (Ψ '' (branchA k j h).bodyEnv) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    Disjoint (Ψ '' (branchB k j h).bodyEnv) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hFreePar : ∀ m : Qv.Q.S.κ, ∃ (α_free : ℝ) (_ : 0 < α_free) (hαf : α_free ≤ 1 / 200),
    ∀ (sgn : Bool) (α ρ : ℝ) (hα0 : 0 < α) (hα : α < α_free) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      let T_f := (SwarmV5.swarmLiftParTorus Qv hLift m sgn
        (extra05_abs_le_16 hα0 hα hαf) hρ0 (extra05_rho_le_32 hα hαf hρ)).torusMap ''
        swarmFullThickTorus4D
      (∀ l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) T_f) ∧
      (∀ l j h, Disjoint (Ψ '' (branchA l j h).bodyEnv ∪ Ψ '' (branchB l j h).bodyEnv) T_f) ∧
      (∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
        Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2})) T_f)
  /-- Concrete Stage-2 branch handoff `S2_r1` assembled from `(bA', bB')` (existentially witnessed,
  NOT universally quantified over arbitrary adversarial `S2_r1`, avoiding `#133` catch #2!). -/
  S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch
  hS2_parSub : ∀ k j (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
    (S2_r1.GA k j).bodyCarrier ⊆ Ψ '' (branchA k j h).bodyEnv ∧
    (S2_r1.GB k j).bodyCarrier ⊆ Ψ '' (branchB k j h).bodyEnv ∧
    (S2_r1.GA k j).openCapsCarrier ⊆ Ψ '' (branchA k j h).openCapsEnv ∧
    (S2_r1.GB k j).openCapsCarrier ⊆ Ψ '' (branchB k j h).openCapsEnv
  hS2_locSub : ∀ k j, ¬ S1.isParTorus k (j.cast (sep.hG_eq k)) →
    let LB := (S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C k).u (j.cast (sep.hG_eq k))‖ < (S1.δ k).1 (j.cast (sep.hG_eq k)) ∧
      (p.2 : Euc 2) ∈ OpenD2})
    (S2_r1.GA k j).bodyCarrier ∪ (S2_r1.GA k j).openCapsCarrier ⊆ LB ∧
    (S2_r1.GB k j).bodyCarrier ∪ (S2_r1.GB k j).openCapsCarrier ⊆ LB
  Z_fill_r2 : Set M
  hZr2_closed : IsClosed Z_fill_r2
  hZr2_disj : Disjoint Z_fill_r2 (extra05_bodyAndNeckSlabObs Qv)
  hTop_small : ∀ t : Extra05TopCapIdx S2_r1,
    HasControlDiameter r η_r1 (Set.range (extra05_topCap S2_r1 t).disc.framing)
  hTop_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTop_hit_inner : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hTop_hit_transv : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 k).disc.core v →
      IsManifoldTransverseAt 4
        (discCoreMap4D (extra05_topCap S2_r1 t).disc)
        (discCoreMap4D (sep.M_B1 k).disc) u.1 v.1
  hTop_pair : ∀ k (t : Extra05TopCapIdx S2_r1),
    Extra05CapPairInZ (r := r) P.orient η_r1
      (extra05_bodyAndNeckSlabObs Qv) Z_fill_r2 (extra05_topCap S2_r1 t) (sep.M_B1 k)

/-- Output of **BKKPR Prop. 16.2 Step 3 (`Sub2.5`)**: post-`y_min` pushed-forward branch bundle. -/
abbrev Extra05PushedBranchBundle
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCaps η_fill Qv hLift S1) : Type :=
  Extra05PushedBranchBundleGen (SwarmV5.swarmGuidePieceRadius η_fill) (extra05_r1CapRadius η_fill)
    Qv hLift S1 sep

end Sub2Structures

section NamedSub2Sublemmas

/-- **2nd-Level Sublemma `Sub2.1`**: Clean outward A/B caps avoiding Whitney cores & outer collars. -/
def P1AExtraSub2_1_OutwardCaps (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    Nonempty (Extra05OutwardCaps Qv hLift (extra05_r1CapRadius η_fill))

/-- **2nd-Level Sublemma `Sub2.2`**: Native-scale simultaneous `SwarmFilledPairing` at
`extra05_r1PreSlabRadius η_fill` (bypasses `SwarmV5TorusResidual` 54× bug; `Extra`-independent!). -/
def P1AExtraSub2_2_NativeScaleFill : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P),
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ {hLift : SwarmCliffordModelLiftEq_v5 Qv} (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
          let l := S1.parTorusLabel x.1 x.2.1 x.2.2
          let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
          |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧
          |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩) →
        ∃ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε), F.Idx = SwarmV5.SwarmCombinedCapIdx S1 ∧
          ∃ (pair : ∀ a b : F.Idx,
              SwarmV5.SwarmFilledPairing r (extra05_r1PreSlabRadius η_fill) Qv.Q.bodyObstacle_v4
                (F.cap a).disc.core (F.cap b).disc.core
                {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                (fun p => manifoldTransverseSign4D P.orient
                  (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
            (Z_fill : Set M),
            IsClosed Z_fill ∧ Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
            (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
              ∃ D : C(ClosedD2, M),
                (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                  whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                    p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                    ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                Set.range D ⊆ Z_fill ∧
                HasControlDiameter r (extra05_r1PreSlabRadius η_fill) (Set.range D))

/-- **2nd-Level Sublemma `Sub2.3`**: Simultaneous 5-face cup retraction clearing all continuous
filling discs off `⋃ m, swarmRound2ModelExactNeckAndSlab Qv m` at `extra05_r1SlabClearRadius η_fill`. -/
def P1AExtraSub2_3_SlabCupRetraction (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε)
      (pair : ∀ a b : F.Idx,
        SwarmV5.SwarmFilledPairing r (extra05_r1PreSlabRadius η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1)),
      ∃ Z_fill_slab : Set M,
        IsClosed Z_fill_slab ∧
        Disjoint Z_fill_slab (extra05_bodyAndNeckSlabObs Qv) ∧
        (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
          ∃ D' : C(ClosedD2, M),
            (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
              whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
            Set.range D' ⊆ Z_fill_slab ∧
            HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range D'))

/-- **2nd-Level Sublemma `Sub2.4`** (OPEN — BKKPR Prop. 16.2 Step 2, Figs. 16.9–16.11):
First contraction spheres + simultaneous Whitney separation of `(M_A1, M_B1)` from Stage-1 parallel
subcaps `(C_parA, C_parB)` at `extra05_r1CapRadius η_fill`. -/
def P1AExtraSub2_4_Round1CapSeparation (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Extra05OutwardCaps Qv hLift (extra05_r1CapRadius η_fill))
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      P1AStage4Stage1Clear ε oc.carrierUnion S1 →
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε) (_hIdx : F.Idx = SwarmV5.SwarmCombinedCapIdx S1)
        (pair : ∀ a b : F.Idx,
          SwarmV5.SwarmFilledPairing r (extra05_r1PreSlabRadius η_fill) Qv.Q.bodyObstacle_v4
            (F.cap a).disc.core (F.cap b).disc.core
            {p : ClosedD2 × ClosedD2 | (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
            (fun p => manifoldTransverseSign4D P.orient
              (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
        (Z_fill_slab : Set M),
        IsClosed Z_fill_slab →
        Disjoint Z_fill_slab (extra05_bodyAndNeckSlabObs Qv) →
        (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
          ∃ D' : C(ClosedD2, M),
            (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
              whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
            Set.range D' ⊆ Z_fill_slab ∧
            HasControlDiameter r (extra05_r1SlabClearRadius η_fill) (Set.range D')) →
        Nonempty (Extra05Round1SeparatedCaps η_fill Qv hLift S1)

/-- **2nd-Level Sublemma `Sub2.5`** (OPEN — BKKPR Prop. 16.2 Step 3, Fig. 16.12):
Wide-shell parallel-torus tubing resolving `C_par ∩ C_par` via repaired centerline guide routes
(`v6attack_wideShellRoute_of_guideChart_centerline_4d`, `49,828`) into `Extra05PushedBranchBundle`. -/
def P1AExtraSub2_5_WideShellTubedBranches (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (oc : Extra05OutwardCaps Qv hLift (extra05_r1CapRadius η_fill))
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      P1AStage4Stage1Clear ε oc.carrierUnion S1 →
      ∀ (sep : Extra05Round1SeparatedCaps η_fill Qv hLift S1),
        Nonempty (Extra05PushedBranchBundle η_fill Qv hLift S1 sep)

/-- Complete 5-sublemma bundle for **Stage-4 `Sub2`**, parametric over `Extra : P1AStage3ExtraPred`. -/
structure P1AExtraSub2SublemmasOf (Extra : P1AStage3ExtraPred) : Prop where
  sub2_1_outwardCaps : P1AExtraSub2_1_OutwardCaps Extra
  sub2_2_nativeFill : P1AExtraSub2_2_NativeScaleFill
  sub2_3_slabRetract : P1AExtraSub2_3_SlabCupRetraction Extra
  sub2_4_round1Sep : P1AExtraSub2_4_Round1CapSeparation Extra
  sub2_5_wideShell : P1AExtraSub2_5_WideShellTubedBranches Extra

end NamedSub2Sublemmas

section Sub2TopDownReduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma extra05_localFillBall_small
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
    HasControlDiameter r
      (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2})) := by
  have hsub : (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
      Set.range (Qv.Q.S.whitney l).framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    let s : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
    have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
    have hs0 : 0 ≤ s := le_trans (S1.ρ l).2.1.le (thinNormalScale_bounds hρ1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
    let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
    refine ⟨q, ?_⟩
    have hprep : preparedThinMap (S1.ρ l).1 (S1.B.a l) (handleToEuc4 p) = handleToEuc4 q := by
      simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
        handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ext <;> simp [q, s, smul_smul]
    change (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).extMap _
    rw [hprep, (Qv.Q.S.whitney l).extMap_eq q]
  exact hasControlDiameter_mono_radius
    (fun t => ((stage4PieceRadius_le_fill _ t).trans (extra05_twoRoundEta_le_r1Cap η_fill t)).trans
      (extra05_r1Cap_le_branchSub η_fill t))
    ((Qv.Q.S.whitney_small l).mono hsub)

/-- **Master Parametric 2nd-Level Reduction for `Sub2` (`swarmP1AExtra_sub2_of_sublemmas`)**:
Live-wires `SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches` (`53,527`) and
`SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches` into literal
`P1AStage4Sub2_Round1BranchHandoff Extra SwarmP1AExtraCanonicalInv2`! -/
theorem swarmP1AExtra_sub2_of_sublemmas
    {Extra : P1AStage3ExtraPred}
    (h : P1AExtraSub2SublemmasOf Extra) :
    P1AStage4Sub2_Round1BranchHandoff Extra SwarmP1AExtraCanonicalInv2 := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc⟩ := h.sub2_1_outwardCaps η_fill Qv hLift hEx
  obtain ⟨ε, hε, hFill⟩ := h.sub2_2_nativeFill η_fill Qv
  refine ⟨ε, oc.carrierUnion, fun i => (hε i).1, oc.carrierUnion_closed, ?_, ?_,
    fun S1 hClear => ?_⟩
  · intro l
    exact disjoint_iUnion_right.mpr fun k =>
      Disjoint.union_right (oc.capA_disj_whitney k l).symm (oc.capB_disj_whitney k l).symm
  · intro l
    exact disjoint_iUnion_right.mpr fun k =>
      Disjoint.union_right (oc.capA_disj_collar k l).symm (oc.capB_disj_collar k l).symm
  · obtain ⟨F, hIdx, pair, _, _, _, _⟩ :=
      hFill S1 (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)
    obtain ⟨Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := h.sub2_3_slabRetract η_fill Qv hLift hEx F pair
    obtain ⟨sep⟩ := h.sub2_4_round1Sep η_fill Qv hLift hEx oc hε S1 hClear F hIdx pair
      Z_slab hZsl_cl hZsl_disj hZsl_disc
    obtain ⟨B⟩ := h.sub2_5_wideShell η_fill Qv hLift hEx oc S1 hClear sep
    -- Live-verify `swarmV5Close_branchResolution_of_pushed_branches` (`53,527`) is inhabited on `B`:
    let _hRes := SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches
      sep.hG_eq B.branchA B.branchB
      (fun x y hne => by
        rcases x with ⟨xk, ⟨xj | xj, xh⟩⟩ <;> rcases y with ⟨yk, ⟨yj | yj, yh⟩⟩ <;>
          exact B.hPw hne)
      (fun x y hne => by
        rcases x with ⟨xk, ⟨xj | xj, xh⟩⟩ <;> rcases y with ⟨yk, ⟨yj | yj, yh⟩⟩ <;>
          exact B.hOpen_other _ _ hne)
      B.Ψ B.bA' B.bB'
      B.hbodyA B.hbodyB B.hopenA B.hopenB B.hΨ_ZextA B.hΨ_ZextB
      B.hΨ_openS1A B.hΨ_openS1B B.hΨ_smA B.hΨ_smB
    refine ⟨B.S2_r1, ⟨{
      M_B := sep.M_B1
      validMB := sep.validMB1
      hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
      hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
      hS2Body_clear_exact := fun k l j => by
        by_cases hp : S1.isParTorus l (j.cast (sep.hG_eq l))
        · exact ⟨(B.hBody_clear_exact k l j hp).1.mono_left (B.hS2_parSub l j hp).1,
                 (B.hBody_clear_exact k l j hp).2.mono_left (B.hS2_parSub l j hp).2.1⟩
        · have hloc := (sep.hM1_clear_localFill k l (j.cast (sep.hG_eq l)) hp).mono_right subset_union_right
          exact ⟨hloc.mono_left (subset_union_left.trans (B.hS2_locSub l j hp).1),
                 hloc.mono_left (subset_union_left.trans (B.hS2_locSub l j hp).2)⟩
      hFreePar := fun m => by
        obtain ⟨α_f, hαf0, hαf, hF⟩ := B.hFreePar m
        refine ⟨α_f, hαf0, hαf, fun sgn α ρ hα0 hα hρ0 hρ => ?_⟩
        obtain ⟨hFT, hFB, hFL⟩ := hF sgn α ρ hα0 hα hρ0 hρ
        refine ⟨hFT, fun l j => ?_⟩
        by_cases hp : S1.isParTorus l (j.cast (sep.hG_eq l))
        · exact (hFB l j hp).mono_left
            (union_subset_union (B.hS2_parSub l j hp).1 (B.hS2_parSub l j hp).2.1)
        · exact (hFL l (j.cast (sep.hG_eq l)) hp).mono_left
            (union_subset (subset_union_left.trans (B.hS2_locSub l j hp).1)
              (subset_union_left.trans (B.hS2_locSub l j hp).2))
      hBody_small := fun l j => by
        by_cases hp : S1.isParTorus l (j.cast (sep.hG_eq l))
        · exact ⟨(B.hBody_smA l j hp).mono (B.hS2_parSub l j hp).1,
                 (B.hBody_smB l j hp).mono (B.hS2_parSub l j hp).2.1⟩
        · have hsm := extra05_localFillBall_small S1 l (j.cast (sep.hG_eq l))
          exact ⟨hsm.mono (subset_union_left.trans (B.hS2_locSub l j hp).1),
                 hsm.mono (subset_union_left.trans (B.hS2_locSub l j hp).2)⟩
      hTop_small := B.hTop_small
      hTop_clear_neckSlab := B.hTop_clear_neckSlab
      hTop_hit_inner := B.hTop_hit_inner
      hTop_hit_transv := B.hTop_hit_transv
      Z_fill_r2 := B.Z_fill_r2
      hZfill_closed := B.hZr2_closed
      hZfill_disj := B.hZr2_disj
      hTop_pair := B.hTop_pair
    }⟩⟩

/-- **Claude Msg 11 §3(a) Literal `ExtraCore` 2nd-Level Reduction for `Sub2`**
(matches `poincare_4d_topological_of_five_atomic_open_sublemmas_SwarmV6`, `136,641`). -/
theorem swarmP1AExtra_sub2_extraCore_of_sublemmas
    (h : P1AExtraSub2SublemmasOf SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub2_of_sublemmas h

/-- **`ExtraFull` 2nd-Level Reduction for `Sub2`** (matches L181 `61,804` / L184 `66,897`;
Obstruction 7B & 8 free, with `Sub2.1`/`Sub2.2`/`Sub2.3` unconditionally discharged in `05D`). -/
theorem swarmP1AExtra_sub2_extraFull_of_sublemmas
    (h : P1AExtraSub2SublemmasOf SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub2_of_sublemmas h

end Sub2TopDownReduction

#print axioms Extra05OutwardCaps.stage1_clear_exactDual
#print axioms swarmP1AExtra_sub2_of_sublemmas
#print axioms swarmP1AExtra_sub2_extraCore_of_sublemmas
#print axioms swarmP1AExtra_sub2_extraFull_of_sublemmas

end Poincare4DModern.Core
