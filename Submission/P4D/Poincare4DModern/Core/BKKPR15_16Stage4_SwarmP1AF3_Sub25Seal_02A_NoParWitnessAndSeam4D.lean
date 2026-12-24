import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D3_StepCExactEmptyDriver4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` Direct Seal — Module 02A: `NoPar` Witness, Exact Frozen-Seam Equivalence & Pure `K_par = ∅` `Sub2` Closure
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02A_NoParWitnessAndSeam4D`)

Modular companion to `Sub25Seal_02_HF3Sub2NoParBridge4D` characterizing the exact seam between
the `K_par = ∅` (`NoPar`) `Sub2.4` pipeline and permanently frozen `V0CanonicalInv2V3`:

1. **`V0Round1WitnessV2Gen_NoPar` / `V0Round1WitnessV3Gen_NoPar` / `V0CanonicalInv2V3_NoPar`**:
   exact mirror of frozen `V0CanonicalInv2V3` dropping ONLY the 0-downstream-caller field
   `V0ValidCapBV2.hCoreDisjPar` (never modifying frozen `V0CanonicalInv2V3`!).
2. **`sub25Seal_inv2V3_iff_noPar_and_hCoreDisjPar`**:
   exact logical equivalence proving frozen `V0CanonicalInv2V3` is literally
   `V0Round1WitnessV3_NoPar` plus `hCoreDisjPar`.
3. **Pure `K_par = ∅` (`NoPar`) `Sub2` Closure (Unconditional `Sub2.4 (NoPar)` Plugged In!)**:
   - `Extra05Round1SeparatedCapsV2Gen.toNoPar`, `V0Sub2_5_Stage2GropeResolution_V3_NoPar_SameMB`,
     `sub25Seal_sub25NoPar_of_sameMB`, `sub25Seal_sub25V3_of_noPar_sameMB` (single `NoPar` `Sub2.5`
     preserving `W.toV2.M_B = sep.M_B1` closes BOTH `NoPar` and literal untouched `V3`!),
   - `Sub25SealParTorStepExactHyp`, `V0Sub2_Round1BranchHandoffV3_ClosedLoc`,
     `V0Sub2_5_Stage2GropeResolution_V3_NoPar`,
   - `sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar` & `sub25Seal_sub2ClosedLoc_noPar_of_sameMB`
     (plugging unconditionally closed `Cdx24_21.cdx24_sub24_v3_closedLoc_noPar_uncond` — ZERO `Sub2.4` hypothesis!),
   - `sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar` &
     `sub25Seal_sub2ClosedLoc_noPar_of_parTorStepExact_sub25NoPar`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: `NoPar` Round-1 Witness & Exact Frozen-Seam Equivalence -/

section NoParWitnessAndSeam

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact mirror of `V0Round1WitnessV2Gen` replacing ONLY `validMB : V0ValidCapBV2` with
`validMB : V0ValidCapBV2_NoPar` (dropping the 0-downstream-caller field `hCoreDisjPar`). -/
structure V0Round1WitnessV2Gen_NoPar
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  M_B : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validMB : V0ValidCapBV2_NoPar Qv hLift η_r1 M_B
  hTor_clear_exact : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
  hRetBase_clear_MB : ∀ k l : Qv.Q.S.κ,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (Set.range (M_B k).disc.core)
  hRetBase_clear_foreignNeckSlab : ∀ m l : Qv.Q.S.κ, m ≠ l →
    Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hRetBase_clear_capBdy : ∀ m l : Qv.Q.S.κ,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hS2Body_clear_exact : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
  hS2Body_clear_crescent : ∀ m l j,
    Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB_inner_clear_crescent : ∀ k m : Qv.Q.S.κ,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB_inner_clear_capBdy : ∀ k m : Qv.Q.S.κ,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hTop_inner_clear_capBdy : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ),
    Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hMB_finDP : ∀ k, (M_B k).disc.doublePoints.Finite
  hMB_dp_inner : ∀ k (u v : ClosedD2), u ≠ v →
    (M_B k).disc.core u = (M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hMB_finCross : ∀ k l, k ≠ l →
    {uv : ClosedD2 × ClosedD2 | (M_B k).disc.core uv.1 = (M_B l).disc.core uv.2}.Finite
  hMB_cross_inner : ∀ k l, k ≠ l → ∀ u v : ClosedD2,
    (M_B k).disc.core u = (M_B l).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hBody_small : ∀ l j,
    HasControlDiameter r η_body (S2_r1.GA l j).bodyCarrier ∧
    HasControlDiameter r η_body (S2_r1.GB l j).bodyCarrier
  hTop_small : ∀ t : Extra05TopCapIdx S2_r1,
    HasControlDiameter r η_r1 (Set.range (extra05_topCap S2_r1 t).disc.framing)
  hTop_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTop_hit_inner : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (M_B k).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hTop_hit_transv : ∀ k (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (M_B k).disc.core v →
      IsManifoldTransverseAt 4
        (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (M_B k).disc) u.1 v.1
  Z_fill_r2 : Set M
  hZfill_closed : IsClosed Z_fill_r2
  hZfill_disj : Disjoint Z_fill_r2 (v0Stage4Obs Qv)
  hTop_pair : ∀ k (t : Extra05TopCapIdx S2_r1),
    Extra05CapPairInZ (r := r) P.orient η_r1
      (v0Stage4Obs Qv) Z_fill_r2 (extra05_topCap S2_r1 t) (M_B k)

/-- Exact mirror of `V0Round1WitnessV3Gen` over `V0Round1WitnessV2Gen_NoPar`. -/
structure V0Round1WitnessV3Gen_NoPar
    {η η_branch : ControlRadius} (η_r1 η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  toV2 : V0Round1WitnessV2Gen_NoPar η_r1 η_body Qv hLift S1 S2_r1
  hGA_openBody_clear_bB : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
    Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hGB_openBody_clear_bB : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
    Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)

/-- Canonical-radius `NoPar` V3 Round-1→Round-2 witness. -/
abbrev V0Round1WitnessV3_NoPar
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  V0Round1WitnessV3Gen_NoPar (extra05_r1CapRadius η_fill)
    (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)) Qv hLift S1 S2_r1

/-- `NoPar` mirror of frozen `V0CanonicalInv2V3` (for tracking pure `K_par = ∅` progress without
ever modifying permanently frozen `V0CanonicalInv2V3`). -/
def V0CanonicalInv2V3_NoPar : P1AStage4Round1InvPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2_r1 =>
    Nonempty (V0Round1WitnessV3_NoPar η_fill Qv hLift S1 S2_r1)

/-- Forget `hCoreDisjPar` from any `V0Round1WitnessV3Gen`. -/
def V0Round1WitnessV3Gen.toNoPar
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1) :
    V0Round1WitnessV3Gen_NoPar η_r1 η_body Qv hLift S1 S2_r1 where
  toV2 := {
    M_B := W.toV2.M_B
    validMB := W.toV2.validMB.toNoPar
    hTor_clear_exact := W.toV2.hTor_clear_exact
    hRetBase_clear_MB := W.toV2.hRetBase_clear_MB
    hRetBase_clear_foreignNeckSlab := W.toV2.hRetBase_clear_foreignNeckSlab
    hRetBase_clear_capBdy := W.toV2.hRetBase_clear_capBdy
    hS2Body_clear_exact := W.toV2.hS2Body_clear_exact
    hS2Body_clear_crescent := W.toV2.hS2Body_clear_crescent
    hMB_inner_clear_crescent := W.toV2.hMB_inner_clear_crescent
    hMB_inner_clear_capBdy := W.toV2.hMB_inner_clear_capBdy
    hTop_inner_clear_capBdy := W.toV2.hTop_inner_clear_capBdy
    hMB_finDP := W.toV2.hMB_finDP
    hMB_dp_inner := W.toV2.hMB_dp_inner
    hMB_finCross := W.toV2.hMB_finCross
    hMB_cross_inner := W.toV2.hMB_cross_inner
    hBody_small := W.toV2.hBody_small
    hTop_small := W.toV2.hTop_small
    hTop_clear_neckSlab := W.toV2.hTop_clear_neckSlab
    hTop_hit_inner := W.toV2.hTop_hit_inner
    hTop_hit_transv := W.toV2.hTop_hit_transv
    Z_fill_r2 := W.toV2.Z_fill_r2
    hZfill_closed := W.toV2.hZfill_closed
    hZfill_disj := W.toV2.hZfill_disj
    hTop_pair := W.toV2.hTop_pair
  }
  hGA_openBody_clear_bB := W.hGA_openBody_clear_bB
  hGB_openBody_clear_bB := W.hGB_openBody_clear_bB

/-- Upgrade any `V0Round1WitnessV3Gen_NoPar` back to literal frozen `V0Round1WitnessV3Gen` given
`hCoreDisjPar` on its `M_B` caps. -/
def V0Round1WitnessV3Gen_NoPar.toV3
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV3Gen_NoPar η_r1 η_body Qv hLift S1 S2_r1)
    (hCoreDisjPar : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (W.toV2.M_B k).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D)) :
    V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1 where
  toV2 := {
    M_B := W.toV2.M_B
    validMB := W.toV2.validMB.toValidCapBV2 hCoreDisjPar
    hTor_clear_exact := W.toV2.hTor_clear_exact
    hRetBase_clear_MB := W.toV2.hRetBase_clear_MB
    hRetBase_clear_foreignNeckSlab := W.toV2.hRetBase_clear_foreignNeckSlab
    hRetBase_clear_capBdy := W.toV2.hRetBase_clear_capBdy
    hS2Body_clear_exact := W.toV2.hS2Body_clear_exact
    hS2Body_clear_crescent := W.toV2.hS2Body_clear_crescent
    hMB_inner_clear_crescent := W.toV2.hMB_inner_clear_crescent
    hMB_inner_clear_capBdy := W.toV2.hMB_inner_clear_capBdy
    hTop_inner_clear_capBdy := W.toV2.hTop_inner_clear_capBdy
    hMB_finDP := W.toV2.hMB_finDP
    hMB_dp_inner := W.toV2.hMB_dp_inner
    hMB_finCross := W.toV2.hMB_finCross
    hMB_cross_inner := W.toV2.hMB_cross_inner
    hBody_small := W.toV2.hBody_small
    hTop_small := W.toV2.hTop_small
    hTop_clear_neckSlab := W.toV2.hTop_clear_neckSlab
    hTop_hit_inner := W.toV2.hTop_hit_inner
    hTop_hit_transv := W.toV2.hTop_hit_transv
    Z_fill_r2 := W.toV2.Z_fill_r2
    hZfill_closed := W.toV2.hZfill_closed
    hZfill_disj := W.toV2.hZfill_disj
    hTop_pair := W.toV2.hTop_pair
  }
  hGA_openBody_clear_bB := W.hGA_openBody_clear_bB
  hGB_openBody_clear_bB := W.hGB_openBody_clear_bB

/-- **Exact Frozen-Seam Equivalence**: literal permanently-frozen `V0CanonicalInv2V3` is logically
equivalent to a `V0Round1WitnessV3_NoPar` witness plus the single field `hCoreDisjPar`. -/
theorem sub25Seal_inv2V3_iff_noPar_and_hCoreDisjPar
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)} :
    V0CanonicalInv2V3 η_fill Qv hLift S1 S2_r1 ↔
      ∃ W : V0Round1WitnessV3_NoPar η_fill Qv hLift S1 S2_r1,
        ∀ k l (sgn : Bool) {α ρ : ℝ}
          (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
          Disjoint (Set.range (W.toV2.M_B k).disc.core)
            ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
              (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
              swarmFullThickTorus4D) := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.toNoPar, W.toV2.validMB.hCoreDisjPar⟩
  · rintro ⟨W, hPar⟩
    exact ⟨W.toV3 hPar⟩

/-- Forget `hCoreDisjPar` from any `Extra05Round1SeparatedCapsV2Gen`. -/
def Extra05Round1SeparatedCapsV2Gen.toNoPar
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1) :
    Extra05Round1SeparatedCapsV2Gen_NoPar η_cap η_pre2 η_sep Qv hLift outCaps S1 where
  hG_eq := sep.hG_eq
  M_A1 := sep.M_A1
  M_B1 := sep.M_B1
  validMB1 := sep.validMB1.toNoPar
  hMA1_collar := sep.hMA1_collar
  hMA1_small := sep.hMA1_small
  hMA1_outerCollar := sep.hMA1_outerCollar
  hMA1_whitney := sep.hMA1_whitney
  hMA1_inner_clear_neckSlab := sep.hMA1_inner_clear_neckSlab
  hMA1_inner_clear_capBdy := sep.hMA1_inner_clear_capBdy
  hMA1_finDP := sep.hMA1_finDP
  hMB1_inner_clear_crescent := sep.hMB1_inner_clear_crescent
  hMB1_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
  hM1_clear_stage1Tor := sep.hM1_clear_stage1Tor
  hM1_clear_retBase := sep.hM1_clear_retBase
  hM1_clear_localFill_closed := sep.hM1_clear_localFill_closed
  hM1_hit_inner := sep.hM1_hit_inner
  hM1_hit_transv := sep.hM1_hit_transv
  C_parA := sep.C_parA
  C_parB := sep.C_parB
  hCpar_collar := sep.hCpar_collar
  hCpar_small := sep.hCpar_small
  hCpar_disj_M1 := sep.hCpar_disj_M1
  hCpar_open_disj_ownStage1 := sep.hCpar_open_disj_ownStage1
  hCpar_clear_ext := sep.hCpar_clear_ext
  hCpar_open_clear_v0Stage4Obs := sep.hCpar_open_clear_v0Stage4Obs
  hCpar_open_clear_crescent := sep.hCpar_open_clear_crescent
  Z_fill_sep := sep.Z_fill_sep
  hZfill_closed := sep.hZfill_closed
  hZfill_disj := sep.hZfill_disj
  hM1_pair := sep.hM1_pair

end NoParWitnessAndSeam

/-! ## Section 2: Pure `K_par = ∅` (`NoPar`) Closed-`.localFill` `Sub2` Closure -/

section PureNoParSub2

/-- Reusable `Sub24_05D3` single-step `.parallelTorus` push-down hypothesis (`K_par = ∅`). -/
def Sub25SealParTorStepExactHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (_hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (_hClearV3 : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv) S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅),
    Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph

/-- Closed-`.localFill` variant of `V0Sub2_Round1BranchHandoffV3` matching unconditional
`V0_03D_02B.v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond`. -/
def V0Sub2_Round1BranchHandoffV3_ClosedLoc
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∃ (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (Z_extra : Set M),
      (∀ i, 0 < ε i) ∧
      IsClosed Z_extra ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) ∧
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3_ClosedLoc ε Z_extra S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Inv2 η_fill Qv hLift S1 S2_r1

/-- Pure `K_par = ∅` (`NoPar`) mirror of `V0Sub2_5_Stage2GropeResolution_V3`. -/
def V0Sub2_5_Stage2GropeResolution_V3_NoPar : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1 →
        ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
          Nonempty (V0Round1WitnessV3_NoPar η_fill Qv hLift S1 S2_r1)

/-- **Pure `K_par = ∅` (`NoPar`) `Sub2` Closure (Zero Extra Repairs)**:
Closes `V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar`
directly from `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` + `V0Sub2_5_Stage2GropeResolution_V3_NoPar`. -/
theorem sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar
    (h24 : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_NoPar) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  obtain ⟨Z_sub24, hZ24_cl, hZ24_whit, hZ24_col, h24_build⟩ :=
    h24 η_fill Qv hLift hFull oc probe
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (ε₀ i) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => ε₀ i
  have hε_bounds : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j =>
      exact ⟨lt_min (hε₀ ⟨k, Sum.inl j⟩).1 (half_pos (oc.toF3S2.deltaInjA_pos k)),
        (min_le_left _ _).trans (hε₀ ⟨k, Sum.inl j⟩).2⟩
    | inr j => exact hε₀ ⟨k, Sum.inr j⟩
  have hε_le_ε₀ : ∀ i, ε i ≤ ε₀ i := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact min_le_left _ _
    | inr j => exact le_rfl
  have hε_capA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    min_le_right _ _
  let Z_core : Set M :=
    oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv
  let Z_extra : Set M := Z_core ∪ Z_sub24
  have hZcore_cl : IsClosed Z_core :=
    (oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hZextra_cl : IsClosed Z_extra := hZcore_cl.union hZ24_cl
  have hZextra_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right
      (hZ24_whit k)
  have hZextra_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right
      (hZ24_col k)
  refine ⟨ε, Z_extra, fun i => (hε_bounds i).1, hZextra_cl, hZextra_whit, hZextra_col,
    fun S1 hClearCL => ?_⟩
  let F := extra05E_combinedCapFamily hε_bounds S1
    (fun x => ⟨(hClearCL.1.1.1 x).2.2.2.1, (hClearCL.1.1.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx
    label := F.label
    sgn := F.sgn
    offset := F.offset
    width := F.width
    offset_le := F.offset_le
    width_pos := F.width_pos
    width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε_le_ε₀ (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨sep⟩ := h24_build hε_bounds hε_capA S1 hClearCL pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  exact h25 η_fill Qv hLift hFull oc probe hε_bounds hε_capA S1
    (v0Stage1ClearV3_mono_Z subset_union_left hClearCL.1) sep

/-- Pure `K_par = ∅` (`NoPar`) `Sub2` closure directly from `Sub25SealParTorStepExactHyp` + `Sub2.5_NoPar`. -/
theorem sub25Seal_sub2ClosedLoc_noPar_of_parTorStepExact_sub25NoPar
    (hParTor : Sub25SealParTorStepExactHyp)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_NoPar) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar :=
  sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar
    (sub24_v3_closedLoc_noPar_of_parTorStepEmptyExact hParTor) h25

/-- **Unconditional-`Sub2.4 (NoPar)` Pure `K_par = ∅` `Sub2` Closure (ZERO `Sub2.4` Hypothesis!)**:
Plugs unconditionally closed `Cdx24_21.cdx24_sub24_v3_closedLoc_noPar_uncond` directly into
`V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar`. -/
theorem sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_NoPar) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar :=
  sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar
    cdx24_sub24_v3_closedLoc_noPar_uncond h25

/-- `M_B`-preserving `NoPar` `Sub2.5` leaf (recording `W.toV2.M_B = sep.M_B1`, which holds by `rfl`
in every `Sub2.5` assembly): simultaneously yields BOTH `V0Sub2_5_Stage2GropeResolution_V3_NoPar`
AND literal untouched `V0Sub2_5_Stage2GropeResolution_V3`! -/
def V0Sub2_5_Stage2GropeResolution_V3_NoPar_SameMB : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ},
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) →
      (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        V0Stage1ClearV3 ε
          (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 →
        ∀ sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1,
          ∃ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
            (W : V0Round1WitnessV3_NoPar η_fill Qv hLift S1 S2_r1),
            W.toV2.M_B = sep.M_B1

theorem sub25Seal_sub25NoPar_of_sameMB
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_NoPar_SameMB) :
    V0Sub2_5_Stage2GropeResolution_V3_NoPar := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep
  obtain ⟨S2_r1, W, _⟩ := h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep
  exact ⟨S2_r1, ⟨W⟩⟩

/-- **Single-Construction Dual-Target Bridge**: any `M_B`-preserving `NoPar` `Sub2.5` construction
automatically closes literal untouched `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem sub25Seal_sub25V3_of_noPar_sameMB
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_NoPar_SameMB) :
    V0Sub2_5_Stage2GropeResolution_V3 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear sep
  obtain ⟨S2_r1, W, hMB⟩ := h25 η_fill Qv hLift hFull oc probe hε hεA S1 hClear sep.toNoPar
  refine ⟨S2_r1, ⟨W.toV3 fun k l sgn α ρ hα0 hα hρ0 hρ => ?_⟩⟩
  rw [hMB]
  exact sep.validMB1.hCoreDisjPar k l sgn hα0 hα hρ0 hρ

theorem sub25Seal_sub2ClosedLoc_noPar_of_sameMB
    (h25 : V0Sub2_5_Stage2GropeResolution_V3_NoPar_SameMB) :
    V0Sub2_Round1BranchHandoffV3_ClosedLoc SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3_NoPar :=
  sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar (sub25Seal_sub25NoPar_of_sameMB h25)

end PureNoParSub2

#print axioms V0Round1WitnessV3Gen.toNoPar
#print axioms V0Round1WitnessV3Gen_NoPar.toV3
#print axioms sub25Seal_inv2V3_iff_noPar_and_hCoreDisjPar
#print axioms Extra05Round1SeparatedCapsV2Gen.toNoPar
#print axioms sub25Seal_sub2ClosedLoc_noPar_of_sub24NoPar_sub25NoPar
#print axioms sub25Seal_sub2ClosedLoc_noPar_of_parTorStepExact_sub25NoPar
#print axioms sub25Seal_sub2ClosedLoc_noPar_of_sub25NoPar
#print axioms sub25Seal_sub25NoPar_of_sameMB
#print axioms sub25Seal_sub25V3_of_noPar_sameMB
#print axioms sub25Seal_sub2ClosedLoc_noPar_of_sameMB

end Poincare4DModern.Core
