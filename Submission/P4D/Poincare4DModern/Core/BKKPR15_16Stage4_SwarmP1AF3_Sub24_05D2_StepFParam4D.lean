import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D1B_StepE2ParamStab4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05B2_StepFAndMove4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step F (Parametric `K_par`) — Module 05D2: `Extra05Round1SeparatedCapsV2_NoPar` & End-to-End Reduction to `V0Sub24ParTorStepEmpty`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D`)

Executes Steps E.2 + F parametrically for ANY closed `K_par ⊆ s24cParTorusShellUnion Qv`
(including **`K_par = ∅`** directly consuming `V0_03D_02B.v0d_stepE1_innerHits_empty_of_parTorStep`!),
exporting:

1. **`V0ValidCapBV2_NoPar`**: exact mirror of `V0ValidCapBV2` dropping ONLY the 0-caller field
   `hCoreDisjPar` (with bidirectional coercions `toNoPar` / `toValidCapBV2`).
2. **`Extra05Round1SeparatedCapsV2Gen_NoPar` / `Extra05Round1SeparatedCapsV2_NoPar`**: exact mirror
   of `Extra05Round1SeparatedCapsV2` using `V0ValidCapBV2_NoPar` (every other field — including
   `b_A ∪ b_B` open-core clearance, `v0Stage4Obs`, `crescent`, Stage-1, `Z_fill_sep`, and signed
   pairings — bit-for-bit identical!).
3. **`sub24_stepF_move_and_package_param`**: parametric Step-F mover (`K_par` arbitrary closed set).
4. **`sub24_innerHitsEmpty_to_separatedCapsNoPar`**: direct `K_par = ∅` Steps E.2 + F engine
   consuming `Sub24InnerHitsFinWhitneyFamily ... ∅` → `Extra05Round1SeparatedCapsV2_NoPar`.
5. **`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` &
   `sub24_v3_closedLoc_noPar_of_parTorStepEmpty`**: reduces the ENTIRE Frontier #3 `Sub2.4`
   (`NoPar`, closed-`.localFill`, `K_par = ∅`) unconditionally to the SINGLE remaining step
   `V0Sub24ParTorStepEmpty`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

/-! ## Section 1: `V0ValidCapBV2_NoPar` & `Extra05Round1SeparatedCapsV2_NoPar` -/

section SeparatedCapsNoPar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exact mirror of `V0ValidCapBV2` dropping ONLY the unused 0-caller field `hCoreDisjPar`. -/
structure V0ValidCapBV2_NoPar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (η_cap : ControlRadius)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))) : Prop where
  hCollar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hSmall : ∀ k, HasControlDiameter r η_cap (Set.range (M_B k).disc.framing)
  hOuterCollarCore : ∀ k l,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hWhitneyCore : ∀ k l,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hInner_clear_neckSlab : ∀ k m,
    Disjoint ((M_B k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

lemma V0ValidCapBV2.toNoPar
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_cap : ControlRadius}
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (h : V0ValidCapBV2 Qv hLift η_cap M_B) :
    V0ValidCapBV2_NoPar Qv hLift η_cap M_B where
  hCollar := h.hCollar
  hSmall := h.hSmall
  hOuterCollarCore := h.hOuterCollarCore
  hWhitneyCore := h.hWhitneyCore
  hInner_clear_neckSlab := h.hInner_clear_neckSlab

lemma V0ValidCapBV2_NoPar.toValidCapBV2
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {η_cap : ControlRadius}
    {M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))}
    (h : V0ValidCapBV2_NoPar Qv hLift η_cap M_B)
    (hCoreDisjPar : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (M_B k).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D)) :
    V0ValidCapBV2 Qv hLift η_cap M_B where
  hCollar := h.hCollar
  hSmall := h.hSmall
  hOuterCollarCore := h.hOuterCollarCore
  hWhitneyCore := h.hWhitneyCore
  hInner_clear_neckSlab := h.hInner_clear_neckSlab
  hCoreDisjPar := hCoreDisjPar

/-- Exact mirror of `Extra05Round1SeparatedCapsV2Gen` replacing only `validMB1 : V0ValidCapBV2`
with `validMB1 : V0ValidCapBV2_NoPar` (every other field bit-for-bit identical). -/
structure Extra05Round1SeparatedCapsV2Gen_NoPar
    {η : ControlRadius} (η_cap η_pre2 η_sep : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  M_A1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k))
  M_B1 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  validMB1 : V0ValidCapBV2_NoPar Qv hLift η_sep M_B1
  hMA1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_A1 k).disc.framing p = (outCaps.toF3S2.clean.capA k).disc.framing p
  hMA1_small : ∀ k, HasControlDiameter r η_sep (Set.range (M_A1 k).disc.framing)
  hMA1_outerCollar : ∀ k l,
    Disjoint (Set.range (M_A1 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMA1_whitney : ∀ k l,
    Disjoint (Set.range (M_A1 k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hMA1_inner_clear_neckSlab : ∀ k m,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hMA1_inner_clear_capBdy : ∀ k m,
    Disjoint ((M_A1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hMA1_finDP : ∀ k, (M_A1 k).disc.doublePoints.Finite
  hMB1_inner_clear_crescent : ∀ k m,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hMB1_inner_clear_capBdy : ∀ k m,
    Disjoint ((M_B1 k).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hM1_clear_stage1Tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  hM1_clear_retBase : ∀ k l,
    Disjoint (S1.B.swarmRetainedBase S1.ρ l)
      (Set.range (M_A1 k).disc.core ∪ Set.range (M_B1 k).disc.core)
  hM1_clear_localFill_closed : ∀ k l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
      (Set.range (M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (M_B1 k))
  hM1_hit_inner : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    ((k, isB), u) ≠ ((m, true), v) →
    (if isB then (M_B1 k).disc.core else (M_A1 k).disc.core) u = (M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hM1_hit_transv : ∀ (k m : Qv.Q.S.κ) (isB : Bool) (u v : ClosedD2),
    ((k, isB), u) ≠ ((m, true), v) →
    (if isB then (M_B1 k).disc.core else (M_A1 k).disc.core) u = (M_B1 m).disc.core v →
      IsManifoldTransverseAt 4
        (if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc)
        (discCoreMap4D (M_B1 m).disc) u.1 v.1
  C_parA : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j)
  C_parB : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus),
    S1.isParTorus k (j.cast (hG_eq k)) →
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j)
  hCpar_collar : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))) (p : StandardHandle),
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    let j' := j.cast (hG_eq k)
    let l := S1.parTorusLabel k j' h
    let sgn := S1.parTorusSgn k j' h
    let hb := S1.parTorus_bounds k j' h
    (C_parA k j h).disc.framing p =
      ((outCaps.toF3S2.clean.capA l).swarmParSubCap sgn (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p ∧
    (C_parB k j h).disc.framing p =
      ((outCaps.toF3S2.clean.capB l).swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.framing p
  hCpar_small : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    HasControlDiameter r η_sep (Set.range (C_parA k j h).disc.framing) ∧
    HasControlDiameter r η_sep (Set.range (C_parB k j h).disc.framing)
  hCpar_disj_M1 : ∀ m k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    let Z_M := Set.range (M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (M_B1 m)
    Disjoint (Set.range (C_parA k j h).disc.core) Z_M ∧
    Disjoint (Set.range (C_parB k j h).disc.core) Z_M
  hCpar_open_disj_ownStage1 : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (S1.T k).stage.toThickened.thickening
  hCpar_clear_ext : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint (Set.range (C_parA k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k) ∧
    Disjoint (Set.range (C_parB k j h).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 k)
  hCpar_open_clear_v0Stage4Obs : ∀ k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv)
  hCpar_open_clear_crescent : ∀ m k j (h : S1.isParTorus k (j.cast (hG_eq k))),
    Disjoint ((C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) ∧
    Disjoint ((C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  Z_fill_sep : Set M
  hZfill_closed : IsClosed Z_fill_sep
  hZfill_disj : Disjoint Z_fill_sep (v0Stage4Obs Qv)
  hM1_pair : ∀ (k m : Qv.Q.S.κ) (isB : Bool),
    let f := if isB then (M_B1 k).disc.core else (M_A1 k).disc.core
    let g := (M_B1 m).disc.core
    let S := {p : ClosedD2 × ClosedD2 | ((k, isB), p.1) ≠ ((m, true), p.2) ∧ f p.1 = g p.2}
    ∃ pair : SwarmV5.SwarmFilledPairing r η_sep
        (v0Stage4Obs Qv) f g S
        (fun p => manifoldTransverseSign4D P.orient
          (if isB then discCoreMap4D (M_B1 k).disc else discCoreMap4D (M_A1 k).disc)
          (discCoreMap4D (M_B1 m).disc) p.1.1 p.2.1),
      ∀ p : S, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
            (pair.hit p) (pair.hit (pair.inv p)) z) ∧
        Set.range D ⊆ Z_fill_sep ∧
        HasControlDiameter r η_sep (Set.range D)

/-- Canonical-radius specialization of `Extra05Round1SeparatedCapsV2Gen_NoPar`. -/
abbrev Extra05Round1SeparatedCapsV2_NoPar
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  Extra05Round1SeparatedCapsV2Gen_NoPar (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (extra05_r1WhitRadius η_fill) Qv hLift outCaps S1

lemma Extra05Round1SeparatedCapsV2Gen_NoPar.hMB1_finDP
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen_NoPar η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    (sep.M_B1 k).disc.doublePoints.Finite := by
  obtain ⟨pair, _⟩ := sep.hM1_pair k k true
  exact pair.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ =>
    ⟨fun h => hne (congrArg Prod.snd h), hEq⟩

lemma Extra05Round1SeparatedCapsV2Gen_NoPar.hMB1_dp_inner
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen_NoPar η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (u v : ClosedD2) (hne : u ≠ v)
    (hEq : (sep.M_B1 k).disc.core u = (sep.M_B1 k).disc.core v) :
    ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 :=
  sep.hM1_hit_inner k k true u v (fun h => hne (congrArg Prod.snd h)) hEq

lemma Extra05Round1SeparatedCapsV2Gen_NoPar.hMB1_finCross
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen_NoPar η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k m : Qv.Q.S.κ) (isB : Bool) (hne : (k, isB) ≠ (m, true)) :
    {p : ClosedD2 × ClosedD2 |
      (if isB then (sep.M_B1 k).disc.core else (sep.M_A1 k).disc.core) p.1 =
        (sep.M_B1 m).disc.core p.2}.Finite := by
  obtain ⟨pair, _⟩ := sep.hM1_pair k m isB
  exact pair.finite.subset fun ⟨u, v⟩ hEq => ⟨fun h => hne (congrArg Prod.fst h), hEq⟩

/-- Upgrade `Extra05Round1SeparatedCapsV2Gen_NoPar` back to literal `Extra05Round1SeparatedCapsV2Gen`
given `hCoreDisjPar`. -/
def Extra05Round1SeparatedCapsV2Gen_NoPar.toSeparatedCapsV2
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2Gen_NoPar η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hCoreDisjPar : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (sep.M_B1 k).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D)) :
    Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1 where
  hG_eq := sep.hG_eq
  M_A1 := sep.M_A1
  M_B1 := sep.M_B1
  validMB1 := sep.validMB1.toValidCapBV2 hCoreDisjPar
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

/-- Every `sep : Extra05Round1SeparatedCapsV2_NoPar` guarantees all open cores of `C_parA / C_parB`
avoid every 3D cap boundary `b_A m ∪ b_B m` (matching `V0CanonicalInv2V3` clause (b)). -/
lemma sub24_sepNoPar_openCpar_clear_capBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) (m : Qv.Q.S.κ) :
    Disjoint ((sep.C_parA k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
    Disjoint ((sep.C_parB k j h).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
  have hSub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      v0Stage4Obs Qv := fun _ hx =>
    Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))
  exact ⟨(sep.hCpar_open_clear_v0Stage4Obs k j h).1.mono_right hSub,
         (sep.hCpar_open_clear_v0Stage4Obs k j h).2.mono_right hSub⟩

end SeparatedCapsNoPar

/-! ## Section 2: Geometric Clearance Helpers for Step F -/

section StepFHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24_p_parTorus_subset_parTorusShellUnion
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    (SwarmV5.swarmLiftParTorus Qv hLift l sgn
      (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
      swarmFullThickTorus4D ⊆ s24cParTorusShellUnion Qv := by
  rintro _ ⟨w, hw, rfl⟩
  exact Set.mem_iUnion.mpr ⟨l, swarmParTorusMap sgn α ρ w,
    s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨w, hw, rfl⟩, rfl⟩

private lemma sub24_p_capBdy_subset_v0Stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      v0Stage4Obs Qv := fun _ hx =>
  Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))

private lemma sub24_p_capBdy_subset_bodyPunc
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
      (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing := by
  rintro x (hx | hx)
  · exact Or.inl ((Qv.Q.transverseSurface m).body.basisA_subset _ hx)
  · exact Or.inl ((Qv.Q.transverseSurface m).body.basisB_subset _ hx)

private lemma sub24_p_exactNeckAndSlab_subset_v0Stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ v0Stage4Obs Qv := fun _ hx =>
  Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩)

private lemma sub24_p_stage3Obs_subset_v0Stage4Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    stage3WhitneyObstacle P Qv.Q.S.F' ⊆ v0Stage4Obs Qv := fun _ hx =>
  Or.inl (Or.inl (Or.inl hx))

private lemma sub24_p_v0Stage4Obs_subset_stage1Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) :
    v0Stage4Obs Qv ⊆ s24cStage1Obs Qv hLift S1 K_par := fun _ hx =>
  Or.inl (Or.inl (Or.inl (Or.inl hx)))

private lemma sub24_p_crescent_subset_stage1Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (K_par : Set M) (m : Qv.Q.S.κ) :
    (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent ⊆
      s24cStage1Obs Qv hLift S1 K_par := fun _ hx =>
  Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hx⟩))))

private lemma sub24_p_parTorusShell_subset_stage1Obs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    s24cParTorusShellUnion Qv ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) := fun _ hx =>
  Or.inl (Or.inl (Or.inr hx))

/-- Boundary core points of `swarmModelMeridianA` have equal `fst` and `snd` norms (`1 + 1/64`),
hence never meet any `swarmParTorusMap` (which satisfies `‖snd‖ < ‖fst‖`). -/
private lemma sub24_p_meridianA_bdyCore_disj_parTorus
    (sgn : Bool) {α ρ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (u : ClosedD2) (hu1 : ‖(u : Euc 2)‖ = 1) :
    swarmModelMeridianA.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉
      swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D := by
  rintro ⟨w, hw, hEq⟩
  have hpar := (swarmParTorusMap_norm_bounds sgn hα0 hα hρ0 hρ hw).2.2.2.1
  rw [hEq] at hpar
  let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  have h1 : ‖euc4FstCLM (swarmModelMeridianA.framing p)‖ = 1 + 1 / 64 := by
    change ‖euc4FstCLM (swarmMeridianAExt (handleToEuc4 p))‖ = 1 + 1 / 64
    unfold swarmMeridianAExt handleToEuc4
    have hw1 : (p.2 : Euc 2) 1 = 0 := rfl
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hw1, zero_div, Real.cos_zero, Real.sin_zero, add_zero]
    change ‖(1 + 1 / 64 : ℝ) • swarmDiskShift2D (-(u : Euc 2))‖ = 1 + 1 / 64
    rw [norm_smul, norm_swarmDiskShift2D, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 64),
      norm_neg, hu1, mul_one]
  have h2 : ‖euc4SndCLM (swarmModelMeridianA.framing p)‖ = 1 + 1 / 64 := by
    change ‖euc4SndCLM (swarmMeridianAExt (handleToEuc4 p))‖ = 1 + 1 / 64
    unfold swarmMeridianAExt handleToEuc4
    have hw1 : (p.2 : Euc 2) 1 = 0 := rfl
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hw1, zero_div, Real.cos_zero, Real.sin_zero, sub_zero]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1 / 64), norm_rotAngle2D,
      norm_torusBaseE0, mul_one]
  linarith

/-- Full 2D core of `outCaps.toF3S2.clean.capA k` is disjoint from every `swarmLiftParTorus`. -/
private lemma sub24_p_capA0_core_disj_parTorus
    {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (k m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8) :
    Disjoint (Set.range (outCaps.toF3S2.clean.capA k).disc.core)
      ((SwarmV5.swarmLiftParTorus Qv hLift m sgn
        (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
        swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro x ⟨u, rfl⟩ hxPar
  by_cases hu : (u : Euc 2) ∈ OpenD2
  · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
      ((SwarmV5.swarmLiftParTorus Qv hLift m sgn _ hρ0 _).subset_body_union_puncture hxPar)
  · have hu1 : ‖(u : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp u.2)
        (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
    by_cases hkm : k = m
    · subst hkm
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hu1⟩
      have hcore_eq : (outCaps.toF3S2.clean.capA k).disc.core u =
          (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing pa.1) := by
        change (outCaps.toF3S2.clean.capA k).disc.framing pa.1 = _
        rw [(outCaps.toF3S2.clean.capA k).disc.agrees_boundary pa,
          hLift.basisA_map_eq k pa, swarmModelMeridianA.agrees_boundary pa]
      rcases hxPar with ⟨w, hw, hwEq⟩
      have hzm : swarmModelMeridianA.framing pa.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianA_framing_subset_ball2 ⟨pa.1, rfl⟩))
      have hzw : swarmParTorusMap sgn α ρ w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (s24cModelParTorusShell_subset_ball2
            (s24c_parTorus_subset_modelParTorusShell sgn hα0 hα hρ0 hρ ⟨w, hw, rfl⟩)))
      have heq_euc : swarmModelMeridianA.framing pa.1 = swarmParTorusMap sgn α ρ w :=
        (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
          hzm hzw (hcore_eq.symm.trans hwEq.symm)
      exact sub24_p_meridianA_bdyCore_disj_parTorus sgn hα0 hα hρ0 hρ u hu1 ⟨w, hw, heq_euc.symm⟩
    · rcases (SwarmV5.swarmLiftParTorus Qv hLift m sgn _ hρ0 _).subset_body_union_puncture hxPar with hB | hP
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body k m hkm)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) hB
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_punc k m)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) hP

/-- Boundary core points of `torusBasisAMap` and `torusBasisBMap` lie in `modelPuncturedTorus4D`. -/
private lemma sub24_p_torusBasisCore_mem_punctured (u : ClosedD2) (hu1 : ‖(u : Euc 2)‖ = 1) :
    let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr hu1⟩
    torusBasisAMap pa ∈ modelPuncturedTorus4D ∧ torusBasisBMap pa ∈ modelPuncturedTorus4D := by
  intro pa
  have hanti_norm : ‖torusAntiE0‖ = 1 := by
    have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
    nlinarith [norm_nonneg torusAntiE0]
  have hanti_dist : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusAntiE0, torusBaseE0]; norm_num
  have hrot0 : ∀ v : Euc 2, rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) v = v := fun v => by
    rw [mul_zero]; ext i; fin_cases i <;> simp [rotAngle2D]
  constructor
  · refine ⟨((⟨u.1, mem_sphere_zero_iff_norm.mpr hu1⟩,
        ⟨rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) torusAntiE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hanti_norm]⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) torusBaseE0, by
          rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖u.1 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) torusAntiE0 - torusBaseE0‖ ^ 2
    rw [hrot0, hanti_dist]; linarith [sq_nonneg ‖u.1 - torusBaseE0‖]
  · refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) torusAntiE0, by
          rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, hanti_norm]⟩,
        ⟨u.1, mem_sphere_zero_iff_norm.mpr hu1⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) torusAntiE0, by
          rw [mem_closedBall_zero_iff, norm_rotAngle2D, hanti_norm]⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (0 : ℝ)) torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖u.1 - torusBaseE0‖ ^ 2
    rw [hrot0, hanti_dist]; linarith [sq_nonneg ‖u.1 - torusBaseE0‖]

omit [SecondCountableTopology M] in
private lemma sub24_p_wCore_on_lower_bdry
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp0 : |p 0| ≤ 1) (hp1 : p 1 = p 0 ^ 2 - 1) :
    W.wCore p = Φ_col (parabSheetF (WithLp.toLp 2 ![p 0, 0])) := by
  have hmem : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈
      Metric.thickening W.r_top parabLensBdry4D :=
    Metric.self_subset_thickening W.hrtop_pos _ ⟨rfl, rfl, hp0, Or.inl hp1⟩
  have hEq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
      parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
    ext k; fin_cases k <;> simp [parabSheetF, hp1]
  rw [FramedWhitneyDiscOnCollar4D.wCore, W.eq_topTwist_near_bdry _ hmem, hEq,
    topTwistDiffeo_fixes_parabSheetF]

omit [SecondCountableTopology M] in
private lemma sub24_p_wCore_on_upper_bdry
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp0 : |p 0| ≤ 1) (hp1 : p 1 = 1 - p 0 ^ 2) :
    W.wCore p = Φ_col (parabSheetG (WithLp.toLp 2 ![0, p 0])) := by
  have hmem : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈
      Metric.thickening W.r_top parabLensBdry4D :=
    Metric.self_subset_thickening W.hrtop_pos _ ⟨rfl, rfl, hp0, Or.inr hp1⟩
  have hEq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
      parabSheetG (WithLp.toLp 2 ![0, p 0]) := by
    ext k; fin_cases k <;> simp [parabSheetG, hp1]
  rw [FramedWhitneyDiscOnCollar4D.wCore, W.eq_topTwist_near_bdry _ hmem, hEq,
    topTwistDiffeo_fixes_parabSheetG]

end StepFHelpers

/-! ## Section 3: Per-Parallel-Subcap Sequential Whitney Move (`sub24_stepF_move_one_parCap_param`) -/

section StepFMoveOne

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- Executes `03C3B.v6attack_cancel_cap_patch_seq` on a single Stage-1 parallel subcap
`c : Sub24ParCapIdx S1`, separating `C_par c` cleanly from every pushed base cap `E2.M_1 α`
and `exactNeckAndSlab`, while preserving `{1/2 ≤ ‖p.1‖}`, `extra05_r1WhitRadius η_fill` diameter,
finite double points, and all `S1.T / v5cStage1ExtObstacle / v0Stage4Obs / crescent` clearances. -/
private theorem sub24_stepF_move_one_parCap_param
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D)
    (c : Sub24ParCapIdx S1) :
    ∃ C' : SmoothCap4D (sub24_parCapBdry S1 C0.hG_eq c),
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C'.disc.framing p = (C0.C_par c).disc.framing p) ∧
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C'.disc.framing) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (Set.range C'.disc.core)
          (Set.range (E2.M_1 (m, false)).disc.core ∪
            SwarmV5.swarmRound2ExactDualCore Qv m (E2.M_1 (m, true)))) ∧
      Disjoint (C'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
        ((S1.T c.1.1).stage.toThickened.thickening) ∧
      Disjoint (Set.range C'.disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 c.1.1) ∧
      Disjoint (C'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv) ∧
      (∀ m : Qv.Q.S.κ,
        Disjoint (C'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
          ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      C'.disc.doublePoints.Finite := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let s : Finset B.Idx := (B.hIA_fin c).toFinset
  let e : Fin s.card ≃ {i : B.Idx // i ∈ s} := s.equivFin.symm
  let idx : Fin s.card → B.Idx := fun a => (e a).1
  have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
  have hidx_par (a : Fin s.card) : B.parIdx (idx a) = c :=
    (B.hIA_fin c).mem_toFinset.mp (e a).2
  have hCoreParEq (a : Fin s.card) (u : ClosedD2) :
      (C0.C_par (B.parIdx (idx a))).disc.core u = (C0.C_par c).disc.core u :=
    congrArg (fun c' => (C0.C_par c').disc.core u) (hidx_par a)
  have hDiscCoreMapEq (a : Fin s.card) (x : Euc 2) :
      discCoreMap4D (C0.C_par (B.parIdx (idx a))).disc x = discCoreMap4D (C0.C_par c).disc x :=
    congrArg (fun c' => discCoreMap4D (C0.C_par c').disc x) (hidx_par a)
  let L_global : Set M := s24cStage1Obs Qv hLift S1 K_par
  have hLglob_cl : IsClosed L_global :=
    s24cStage1Obs_isClosed Qv hLift hFull S1 hKpar_cl
  have hKobs_sub_L : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ L_global :=
    (sub24_p_stage3Obs_subset_v0Stage4Obs Qv).trans (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)
  have hBdy_sub_L : Set.range (sub24_parCapBdry S1 C0.hG_eq c).map ⊆ L_global := by
    rintro x hx
    refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, ?_⟩))
    cases hc : c.2
    · simp only [sub24_parCapBdry, hc, Bool.false_eq_true, ↓reduceIte] at hx
      exact (S1.T c.1.1).stage.toThickened.basisA_subset _ hx
    · simp only [sub24_parCapBdry, hc, ↓reduceIte] at hx
      exact (S1.T c.1.1).stage.toThickened.basisB_subset _ hx
  let openF (a : Fin s.card) : Set (Euc 2) :=
    B.φ_F (idx a) '' {q : Euc 2 | |q 0| < 1 + E2.δ_s (idx a) ∧ |q 1| < E2.δ_s (idx a)}
  have hopenF_open (a : Fin s.card) : IsOpen (openF a) := by
    have hRect : IsOpen {q : Euc 2 | |q 0| < 1 + E2.δ_s (idx a) ∧ |q 1| < E2.δ_s (idx a)} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact (B.φ_F (idx a)).isOpenMap _ hRect
  let K_other (a : Fin s.card) : Set M :=
    ⋃ β : Sub24BaseCapIdx Qv,
      if β = B.baseIdx (idx a) then ∅ else Set.range (E2.M_1 β).disc.core
  let K_selfOff (a : Fin s.card) : Set M :=
    (E2.M_1 (B.baseIdx (idx a))).disc.core '' {v : ClosedD2 | v.1 ∉ openF a}
  let K_disj (a : Fin s.card) : Set M := L_global ∪ K_other a ∪ K_selfOff a
  have hKdisj_cl (a : Fin s.card) : IsClosed (K_disj a) := by
    have hOther_lf : LocallyFinite fun β : Sub24BaseCapIdx Qv =>
        if β = B.baseIdx (idx a) then (∅ : Set M) else Set.range (E2.M_1 β).disc.core :=
      E2.hM1_lf.subset fun β => by
        by_cases hβ : β = B.baseIdx (idx a)
        · simp [hβ]
        · simp only [hβ, ↓reduceIte]; exact (E2.M_1 β).disc.range_core_subset
    have hOther_cl : IsClosed (K_other a) :=
      hOther_lf.isClosed_iUnion fun β => by
        by_cases hβ : β = B.baseIdx (idx a)
        · simp [hβ]
        · simp only [hβ, ↓reduceIte]; exact (isCompact_range (E2.M_1 β).disc.core.continuous).isClosed
    have hSelf_cl : IsClosed (K_selfOff a) := by
      have hSub_cl : IsClosed {v : ClosedD2 | v.1 ∉ openF a} :=
        (hopenF_open a).isClosed_compl.preimage continuous_subtype_val
      exact (hSub_cl.isCompact.image (E2.M_1 (B.baseIdx (idx a))).disc.core.continuous).isClosed
    exact (hLglob_cl.union hOther_cl).union hSelf_cl
  have hW_disj_L (a : Fin s.card) : Disjoint ((D.W (idx a)).wCore '' parabLens2D) L_global :=
    (D.W (idx a)).disj_K.mono_left (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0],
        Metric.self_subset_thickening (D.W (idx a)).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩)
  have hW_disj_K (a : Fin s.card) : Disjoint ((D.W (idx a)).wCore '' parabLens2D) (K_disj a) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ((hL | hOth) | hSelf)
    · exact Set.disjoint_left.mp (hW_disj_L a) ⟨p, hp, rfl⟩ hL
    · rcases Set.mem_iUnion.mp hOth with ⟨β, hβ⟩
      by_cases hEqB : β = B.baseIdx (idx a)
      · simp [hEqB] at hβ
      · simp only [hEqB, ↓reduceIte] at hβ
        rcases hβ with ⟨v, hvEq⟩
        by_cases hpInt : p ∈ parabLensInt2D
        · exact E2.hM1_clr β (idx a) p hpInt v hvEq
        · rcases E2.hM1_mov β v with hUnch | ⟨-, -, -, hNoW⟩
          · have hEq0 : (sub24_baseCap0 outCaps β).disc.core v = (D.W (idx a)).wCore p :=
              hUnch.symm.trans hvEq
            have hpBdry : p ∈ parabLensBdry2D := by
              refine ⟨hp.1, ?_⟩
              by_contra hnot
              push Not at hnot
              exact hpInt ⟨lt_of_le_of_ne hp.1 (fun h => by
                  have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
                  exact hnot.1 (by linarith [hp.2.1, hp.2.2, hsq])),
                lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hp.2.2 hnot.2⟩
            have hlo : p 1 = p 0 ^ 2 - 1 := by
              rcases hpBdry.2 with hlo | hhi
              · exact hlo
              · by_cases hlt : |p 0| < 1
                · have hUp := sub24_p_wCore_on_upper_bdry (D.W (idx a)) hp.1 hhi
                  have hGeq := D.hG_eq (idx a) 0 (p 0)
                    (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
                    (by simp; linarith [(D.W (idx a)).hrtop_pos])
                  exact absurd (hEq0.trans (hUp.trans hGeq))
                    (B.hG_arc_off_B (idx a) β v (p 0) hlt)
                · have hsq : p 0 ^ 2 = 1 := by
                    have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                    rw [← sq_abs, hab]; norm_num
                  linarith
            have hLoW := sub24_p_wCore_on_lower_bdry (D.W (idx a)) hp.1 hlo
            have hFeq := D.hF_eq (idx a) (p 0) 0
              (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
              (by simp; linarith [(D.W (idx a)).hrtop_pos])
            have hCl := B.hF_strip_clean (idx a) β v (p 0) 0
              (by linarith [hp.1, B.hδs0 (idx a)]) (by simp [(B.hδs0 (idx a)).le])
              (hEq0.trans (hLoW.trans hFeq))
            exact hEqB hCl.1
          · exact hNoW (idx a) ⟨p, hp, hvEq.symm⟩
    · rcases hSelf with ⟨v, hvNot, hvEq⟩
      by_cases hpInt : p ∈ parabLensInt2D
      · exact E2.hM1_clr (B.baseIdx (idx a)) (idx a) p hpInt v hvEq
      · rcases E2.hM1_mov (B.baseIdx (idx a)) v with hUnch | ⟨-, -, -, hNoW⟩
        · have hEq0 : (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v = (D.W (idx a)).wCore p :=
            hUnch.symm.trans hvEq
          have hpBdry : p ∈ parabLensBdry2D := by
            refine ⟨hp.1, ?_⟩
            by_contra hnot
            push Not at hnot
            exact hpInt ⟨lt_of_le_of_ne hp.1 (fun h => by
                have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs, h]; norm_num
                exact hnot.1 (by linarith [hp.2.1, hp.2.2, hsq])),
              lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1), lt_of_le_of_ne hp.2.2 hnot.2⟩
          have hlo : p 1 = p 0 ^ 2 - 1 := by
            rcases hpBdry.2 with hlo | hhi
            · exact hlo
            · by_cases hlt : |p 0| < 1
              · have hUp := sub24_p_wCore_on_upper_bdry (D.W (idx a)) hp.1 hhi
                have hGeq := D.hG_eq (idx a) 0 (p 0)
                  (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
                  (by simp; linarith [(D.W (idx a)).hrtop_pos])
                exact absurd (hEq0.trans (hUp.trans hGeq))
                  (B.hG_arc_off_B (idx a) (B.baseIdx (idx a)) v (p 0) hlt)
              · have hsq : p 0 ^ 2 = 1 := by
                  have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                  rw [← sq_abs, hab]; norm_num
                linarith
          have hLoW := sub24_p_wCore_on_lower_bdry (D.W (idx a)) hp.1 hlo
          have hFeq := D.hF_eq (idx a) (p 0) 0
            (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
            (by simp; linarith [(D.W (idx a)).hrtop_pos])
          have hCl := B.hF_strip_clean (idx a) (B.baseIdx (idx a)) v (p 0) 0
            (by linarith [hp.1, B.hδs0 (idx a)]) (by simp [(B.hδs0 (idx a)).le])
            (hEq0.trans (hLoW.trans hFeq))
          exact hvNot ⟨WithLp.toLp 2 ![p 0, 0],
            ⟨by simp; linarith [hp.1, E2.hδs_pos (idx a)], by simp [E2.hδs_pos (idx a)]⟩,
            hCl.2.symm⟩
        · exact hNoW (idx a) ⟨p, hp, hvEq.symm⟩
  -- Execute `03C3B.v6attack_cancel_cap_patch_seq` on `C0.C_par c`:
  obtain ⟨t_0, s_0, C', S_all, hts, -, -, hCollar, hOut, hIn, -, -, hFinDP, hSmall⟩ :=
    v6attack_cancel_cap_patch_seq P.orient
      (s24c_r1PreSlab2_le_chain3_r1Whit η_fill) (fun _ => le_rfl)
      s.card (C0.C_par c) (C0.hCpar_finDP c) (C0.hCpar_small c)
      (fun _ _ => le_rfl)
      (fun a => E2.hδs_pos (idx a)) (fun a => D.hρ'0 (idx a)) (fun a => D.hρ'1 (idx a))
      (fun a => E2.hδs_rho (idx a))
      (fun a => D.hΦ'_sm (idx a)) (fun a => D.hΦ'_inj (idx a)) (fun a => D.hΦ'_bij (idx a))
      (fun a => D.W (idx a))
      (fun a => E2.hδs_pos (idx a))
      (fun a => le_min (E2.hδs_rtop (idx a)) (E2.hδs_rho (idx a)))
      (fun a => B.φ_G (idx a)) (fun a => B.hφG_cd (idx a)) (fun a => B.hφG_inv (idx a))
      (fun a _ ⟨q, hq, hqEq⟩ => B.hφG_ball (idx a)
        ⟨q, ⟨hq.1.trans (E2.hδs_str (idx a)), hq.2.trans (by linarith [E2.hδs_str (idx a)])⟩, hqEq⟩)
      (fun a b hab => (B.hG_strip_pw (idx a) (idx b) (fun h => hab (hidx_inj h))
        ((hidx_par a).trans (hidx_par b).symm)).mono
        (by rintro _ ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq.1.trans (E2.hδs_str (idx a)), hq.2.trans (by linarith [E2.hδs_str (idx a)])⟩, rfl⟩)
        (by rintro _ ⟨q, hq, rfl⟩
            exact ⟨q, ⟨hq.1.trans (E2.hδs_str (idx b)), hq.2.trans (by linarith [E2.hδs_str (idx b)])⟩, rfl⟩))
      (fun a b hab => D.hCol_pw (fun h => hab (hidx_inj h)))
      (fun a t' s' hs' ht' =>
        (D.hG_eq (idx a) t' s' (hs'.trans (by linarith [E2.hδs_rtop (idx a)]))
          (ht'.trans (E2.hδs_rtop (idx a)))).trans
        ((B.hΦ_sheetG (idx a) t' s' (hs'.trans (by linarith [E2.hδs_str (idx a)]))
          (ht'.trans (E2.hδs_str (idx a)))).trans (hDiscCoreMapEq a _)))
      (fun a u t' s' hs' ht' hEq =>
        (B.hG_strip_clean_global (idx a) c u t' s'
          (hs'.trans (by linarith [E2.hδs_str (idx a)]))
          (ht'.trans (E2.hδs_str (idx a)))
          (hEq.trans (D.hG_eq (idx a) t' s' (hs'.trans (by linarith [E2.hδs_rtop (idx a)]))
            (ht'.trans (E2.hδs_rtop (idx a)))))).2)
      (fun a p hp q hq0 hq1 hEq => by
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
        rw [hqv] at hEq
        exact E2.hF_clr (idx a) (idx a) p hp (q 0) (q 1) hq0 hq1 hEq)
      (fun a p hp s' hs' => E2.hG_clr_self (idx a) p hp s' hs')
      (fun a b hab p hp t' s' hs' ht' =>
        E2.hG_clr_ne (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp t' s' hs' ht')
      (fun a => D.hFin_par (idx a) c)
      (fun a p hp u hEq => ⟨D.hPar_hit_inner (idx a) c p u hp hEq, D.hTr_par (idx a) c p u hp hEq⟩)
      (fun a p hp u hEq u' hu' => D.hNoDP_par_par (idx a) c p u hp hEq u' hu')
      (fun a b hab p hp u hEq => D.hNoPar_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) c p u hp hEq)
      (fun a p hp u hEq => by
        have hhi : p 1 = 1 - p 0 ^ 2 := by
          rcases hp.2 with hlo | hhi
          · by_cases hlt : |p 0| < 1
            · have hLoW := sub24_p_wCore_on_lower_bdry (D.W (idx a)) hp.1 hlo
              have hFeq := D.hF_eq (idx a) (p 0) 0
                (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
                (by simp; linarith [(D.W (idx a)).hrtop_pos])
              exact absurd (hEq.symm.trans (hLoW.trans hFeq)) (B.hF_arc_off_T (idx a) c u (p 0) hlt)
            · have hsq : p 0 ^ 2 = 1 := by
                have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                rw [← sq_abs, hab]; norm_num
              linarith
          · exact hhi
        have hUp := sub24_p_wCore_on_upper_bdry (D.W (idx a)) hp.1 hhi
        have hGeq := D.hG_eq (idx a) 0 (p 0)
          (by linarith [hp.1, (D.W (idx a)).hrtop_pos])
          (by simp; linarith [(D.W (idx a)).hrtop_pos])
        exact ⟨hhi, (B.hG_strip_clean_global (idx a) c u 0 (p 0)
          (by linarith [hp.1, B.hδs0 (idx a)]) (by simp [(B.hδs0 (idx a)).le])
          (hEq.symm.trans (hUp.trans hGeq))).2⟩)
      (fun a b hab p hp q hq hEq => D.hCross_int (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq hEq)
      (fun a b hab p hp q hq => D.hTr_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq)
      (fun a p hp b₁ q₁ b₂ q₂ hb₁ hb₂ hq₁ hq₂ h1 h2 => by
        obtain ⟨hj, hq⟩ := D.hCross_uniq (idx a) p hp (idx b₁) q₁ (idx b₂) q₂
          (fun h => hb₁ (hidx_inj h)) (fun h => hb₂ (hidx_inj h)) hq₁ hq₂ h1 h2
        exact ⟨hidx_inj hj, hq⟩)
      hKdisj_cl hLglob_cl hW_disj_K hW_disj_L hKobs_sub_L hBdy_sub_L
  let P_G (a : Fin s.card) : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ t_0 a ∧ |q 1| ≤ s_0 a}
  -- Helper: any subset `Z ⊆ L_global` avoided by `C0.C_par c` on `u` is avoided by `C'` on `u`.
  have hAvoid_subL : ∀ (Z : Set M), Z ⊆ L_global → ∀ (u : ClosedD2),
      (C0.C_par c).disc.core u ∉ Z → C'.disc.core u ∉ Z := fun Z hZL u hC0 => by
    by_cases hmem : ∃ a : Fin s.card, u.1 ∈ B.φ_G (idx a) '' P_G a
    · rcases hmem with ⟨a, ha⟩
      exact fun huZ => (hIn a u ha).1 (Or.inl (Or.inl (hZL huZ)))
    · push Not at hmem
      rw [hOut u hmem]; exact hC0
  -- Helper: full range of `C0.C_par c` avoids every `exactNeckAndSlab Qv m`.
  have hC0_disj_neckSlab (m : Qv.Q.S.κ) :
      Disjoint (Set.range (C0.C_par c).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hNS
    by_cases hu : (u : Euc 2) ∈ OpenD2
    · exact Set.disjoint_left.mp (C0.hCpar_open_clear_v0Stage4Obs c) ⟨u, hu, rfl⟩
        (sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m hNS)
    · have hu1 : ‖(u : Euc 2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (le_of_not_gt fun h => hu (mem_ball_zero_iff.mpr h))
      let pa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hu1⟩
      have hCore_bdy : (C0.C_par c).disc.core u = (sub24_parCapBdry S1 C0.hG_eq c).map pa :=
        (C0.C_par c).disc.agrees_boundary pa
      rw [hCore_bdy] at hNS
      have hTor_mem : (sub24_parCapBdry S1 C0.hG_eq c).map pa ∈
          (S1.t c.1.1).torusMap c.1.2.1 '' modelPuncturedTorus4D := by
        cases hc : c.2
        · simp only [sub24_parCapBdry, hc, Bool.false_eq_true, ↓reduceIte]
          rw [C0.hB_A c.1.1 c.1.2.1 pa]
          exact ⟨torusBasisAMap pa, (sub24_p_torusBasisCore_mem_punctured u hu1).1, rfl⟩
        · simp only [sub24_parCapBdry, hc, ↓reduceIte]
          rw [C0.hB_B c.1.1 c.1.2.1 pa]
          exact ⟨torusBasisBMap pa, (sub24_p_torusBasisCore_mem_punctured u hu1).2, rfl⟩
      exact Set.disjoint_left.mp (hClear_car.2.1 m c.1.1 c.1.2.1) hTor_mem hNS
  refine ⟨C', hCollar, hSmall, ?_, ?_, ?_, ?_, ?_, hFinDP⟩
  · -- `Disjoint (Set.range C'.disc.core) (range (M_A1 m).core ∪ exactDualCore (M_B1 m))`
    intro m
    have hMB1_col : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (E2.M_1 (m, true)).disc.framing p =
          (Qv.Q.cornerChart m).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p hp =>
      (E2.hM1_collar (m, true) p hp).trans (outCaps.toF3S2.validB.hCollar m p hp)
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (E2.M_1 (m, true)) hMB1_col,
      Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ (hA | hNS | hB)
    · -- Hit with `M_A1 m = E2.M_1 (m, false)`:
      rcases hA with ⟨v, hvEq⟩
      by_cases hmem : ∃ a : Fin s.card, x.1 ∈ B.φ_G (idx a) '' P_G a
      · rcases hmem with ⟨a, ha⟩
        by_cases hβ : (m, false) = B.baseIdx (idx a)
        · by_cases hvIn : v.1 ∈ openF a
          · rcases hvIn with ⟨q, ⟨hq0, hq1⟩, hqEq⟩
            have hv_keep : v.1 ∈ B.φ_F (idx a) ''
                {q : Euc 2 | |q 0| ≤ 1 + E2.δ_s (idx a) ∧ |q 1| ≤ E2.δ_s (idx a)} :=
              ⟨q, ⟨hq0.le, hq1.le⟩, hqEq⟩
            have hM1_eq : (E2.M_1 (m, false)).disc.core v =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v := by
              rw [hβ]; exact E2.hM1_keep (idx a) v hv_keep
            have hv_norm : ‖(v : Euc 2)‖ < 1 / 2 :=
              mem_ball_zero_iff.mp (B.hφF_ball (idx a)
                ⟨q, ⟨hq0.le.trans (by linarith [E2.hδs_str (idx a)]),
                     hq1.le.trans (E2.hδs_str (idx a))⟩, hqEq⟩)
            have hCore_eq_map : (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v =
                discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc v.1 := by
              have hv_eq : handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩) =
                  euc2ProdToEuc4 (v.1, 0) := rfl
              change (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.framing (v, ⟨0, _⟩) =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap (euc2ProdToEuc4 (v.1, 0))
              rw [← (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap_eq]; rfl
            have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext l; fin_cases l <;> rfl
            have hΦ_eq : D.Φ' (idx a) (parabSheetF q) = (E2.M_1 (m, false)).disc.core v := by
              rw [hM1_eq, hCore_eq_map, ← hqEq, hqv]
              exact (D.hF_eq (idx a) (q 0) (q 1)
                (hq0.le.trans (by linarith [E2.hδs_rtop (idx a)]))
                (hq1.le.trans (E2.hδs_rtop (idx a)))).trans
                (B.hΦ_sheetF (idx a) (q 0) (q 1)
                  (hq0.le.trans (by linarith [E2.hδs_str (idx a)]))
                  (hq1.le.trans (E2.hδs_str (idx a))))
            exact (hIn a x ha).2 q hq0.le hq1.le (hvEq.symm.trans hΦ_eq.symm)
          · exact (hIn a x ha).1 (Or.inr ⟨v, hvIn, by rw [← hβ]; exact hvEq⟩)
        · exact (hIn a x ha).1 (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(m, false), by simp only [hβ, ↓reduceIte]; exact ⟨v, hvEq⟩⟩)))
      · push Not at hmem
        rw [hOut x hmem] at hvEq
        rcases E2.hM1_mov (m, false) v with hUnch | ⟨-, -, hNoPar, -⟩
        · rw [hUnch] at hvEq
          obtain ⟨i, hiPar, -, hiPts⟩ := B.hCoverHits (m, false) c x v hvEq.symm
          let a : Fin s.card := e.symm ⟨i, (B.hIA_fin c).mem_toFinset.mpr hiPar⟩
          have hia : idx a = i := congrArg Subtype.val (e.apply_symm_apply _)
          have hx_in : x.1 ∈ B.φ_G (idx a) '' P_G a := by
            rw [hia]
            rcases hiPts with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨?_, ?_⟩, (B.hφG_pts i).1⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨?_, ?_⟩, (B.hφG_pts i).2⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
          exact hmem a hx_in
        · exact hNoPar (Set.mem_iUnion.mpr ⟨c, x, hvEq.symm⟩)
    · -- Hit with `exactNeckAndSlab Qv m`:
      exact hAvoid_subL _ ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
        (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) x
        (fun h => Set.disjoint_left.mp (hC0_disj_neckSlab m) ⟨x, rfl⟩ h) hNS
    · -- Hit with inner core of `M_B1 m = E2.M_1 (m, true)`:
      rcases hB with ⟨v, -, hvEq⟩
      by_cases hmem : ∃ a : Fin s.card, x.1 ∈ B.φ_G (idx a) '' P_G a
      · rcases hmem with ⟨a, ha⟩
        by_cases hβ : (m, true) = B.baseIdx (idx a)
        · by_cases hvIn : v.1 ∈ openF a
          · rcases hvIn with ⟨q, ⟨hq0, hq1⟩, hqEq⟩
            have hv_keep : v.1 ∈ B.φ_F (idx a) ''
                {q : Euc 2 | |q 0| ≤ 1 + E2.δ_s (idx a) ∧ |q 1| ≤ E2.δ_s (idx a)} :=
              ⟨q, ⟨hq0.le, hq1.le⟩, hqEq⟩
            have hM1_eq : (E2.M_1 (m, true)).disc.core v =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v := by
              rw [hβ]; exact E2.hM1_keep (idx a) v hv_keep
            have hCore_eq_map : (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.core v =
                discCoreMap4D (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc v.1 := by
              change (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.framing (v, ⟨0, _⟩) =
                (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap (euc2ProdToEuc4 (v.1, 0))
              rw [← (sub24_baseCap0 outCaps (B.baseIdx (idx a))).disc.extMap_eq]; rfl
            have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext l; fin_cases l <;> rfl
            have hΦ_eq : D.Φ' (idx a) (parabSheetF q) = (E2.M_1 (m, true)).disc.core v := by
              rw [hM1_eq, hCore_eq_map, ← hqEq, hqv]
              exact (D.hF_eq (idx a) (q 0) (q 1)
                (hq0.le.trans (by linarith [E2.hδs_rtop (idx a)]))
                (hq1.le.trans (E2.hδs_rtop (idx a)))).trans
                (B.hΦ_sheetF (idx a) (q 0) (q 1)
                  (hq0.le.trans (by linarith [E2.hδs_str (idx a)]))
                  (hq1.le.trans (E2.hδs_str (idx a))))
            exact (hIn a x ha).2 q hq0.le hq1.le (hvEq.symm.trans hΦ_eq.symm)
          · exact (hIn a x ha).1 (Or.inr ⟨v, hvIn, by rw [← hβ]; exact hvEq⟩)
        · exact (hIn a x ha).1 (Or.inl (Or.inr (Set.mem_iUnion.mpr
            ⟨(m, true), by simp only [hβ, ↓reduceIte]; exact ⟨v, hvEq⟩⟩)))
      · push Not at hmem
        rw [hOut x hmem] at hvEq
        rcases E2.hM1_mov (m, true) v with hUnch | ⟨-, -, hNoPar, -⟩
        · have hvEq0 : (C0.C_par c).disc.core x = (sub24_baseCap0 outCaps (m, true)).disc.core v :=
            hvEq.symm.trans hUnch
          obtain ⟨i, hiPar, -, hiPts⟩ := B.hCoverHits (m, true) c x v hvEq0
          let a : Fin s.card := e.symm ⟨i, (B.hIA_fin c).mem_toFinset.mpr hiPar⟩
          have hia : idx a = i := congrArg Subtype.val (e.apply_symm_apply _)
          have hx_in : x.1 ∈ B.φ_G (idx a) '' P_G a := by
            rw [hia]
            rcases hiPts with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), 1], ⟨?_, ?_⟩, (B.hφG_pts i).1⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
            · refine ⟨WithLp.toLp 2 ![(0 : ℝ), -1], ⟨?_, ?_⟩, (B.hφG_pts i).2⟩
              · simp [(hts a).1.le]
              · simp; linarith [(hts a).2.2.1]
          exact hmem a hx_in
        · exact hNoPar (Set.mem_iUnion.mpr ⟨c, x, hvEq.symm⟩)
  · -- `Disjoint (C'.disc.core '' OpenD2) (S1.T c.1.1).stage.toThickened.thickening`
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact hAvoid_subL _ (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨c.1.1, hx⟩))) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_open_disj_stage1 c c.1.1) ⟨u, hu, rfl⟩ h)
  · -- `Disjoint (Set.range C'.disc.core) (v5cStage1ExtObstacle S1 c.1.1)`
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
    exact hAvoid_subL _ (s24c_v5cExt_subset_stage1Obs Qv hLift S1 _ c.1.1) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_clear_ext c) ⟨u, rfl⟩ h)
  · -- `Disjoint (C'.disc.core '' OpenD2) (v0Stage4Obs Qv)`
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact hAvoid_subL _ (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_open_clear_v0Stage4Obs c) ⟨u, hu, rfl⟩ h)
  · -- `∀ m, Disjoint (C'.disc.core '' OpenD2) (scaledEmbed '' v0ModelArchedCrescent)`
    intro m; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
    exact hAvoid_subL _ (sub24_p_crescent_subset_stage1Obs Qv hLift S1 _ m) u
      (fun h => Set.disjoint_left.mp (C0.hCpar_open_clear_crescent c m) ⟨u, hu, rfl⟩ h)

end StepFMoveOne

/-! ## Section 4: Global Step-F Packaging (`sub24_stepF_move_and_package`) -/

section StepFPackaging

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL STEP F (`sub24_stepF_move_and_package`)**:
Consumes ANY Step-E.2 pushed base-cap bundle `E2 : Sub24StepE2Param` (over `Sub24_05A`'s
inner-hits family `D`), executes `03C3B.v6attack_cancel_cap_patch_seq` on every Stage-1 parallel
subcap `c : Sub24ParCapIdx S1`, and packages literal `Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1`! -/
theorem sub24_stepF_move_and_package_param
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D) :
    Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1) := by
  classical
  -- Move every Stage-1 parallel subcap `c : Sub24ParCapIdx S1` simultaneously (independently per `c`):
  have hPar_ex := fun c : Sub24ParCapIdx S1 =>
    sub24_stepF_move_one_parCap_param Qv hLift hFull outCaps S1 hClear_car C0 B hKpar_cl D E2 c
  choose C_new hCnew_col hCnew_sm hCnew_M1 hCnew_s1 hCnew_ext hCnew_v0 hCnew_cr hCnew_dp using hPar_ex
  let M_A1 (k : Qv.Q.S.κ) :
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)) :=
    E2.M_1 (k, false)
  let M_B1 (k : Qv.Q.S.κ) :
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)) :=
    E2.M_1 (k, true)
  have hMB1_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_B1 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    fun k p hp => (E2.hM1_collar (k, true) p hp).trans (outCaps.toF3S2.validB.hCollar k p hp)
  -- Helper: any subset `Z ⊆ s24cStage1Obs Qv hLift S1 K_par` avoided by
  -- `M_0 α` at `u` is avoided by `E2.M_1 α` at `u`.
  have hM1_avoid_stage1 : ∀ (α : Sub24BaseCapIdx Qv) (Z : Set M),
      Z ⊆ s24cStage1Obs Qv hLift S1 K_par → ∀ (u : ClosedD2),
      (sub24_baseCap0 outCaps α).disc.core u ∉ Z → (E2.M_1 α).disc.core u ∉ Z := by
    intro α Z hZ u h0 huZ
    rcases E2.hM1_mov α u with hUnch | ⟨hNoS1, -, -, -⟩
    · exact h0 (hUnch ▸ huZ)
    · exact hNoS1 (hZ huZ)
  -- Valid `V0ValidCapBV2_NoPar` for `M_B1`:
  have hValidMB1 : V0ValidCapBV2_NoPar Qv hLift (extra05_r1WhitRadius η_fill) M_B1 := {
    hCollar := hMB1_collar
    hSmall := fun k => E2.hM1_small (k, true)
    hOuterCollarCore := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
      exact hM1_avoid_stage1 (k, true) _ (s24c_outerCollar_subset_stage1Obs Qv hLift S1 _ l) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hOuterCollarCore k l) ⟨u, rfl⟩ h)
    hWhitneyCore := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huW
      rcases E2.hM1_mov (k, true) u with hUnch | ⟨-, hNoW, -, -⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.validB.hWhitneyCore k l)
          ⟨u, rfl⟩ (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hInner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.validB.hInner_clear_neckSlab k m) ⟨u, hu, rfl⟩ h)
  }
  -- Initial `M_0` stage-1 torus clearance (both `capA` and `capB`):
  have hM0_clear_stage1Tor : ∀ (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (sub24_baseCap0 outCaps α).disc.core) := by
    intro α l j
    have hCoreSub : Set.range (sub24_baseCap0 outCaps α).disc.core ⊆ outCaps.toF3S2.clean.carrierUnion :=
      (sub24_baseCap0 outCaps α).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps α)
    have hEx := hClear_car.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear_car.1 ⟨l, j, hpar⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      refine Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))) ?_)
      rcases α with ⟨k, b⟩
      cases b
      · exact (sub24_p_capA0_core_disj_parTorus outCaps k m sgn hα0 hα200 hρ0' hρ8).symm
      · exact (outCaps.toF3S2.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0' hρ8).symm
  -- Helper for `C_parA / C_parB` boundary cast (`(j.cast h).cast h.symm = j` definitionally):
  let C_parA (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) :
      SmoothCap4D ((S1.T k).stage.toThickened.basisA j) :=
    C_new (⟨k, j.cast (C0.hG_eq k), h⟩, false)
  let C_parB (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (C0.hG_eq k))) :
      SmoothCap4D ((S1.T k).stage.toThickened.basisB j) :=
    C_new (⟨k, j.cast (C0.hG_eq k), h⟩, true)
  exact ⟨{
    hG_eq := C0.hG_eq
    M_A1 := M_A1
    M_B1 := M_B1
    validMB1 := hValidMB1
    hMA1_collar := fun k p hp => E2.hM1_collar (k, false) p hp
    hMA1_small := fun k => E2.hM1_small (k, false)
    hMA1_outerCollar := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩
      exact hM1_avoid_stage1 (k, false) _ (s24c_outerCollar_subset_stage1Obs Qv hLift S1 _ l) u
        (fun h => Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_collar k l)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) h)
    hMA1_whitney := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huW
      rcases E2.hM1_mov (k, false) u with hUnch | ⟨-, hNoW, -, -⟩
      · exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_whitney k l)
          ((outCaps.toF3S2.clean.capA k).disc.range_core_subset ⟨u, rfl⟩) (hUnch ▸ huW)
      · exact hNoW (Set.mem_iUnion.mpr ⟨l, huW⟩)
    hMA1_inner_clear_neckSlab := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, -, rfl⟩
      exact hM1_avoid_stage1 (k, false) _
        ((sub24_p_exactNeckAndSlab_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (outCaps.capA_core_disj_exactNeckAndSlab k m) ⟨u, rfl⟩ h)
    hMA1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, false) _
        ((sub24_p_capBdy_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (sub24_p_capBdy_subset_bodyPunc Qv m h))
    hMA1_finDP := fun k => by
      obtain ⟨pair, -⟩ := E2.hM1_pair (k, false) (k, false)
      exact pair.finite.subset fun ⟨u, v⟩ ⟨hne, hEq⟩ =>
        ⟨fun h => hne (congrArg Prod.snd h), hEq⟩
    hMB1_inner_clear_crescent := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _ (sub24_p_crescent_subset_stage1Obs Qv hLift S1 _ m) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (extra05E_crescent_sub_body_union_punc Qv hLift m h))
    hMB1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩
      exact hM1_avoid_stage1 (k, true) _
        ((sub24_p_capBdy_subset_v0Stage4Obs Qv m).trans
          (sub24_p_v0Stage4Obs_subset_stage1Obs Qv hLift S1 _)) u
        (fun h => Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
            mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
          (sub24_p_capBdy_subset_bodyPunc Qv m h))
    hM1_clear_stage1Tor := fun k l j => by
      have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆
          s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by
          rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)⟩))
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
      refine Disjoint.union_right ?_ (Disjoint.union_right (hClear_car.2.1 k l j) ?_)
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, false) _ hTor_sub u
          (fun h => Set.disjoint_left.mp (hM0_clear_stage1Tor (k, false) l j) h ⟨u, rfl⟩)
      · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
        exact hM1_avoid_stage1 (k, true) _ hTor_sub u
          (fun h => Set.disjoint_left.mp (hM0_clear_stage1Tor (k, true) l j) h ⟨u, rfl⟩)
    hM1_clear_retBase := fun k l => by
      have hRet_sub : S1.B.swarmRetainedBase S1.ρ l ⊆
          s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, by rw [S1.stage1_thickening_eq l]; exact Or.inl hx⟩))
      refine Disjoint.union_right ?_ ?_
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, false) _ hRet_sub u (fun h =>
          Set.disjoint_left.mp (hClear_car.2.2.2.2.1 l) h
            (s24c_baseCap0_sub_carrier outCaps (k, false)
              ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))
      · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
        exact hM1_avoid_stage1 (k, true) _ hRet_sub u (fun h =>
          Set.disjoint_left.mp (hClear_car.2.2.2.2.1 l) h
            (s24c_baseCap0_sub_carrier outCaps (k, true)
              ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))
    hM1_clear_localFill_closed := fun k l j hnot => by
      have hEx := hClear_car.2.2.2.1 l j
      cases hk : S1.kind l j with
      | parallelTorus =>
        exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        rw [hk] at hEx
        have hLoc_sub : s24cPunctureClosedBall S1 l j ⊆
            s24cStage1Obs Qv hLift S1 K_par := fun x hx =>
          Or.inr (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, by simp only [hk]; exact hx⟩⟩)
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (hMB1_collar k)]
        refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
        · rw [Set.disjoint_right]; rintro _ ⟨u, rfl⟩
          exact hM1_avoid_stage1 (k, false) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl
              (s24c_baseCap0_sub_carrier outCaps (k, false)
                ((sub24_baseCap0 outCaps (k, false)).disc.range_core_subset ⟨u, rfl⟩)))))
        · exact hEx.1.mono_right ((Set.subset_iUnion (fun m =>
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
            (Set.subset_union_right.trans Set.subset_union_left))
        · rw [Set.disjoint_right]; rintro _ ⟨u, -, rfl⟩
          exact hM1_avoid_stage1 (k, true) _ hLoc_sub u (fun h =>
            Set.disjoint_left.mp hEx.1 h (Or.inl (Or.inl
              (s24c_baseCap0_sub_carrier outCaps (k, true)
                ((sub24_baseCap0 outCaps (k, true)).disc.range_core_subset ⟨u, rfl⟩)))))
    hM1_hit_inner := fun k m isB u v hne hEq => by
      cases isB
      · exact E2.hM1_hit_inner (k, false) (m, true) u v hne hEq
      · exact E2.hM1_hit_inner (k, true) (m, true) u v hne hEq
    hM1_hit_transv := fun k m isB u v hne hEq => by
      cases isB
      · exact E2.hM1_hit_transv (k, false) (m, true) u v hne hEq
      · exact E2.hM1_hit_transv (k, true) (m, true) u v hne hEq
    C_parA := C_parA
    C_parB := C_parB
    hCpar_collar := fun k j h p hp => by
      constructor
      · refine (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, false) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, false))
      · refine (hCnew_col (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        refine (C0.hCpar_collar (⟨k, j.cast (C0.hG_eq k), h⟩, true) p hp).trans ?_
        exact congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 C0.hG_eq C0.hB_A C0.hB_B
          (⟨k, j.cast (C0.hG_eq k), h⟩, true))
    hCpar_small := fun k j h =>
      ⟨hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_sm (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_disj_M1 := fun m k j h =>
      ⟨hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       hCnew_M1 (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    hCpar_open_disj_ownStage1 := fun k j h =>
      ⟨hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_s1 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_clear_ext := fun k j h =>
      ⟨hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_ext (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h =>
      ⟨hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, false),
       hCnew_v0 (⟨k, j.cast (C0.hG_eq k), h⟩, true)⟩
    hCpar_open_clear_crescent := fun m k j h =>
      ⟨hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, false) m,
       hCnew_cr (⟨k, j.cast (C0.hG_eq k), h⟩, true) m⟩
    Z_fill_sep := E2.Z_fill_sep
    hZfill_closed := E2.hZfill_closed
    hZfill_disj := E2.hZfill_disj
    hM1_pair := fun k m isB => by
      cases isB
      · exact E2.hM1_pair (k, false) (m, true)
      · exact E2.hM1_pair (k, true) (m, true)
  }⟩

end StepFPackaging

/-! ## Section 5: End-to-End `K_par = ∅` Wiring (`V0Sub24ParTorStepEmpty → V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`) -/

section EndToEndNoParReduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Direct Steps E.1 + E.2 + F (`K_par` arbitrary closed subset of `s24cParTorusShellUnion Qv`)**:
Transforms ANY Step-D `FinWhitney` family `SD` into `Extra05Round1SeparatedCapsV2_NoPar`! -/
theorem sub24_stepE1_to_separatedCapsNoPar_param
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par) (hKpar_sub : K_par ⊆ s24cParTorusShellUnion Qv)
    (SD : S24CStepDFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par) :
    Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1) := by
  obtain ⟨D_sub⟩ := sub24_pullIn_outerAnnulus_hits Qv hLift hFull outCaps S1 hClear_car C0 B
    hKpar_cl hKpar_sub SD
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨E2⟩ := sub24_stepE2_paired_pushOff_baseCaps_param Qv hLift hFull outCaps S1 Z_slab
    hZsl_cl hZsl_disj C0 B hKpar_cl D
  exact sub24_stepF_move_and_package_param Qv hLift hFull outCaps S1 hClear_car C0 B hKpar_cl D E2

/-- **Direct Steps E.2 + F at `K_par = ∅`**: consumes the EXACT output of
`V0_03D_02B.v0d_stepE1_innerHits_empty_of_parTorStep` and outputs `Extra05Round1SeparatedCapsV2_NoPar`! -/
theorem sub24_innerHitsEmpty_to_separatedCapsNoPar
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (D_sub : Sub24InnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B ∅) :
    Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1) := by
  let D := sub24_innerHits_to_s24c D_sub
  obtain ⟨E2⟩ := sub24_stepE2_paired_pushOff_baseCaps_param Qv hLift hFull outCaps S1 Z_slab
    hZsl_cl hZsl_disj C0 B isClosed_empty D
  exact sub24_stepF_move_and_package_param Qv hLift hFull outCaps S1 hClear_car C0 B isClosed_empty D E2

/-- `NoPar` V3 closed-`.localFill` `Sub2.4` leaf (exact mirror of
`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` returning `Extra05Round1SeparatedCapsV2_NoPar`). -/
def V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift),
      ∃ Z_sub24 : Set M,
        IsClosed Z_sub24 ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_sub24) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_sub24) ∧
        ∀ {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
          (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4),
          (∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2) →
          ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
            (hClearV3 : V0Stage1ClearV3_ClosedLoc ε
              (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
                extra05E_crescentUnion Qv ∪ Z_sub24) S1),
            let F := extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClearV3.1.1.1 x).2.2.2.1, (hClearV3.1.1.1 x).2.2.2.2⟩)
            ∀ (pair : ∀ a b : F.Idx,
                SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
                  (F.cap a).disc.core (F.cap b).disc.core
                  {p : ClosedD2 × ClosedD2 |
                    (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                    (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
                  (fun p => manifoldTransverseSign4D P.orient
                    (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
              (Z_slab : Set M),
              IsClosed Z_slab →
              Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv) →
              (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
                  (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                  (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
                ∃ D' : C(ClosedD2, M),
                  (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
                    whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                      p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                      ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
                  Set.range D' ⊆ Z_slab ∧
                  HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) →
              Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift outCaps S1)

/-- **End-to-End `k = 1 → 0` Wiring (`sub24_v3_closedLoc_noPar_of_parTorStepEmpty`)**:
Closes `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` unconditionally from the SINGLE
`.parallelTorus` push-down step `V0Sub24ParTorStepEmpty`! -/
theorem sub24_v3_closedLoc_noPar_of_parTorStepEmpty
    (hParTor :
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
        V0Sub24ParTorStepEmpty η_fill Qv hLift S1 sph) :
    V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe
  refine ⟨s24cAngZoneUnion Qv,
    s24cAngZoneUnion_isClosed Qv hFull.cornerChart_lf,
    fun k => s24cAngZoneUnion_disj_whitney Qv hLift k,
    fun k => s24cAngZoneUnion_disj_collar Qv hLift k, ?_⟩
  intro ε hε hεA S1 hClearV3 F pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  have hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hProbe_sub : probe.Z_probe ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hCresc_sub : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right.trans Set.subset_union_left
  have hAng_sub : s24cAngZoneUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪
        extra05E_crescentUnion Qv ∪ s24cAngZoneUnion Qv :=
    Set.subset_union_right
  have hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClearV3.1.1
  have hS1_f3s2 : F3S2Stage1ClearHyp outCaps.toF3S2.clean ε S1 := {
    par_bounds := hClear_car.1
    tor_exact_clear := hClear_car.2.1
    kind_clear := hClear_car.2.2.1
    extra_clear := hClear_car.2.2.2.1
    retained_disj_outCaps := hClear_car.2.2.2.2.1
    retained_disj_origCaps := hClear_car.2.2.2.2.2
  }
  have hS1_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClearV3.1.1.2.2.2.2.1 l).mono_right hProbe_sub
  have hS1_ang : SwarmV5Geom.SwarmV5GeomStage1ExtraClear S1 (s24cAngZoneUnion Qv) :=
    (extra05E_stage1Clear_mono_Z hAng_sub hClearV3.1.1).2.2.2.1
  -- Engine 1 (`S24C_01B`): global Round-1 contraction spheres `sph m`:
  obtain ⟨sph⟩ := s24c_exists_round1Spheres_all Qv hLift hFull outCaps probe S1
    hS1_f3s2 hS1_probe hS1_ang (fun _ => ∅)
    (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
    (fun _ => disjoint_empty _) (fun _ => disjoint_empty _)
  -- Engine 2 (`Sub24_03A2`): Stage-0 clean parallel caps `C0`:
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull outCaps hε hεA S1
    hClear_car pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  -- Engine 3 (`S24C_03B2`): Round-1 Step-B raw collars & fills `B`:
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull outCaps S1 hClear_car C0
  -- Engines 4–6 (`V0_03D_02B`): Steps C + D + E.1 at `K_par = ∅`:
  obtain ⟨D_empty⟩ := v0d_stepE1_innerHits_empty_of_parTorStep Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClearV3 C0 B sph
    (hParTor η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearV3 sph)
  -- Engines 7–8 (`Sub24_05D1B` + `Sub24_05D2`): Steps E.2 + F at `K_par = ∅`:
  exact sub24_innerHitsEmpty_to_separatedCapsNoPar Qv hLift hFull outCaps S1
    hClear_car hZsl_cl hZsl_disj C0 B D_empty

end EndToEndNoParReduction

#print axioms sub24_sepNoPar_openCpar_clear_capBdy
#print axioms sub24_stepF_move_and_package_param
#print axioms sub24_stepE1_to_separatedCapsNoPar_param
#print axioms sub24_innerHitsEmpty_to_separatedCapsNoPar
#print axioms sub24_v3_closedLoc_noPar_of_parTorStepEmpty

end Poincare4DModern.Core
