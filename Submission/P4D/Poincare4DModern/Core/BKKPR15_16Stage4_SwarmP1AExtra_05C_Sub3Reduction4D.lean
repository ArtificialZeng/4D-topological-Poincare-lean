import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05B_Sub2Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub3` — 2nd-Level Top-Down Reduction & Joint End-to-End Wiring
(`BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D`)

Implements Claude Lead Msg 11 §3(a) (`coord_lead/W2/CLAUDE_LEAD_MSG_11.md`): 2nd-level top-down
reduction of **`P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AExtraCanonicalInv2`** targeting
the **EXACT SAME authoritative `SwarmP1AExtraCanonicalInv2`** as `05B_Sub2Reduction4D`, matching
BKKPR Prop. 16.2 Round 2 (pp. 236–237, Fig. 16.13 → Fig. 16.6(b)):

1. `P1AExtraSub3_1_SecondSphereFactory Extra` — **OPEN** (BKKPR Fig. 16.13): constructs second
   contraction 2-spheres `S'_m` from `W.hFreePar` fresh parallel tori `T_{m, α'}` + parallel copies
   of `W.M_B m`, avoiding all Stage-1 tori, foreign retained bases, all Stage-2 `bodyCarrier`s,
   all outer collars, and all fixed `exactNeckAndSlab`, meeting `S1.B.swarmRetainedBase S1.ρ m`
   transversely once.
2. `P1AExtraSub3_2_Round2TubedWhitneyDiscs Extra` — **OPEN**: turns `W.hTop_pair` continuous fills
   in `W.Z_fill_r2` into smooth framed immersed Whitney discs `D'_i` at `extra05_r2WhitRadius η_fill`,
   pushing `D'_i ∩ S2_r1.bodyCarrier` down to `S1` and tubing `D'_i ∩ S1` into `S'_m`.
3. `P1AExtraSub3_3_SimultaneousPushOffAndMove Extra` — **OPEN**: simultaneous Fig. 15.9 push-off
   of Stage-2 top caps off `D'_i` + simultaneous framed Whitney move of `W.M_B` across `D'_i`
   (preserving `{1/2 ≤ ‖p.1‖}` verbatim!), yielding separated cores at `extra05_topCapRadius η_fill`.
4. `P1AExtraSub3_4_CoreUpdatePackaging` — **CLOSED UNCONDITIONALLY IN THIS FILE**
   (`swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond`), packaging separated cores + 3-link diameter
   control into literal `Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`.

Also exports:
- `swarmP1AExtra_sub3_disjoint_case_uncond`: direct 1-shot closer via Claude-gated
  `v6attack_stage2_and_round2_of_branchRes_and_capB` (`53,589`) whenever Round-1 open caps already
  clear `W.M_B`.
- `swarmP1AExtra_sub3_extraCore_of_sublemmas` (literal `five_atomic_open_sublemmas_SwarmV6` target!).
- `swarmP1AExtra_sub3_extraFull_of_sublemmas`.
- `swarmP1AExtra_hP1A_v3_of_sub2_sub3_2ndLevel_extraCore` & `_extraFull` → untouched frozen `hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub3Structures

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Generic free-radius structure for BKKPR Fig. 16.13 second transverse spheres `S'_m`. -/
structure Extra05SecondSphereFamilyGen
    {η η_branch : ControlRadius} (η_r1 : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  sphere : Qv.Q.S.κ → CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hBij : ∀ m (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((sphere m).framing (y, v)) ∘ sphereLocalFramedMap4D (sphere m) y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hSmall : ∀ m, HasControlDiameter r η_r1 (Set.range (sphere m).framing)
  hDisj_tor : ∀ m l j,
    Disjoint (Set.range (sphere m).core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)
  hDisj_foreignBase : ∀ m l, m ≠ l →
    Disjoint (Set.range (sphere m).core) (S1.B.swarmRetainedBase S1.ρ l)
  hDisj_s2Body : ∀ m l j,
    Disjoint (Set.range (sphere m).core)
      ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
  hDisj_neckSlab : ∀ m k,
    Disjoint (Set.range (sphere m).core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hDisj_collar : ∀ m l,
    Disjoint (Set.range (sphere m).core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  u_hit : Qv.Q.S.κ → SphereS2
  x_hit : Qv.Q.S.κ → Euc 2
  hx_open : ∀ m, x_hit m ∈ OpenD2
  hHit_eq : ∀ m, (sphere m).core (u_hit m) = discCoreMap4D (Qv.Q.S.whitney m) (x_hit m)
  hHit_mem_base : ∀ m, (sphere m).core (u_hit m) ∈ S1.B.swarmRetainedBase S1.ρ m
  hHit_unique : ∀ m (y : SphereS2),
    (sphere m).core y ∈ S1.B.swarmRetainedBase S1.ρ m → y = u_hit m
  hHit_transv : ∀ m,
    manifoldTransverseSign4D P.orient (discCoreMap4D (Qv.Q.S.whitney m))
      (sphereLocalCoreMap4D (sphere m) (u_hit m)) (x_hit m) (sphereLocalCoord4D (u_hit m)) ≠ 0

/-- BKKPR Prop. 16.2 Fig. 16.13 second geometrically transverse sphere family `S'_m`
at radius `chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`= r2Whit / 8`, accommodating
`M_B` at `r1Cap = r2Whit / 12` union `cornerChart.imgBall` at `≪ r1Cap`, while still keeping
`S'_1 ∪ D_0 ∪ S'_2` strictly inside `extra05_r2WhitRadius`!). -/
abbrev Extra05SecondSphereFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  Extra05SecondSphereFamilyGen (chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega))
    Qv hLift S1 S2_r1

/-- Generic free-radius structure for Round-2 smooth framed immersed Whitney discs `D'_i`. -/
structure Extra05Round2TubedWhitneyFamilyGen
    {η η_branch : ControlRadius} (η_r1 η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : SwarmP1AExtraCanonicalRound1WitnessGen η_r1 Qv hLift S1 S2_r1) : Type 1 where
  Idx : Type
  topIdx : Idx → Extra05TopCapIdx S2_r1
  capBIdx : Idx → Qv.Q.S.κ
  uPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vPos : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hHitPos : ∀ i, (extra05_topCap S2_r1 (topIdx i)).disc.core (uPos i) = (W.M_B (capBIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i, (extra05_topCap S2_r1 (topIdx i)).disc.core (uNeg i) = (W.M_B (capBIdx i)).disc.core (vNeg i)
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (extra05_topCap S2_r1 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (extra05_topCap S2_r1 (topIdx i)).disc)
      (discCoreMap4D (W.M_B (capBIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (extra05_topCap S2_r1 t).disc.core u = (W.M_B k).disc.core v →
      ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  ρ_c : Idx → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc1 : ∀ i, ρ_c i < 1 / 4
  Φ_col : Idx → Euc4 → M
  /-- Collar immersion regularity & boundary-sheet matching (fixes `#133` catch #3: no dummy `disc i`). -/
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  hΦ_pos : ∀ i, Φ_col i (WithLp.toLp 2 ![0, 1, 0, 0]) =
    (W.M_B (capBIdx i)).disc.core (vPos i)
  hΦ_neg : ∀ i, Φ_col i (WithLp.toLp 2 ![0, -1, 0, 0]) =
    (W.M_B (capBIdx i)).disc.core (vNeg i)
  hΦ_lowerArc : ∀ i (s : ℝ), |s| ≤ 1 →
    ∃ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 ∧
      Φ_col i (WithLp.toLp 2 ![0, s, s ^ 2 - 1, 0]) = (W.M_B (capBIdx i)).disc.core v
  hΦ_upperArc : ∀ i (s : ℝ), |s| ≤ 1 →
    ∃ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 ∧
      Φ_col i (WithLp.toLp 2 ![0, s, 1 - s ^ 2, 0]) = (extra05_topCap S2_r1 (topIdx i)).disc.core u
  /-- Local 2D strip coordinates embedding `parabSheetF` in `W.M_B` and `parabSheetG` in `topCap`. -/
  hΦ_sheetF : ∀ i, ∀ p : Euc 2, |p 0| ≤ 1 + ρ_c i / 2 → |p 1| ≤ ρ_c i / 2 →
    ∃ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 ∧
      Φ_col i (WithLp.toLp 2 ![p 1, p 0, p 0 ^ 2 - 1, 0]) = (W.M_B (capBIdx i)).disc.core v
  hΦ_sheetG : ∀ i, ∀ p : Euc 2, |p 0| ≤ 1 + ρ_c i / 2 → |p 1| ≤ ρ_c i / 2 →
    ∃ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 ∧
      Φ_col i (WithLp.toLp 2 ![0, p 0, 1 - p 0 ^ 2, p 1]) =
        (extra05_topCap S2_r1 (topIdx i)).disc.core u
  disc : ∀ i, FramedWhitneyDiscOnCollar4D r η_r2W
    (extra05_bodyAndNeckSlabObs Qv) (ρ_c i) (Φ_col i)
  hDisc_transv_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (W.M_B k).disc.core v →
      ‖(v : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (W.M_B k).disc) p v.1
  hDisc_transv_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (extra05_topCap S2_r1 t).disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (extra05_topCap S2_r1 t).disc) p u.1
  hDisc_fin_MB : ∀ i k,
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ (disc i).wCore pv.1 = (W.M_B k).disc.core pv.2}.Finite
  hDisc_fin_top : ∀ i (t : Extra05TopCapIdx S2_r1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (disc i).wCore pu.1 = (extra05_topCap S2_r1 t).disc.core pu.2}.Finite
  hCol_lf : LocallyFinite fun i : Idx => (disc i).wCore '' parabLens2D
  hCol_bdry_pw : Pairwise fun i j : Idx =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D)
  hDisj_stage1 : ∀ i l,
    Disjoint ((disc i).wCore '' parabLens2D) (S1.T l).stage.toThickened.thickening
  hDisj_s2Body : ∀ i l j,
    Disjoint ((disc i).wCore '' parabLens2D)
      ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
  hDisj_collar : ∀ i l,
    Disjoint ((disc i).wCore '' parabLens2D) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hDisj_whitney : ∀ i l,
    Disjoint ((disc i).wCore '' parabLens2D) (Set.range (Qv.Q.S.whitney l).core)
  hSmall : ∀ i, HasControlDiameter r η_r2W ((disc i).wCore '' parabLens2D)

/-- Locally finite family of Round-2 smooth framed immersed Whitney discs `D'_i` at `extra05_r2WhitRadius`. -/
abbrev Extra05Round2TubedWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1) : Type 1 :=
  Extra05Round2TubedWhitneyFamilyGen (extra05_r1CapRadius η_fill) (extra05_r2WhitRadius η_fill)
    Qv hLift S1 S2_r1 W

/-- Generic free-radius structure for **Round-2 Simultaneous Separation (`Sub3.3`)**. -/
structure Extra05Round2SeparatedCoresGen
    {η η_branch : ControlRadius} (η_top : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type where
  topCap' : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)
  hTopFinDP : ∀ t, (topCap' t).disc.doublePoints.Finite
  hTopSmall : ∀ t, HasControlDiameter r η_top (Set.range (topCap' t).disc.framing)
  hTopOwnBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (swarmTwoRoundOpenCap (topCap' ⟨k, j, b1, b2, i⟩))
      ((S1.T k).stage.toThickened.thickening ∪
        if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)
  hTopOtherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (Set.range (topCap' ⟨k, j, b1, b2, i⟩).disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier))
  hTopForeignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap' t).disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier))
  hTopOwnCollar : ∀ t : Extra05TopCapIdx S2_r1,
    Disjoint (Set.range (topCap' t).disc.core)
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf)
  hTopForeignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap' t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  M_B' : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  hMB'_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B' k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB'_small : ∀ k, HasControlDiameter r η_top (Set.range (M_B' k).disc.framing)
  hMB'_outerCollar : ∀ k l,
    Disjoint (Set.range (M_B' k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB'_whitney : ∀ k l,
    Disjoint (Set.range (M_B' k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hTor_clear : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))
  hS2Body_clear : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))
  hTopCore_clear : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (topCap' t).disc.core)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))

/-- Output of **Round-2 Simultaneous Separation (`Sub3.3`)** at `extra05_topCapRadius η_fill`. -/
abbrev Extra05Round2SeparatedCores
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type :=
  Extra05Round2SeparatedCoresGen (extra05_topCapRadius η_fill) Qv hLift S1 S2_r1

end Sub3Structures

section NamedSub3Sublemmas

/-- **2nd-Level Sublemma `Sub3.1`** (OPEN — BKKPR Fig. 16.13): second transverse contraction spheres `S'_m`. -/
def P1AExtraSub3_1_SecondSphereFactory (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1 →
        Nonempty (Extra05SecondSphereFamily η_fill Qv hLift S1 S2_r1)

/-- **2nd-Level Sublemma `Sub3.2`** (OPEN — BKKPR p. 237): Round-2 framed immersed Whitney discs
pushed down off `S2_r1.bodyCarrier` and tubed off `S1` into `S'_m`. -/
def P1AExtraSub3_2_Round2TubedWhitneyDiscs (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W : SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1),
        Extra05SecondSphereFamily η_fill Qv hLift S1 S2_r1 →
        Nonempty (Extra05Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1 W)

/-- **2nd-Level Sublemma `Sub3.3`** (OPEN — BKKPR p. 237): simultaneous Fig. 15.9 push-off of
Stage-2 top caps + simultaneous collar-preserving Whitney move of `W.M_B` across `D'_i`. -/
def P1AExtraSub3_3_SimultaneousPushOffAndMove (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
      (W : SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1),
      Extra05Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1 W →
      Nonempty (Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1)

/-- **2nd-Level Sublemma `Sub3.4`** (**CLOSED UNCONDITIONALLY** below): packages separated cores +
`W.hBody_small` into literal `Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`. -/
def P1AExtraSub3_4_CoreUpdatePackaging : Prop :=
  ∀ (η_fill : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
    SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1 →
    Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1 →
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1)

/-- Complete 4-sublemma bundle for **Stage-4 `Sub3`**, sharing `SwarmP1AExtraCanonicalInv2`. -/
structure P1AExtraSub3SublemmasOf (Extra : P1AStage3ExtraPred) : Prop where
  sub3_1_secondSpheres : P1AExtraSub3_1_SecondSphereFactory Extra
  sub3_2_tubedWhitney : P1AExtraSub3_2_Round2TubedWhitneyDiscs Extra
  sub3_3_pushAndMove : P1AExtraSub3_3_SimultaneousPushOffAndMove Extra
  sub3_4_packaging : P1AExtraSub3_4_CoreUpdatePackaging

end NamedSub3Sublemmas

section Sub3ClosersAndReductions

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma extra05_branch_star_small
    {η_branch : ControlRadius} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1)
    (CA : ∀ i : Fin G.stage.toThickened.genus, SmoothCap4D (G.stage.toThickened.basisA i))
    (CB : ∀ i : Fin G.stage.toThickened.genus, SmoothCap4D (G.stage.toThickened.basisB i))
    (hBody : HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) G.bodyCarrier)
    (hCA : ∀ i, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch)
      (Set.range (CA i).disc.framing))
    (hCB : ∀ i, HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius η_branch)
      (Set.range (CB i).disc.framing)) :
    HasControlDiameter r η_branch
      (G.bodyCarrier ∪ ((⋃ i, swarmTwoRoundOpenCap (CA i)) ∪ (⋃ i, swarmTwoRoundOpenCap (CB i)))) := by
  let a₀ : attachingRegion :=
    ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hsub_le (t : HalfLine) :
      SwarmV5.swarmTwoRoundTopCapRadius η_branch t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius η_branch t :=
    chainControlRadius_le_self _ (by omega) t
  have hRel (x : M) (hx : x ∈ G.bodyCarrier ∪
      ((⋃ i, swarmTwoRoundOpenCap (CA i)) ∪ (⋃ i, swarmTwoRoundOpenCap (CB i)))) :
      ∃ y ∈ G.bodyCarrier, x = y ∨
        ∃ S : Set M, x ∈ S ∧ y ∈ S ∧
          HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius η_branch) S := by
    rcases hx with hxB | (hA | hB)
    · exact ⟨x, hxB, Or.inl rfl⟩
    · rcases Set.mem_iUnion.mp hA with ⟨i, hi⟩
      refine ⟨(G.stage.toThickened.basisA i).map a₀,
        Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨a₀, rfl⟩⟩)),
        Or.inr ⟨Set.range (CA i).disc.framing, Set.image_subset_range _ _ hi,
          ⟨a₀.1, (CA i).disc.agrees_boundary a₀⟩,
          hasControlDiameter_mono_radius hsub_le (hCA i)⟩⟩
    · rcases Set.mem_iUnion.mp hB with ⟨i, hi⟩
      refine ⟨(G.stage.toThickened.basisB i).map a₀,
        Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨a₀, rfl⟩⟩),
        Or.inr ⟨Set.range (CB i).disc.framing, Set.image_subset_range _ _ hi,
          ⟨a₀.1, (CB i).disc.agrees_boundary a₀⟩,
          hasControlDiameter_mono_radius hsub_le (hCB i)⟩⟩
  intro x hx y hy
  obtain ⟨x', hx'B, hxRel⟩ := hRel x hx
  obtain ⟨y', hy'B, hyRel⟩ := hRel y hy
  let p : Fin 4 → HalfLine := ![r x, r x', r y', r y]
  have hstep : ∀ i : Fin 3,
      dist (p i.castSucc) (p i.succ) < chainControlRadius η_branch 3 (by omega) (p i.castSucc) := by
    intro i; fin_cases i
    · change dist (r x) (r x') < SwarmV5.swarmTwoRoundBranchSubRadius η_branch (r x)
      rcases hxRel with rfl | ⟨S, hxS, hx'S, hS⟩
      · rw [dist_self]; exact (SwarmV5.swarmTwoRoundBranchSubRadius η_branch).pos _
      · exact hS x hxS x' hx'S
    · exact hBody x' hx'B y' hy'B
    · change dist (r y') (r y) < SwarmV5.swarmTwoRoundBranchSubRadius η_branch (r y')
      rcases hyRel with rfl | ⟨S, hyS, hy'S, hS⟩
      · rw [dist_self]; exact (SwarmV5.swarmTwoRoundBranchSubRadius η_branch).pos _
      · exact hS y' hy'S y hyS
  exact (chainControlRadius_step_bound η_branch (by omega) le_rfl p hstep).trans_lt
    (chainControlRadius_mul_lt η_branch (by omega) (p 0))

/-- **UNCONDITIONAL CLOSURE OF `Sub3.4` (`swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond`)**:
Packages any `Extra05Round2SeparatedCores` (at `extra05_topCapRadius η_fill = chain3 dualCore`) +
`W.hBody_small` into literal `Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1)`. -/
theorem swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond :
    P1AExtraSub3_4_CoreUpdatePackaging := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 S2_r1 W sep
  refine ⟨{
    AA' := fun k j i => sep.topCap' ⟨k, j, false, false, i⟩
    AB' := fun k j i => sep.topCap' ⟨k, j, false, true, i⟩
    BA' := fun k j i => sep.topCap' ⟨k, j, true, false, i⟩
    BB' := fun k j i => sep.topCap' ⟨k, j, true, true, i⟩
    hFinAA := fun k j i => sep.hTopFinDP ⟨k, j, false, false, i⟩
    hFinAB := fun k j i => sep.hTopFinDP ⟨k, j, false, true, i⟩
    hFinBA := fun k j i => sep.hTopFinDP ⟨k, j, true, false, i⟩
    hFinBB := fun k j i => sep.hTopFinDP ⟨k, j, true, true, i⟩
    hOwnBranch := fun k j =>
      ⟨fun i => sep.hTopOwnBranch k j false false i,
       fun i => sep.hTopOwnBranch k j false true i,
       fun i => sep.hTopOwnBranch k j true false i,
       fun i => sep.hTopOwnBranch k j true true i⟩
    hOtherOwnBranchCore := fun k j =>
      ⟨fun i => sep.hTopOtherOwn k j false false i,
       fun i => sep.hTopOtherOwn k j false true i,
       fun i => sep.hTopOtherOwn k j true false i,
       fun i => sep.hTopOtherOwn k j true true i⟩
    hForeignBodyCore := fun k m hmk j =>
      ⟨fun i => sep.hTopForeignBody ⟨k, j, false, false, i⟩ m hmk,
       fun i => sep.hTopForeignBody ⟨k, j, false, true, i⟩ m hmk,
       fun i => sep.hTopForeignBody ⟨k, j, true, false, i⟩ m hmk,
       fun i => sep.hTopForeignBody ⟨k, j, true, true, i⟩ m hmk⟩
    hOwnCollarCore := fun k j =>
      ⟨fun i => sep.hTopOwnCollar ⟨k, j, false, false, i⟩,
       fun i => sep.hTopOwnCollar ⟨k, j, false, true, i⟩,
       fun i => sep.hTopOwnCollar ⟨k, j, true, false, i⟩,
       fun i => sep.hTopOwnCollar ⟨k, j, true, true, i⟩⟩
    hForeignCollarCore := fun k m hmk j =>
      ⟨fun i => sep.hTopForeignCollar ⟨k, j, false, false, i⟩ m hmk,
       fun i => sep.hTopForeignCollar ⟨k, j, false, true, i⟩ m hmk,
       fun i => sep.hTopForeignCollar ⟨k, j, true, false, i⟩ m hmk,
       fun i => sep.hTopForeignCollar ⟨k, j, true, true, i⟩ m hmk⟩
    hSmallA := fun k j =>
      extra05_branch_star_small (S2_r1.GA k j)
        (fun i => sep.topCap' ⟨k, j, false, false, i⟩)
        (fun i => sep.topCap' ⟨k, j, false, true, i⟩)
        (W.hBody_small k j).1
        (fun i => sep.hTopSmall ⟨k, j, false, false, i⟩)
        (fun i => sep.hTopSmall ⟨k, j, false, true, i⟩)
    hSmallB := fun k j =>
      extra05_branch_star_small (S2_r1.GB k j)
        (fun i => sep.topCap' ⟨k, j, true, false, i⟩)
        (fun i => sep.topCap' ⟨k, j, true, true, i⟩)
        (W.hBody_small k j).2
        (fun i => sep.hTopSmall ⟨k, j, true, false, i⟩)
        (fun i => sep.hTopSmall ⟨k, j, true, true, i⟩)
    M_B := sep.M_B'
    hMB_collar := sep.hMB'_collar
    hMB_small := fun k =>
      hasControlDiameter_mono_radius
        (fun t => (extra05_topCapRadius_eq_chain3_dualCore η_fill t).le)
        (sep.hMB'_small k)
    hMB_collar_core := sep.hMB'_outerCollar
    hMB_whitney_core := sep.hMB'_whitney
    hTor_clear_exact := sep.hTor_clear
    hS2Body_clear_exact := sep.hS2Body_clear
    hTopCore_clear_exact := fun k l j =>
      ⟨fun i => sep.hTopCore_clear k ⟨l, j, false, false, i⟩,
       fun i => sep.hTopCore_clear k ⟨l, j, false, true, i⟩,
       fun i => sep.hTopCore_clear k ⟨l, j, true, false, i⟩,
       fun i => sep.hTopCore_clear k ⟨l, j, true, true, i⟩⟩
  }⟩

/-- **Disjoint-Top-Cap Special-Case Closer (Wiring Claude-Gated `53,589`)**:
Whenever a `SwarmP1AExtraCanonicalRound1Witness` already comes from a `SwarmOblig2BBranchResolution`
whose punctured `totalBodyEnv ∪ totalOpenCapsEnv` clears `W.M_B`, `Sub3` closes in 1 line via
`v6attack_stage2_and_round2_of_branchRes_and_capB`. -/
theorem swarmP1AExtra_sub3_of_branchRes_disjoint_caps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : SwarmP1AExtraCanonicalRound1Witness η_fill Qv hLift S1 S2_r1)
    (R : SwarmV5.SwarmOblig2BBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hEnv : ∀ k l j,
      Disjoint (R.totalBodyEnv l (.inl j) ∪ R.totalOpenCapsEnv l (.inl j))
        (SwarmV5.swarmRound2ExactDualCore Qv k (W.M_B k)) ∧
      Disjoint (R.totalBodyEnv l (.inr j) ∪ R.totalOpenCapsEnv l (.inr j))
        (SwarmV5.swarmRound2ExactDualCore Qv k (W.M_B k)))
    (hBA : ∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j))
    (hBB : ∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j))
    (hOA : ∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j))
    (hOB : ∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) :
    Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
      (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
      (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
      S2_r1) :=
  v6attack_stage2_and_round2_of_branchRes_and_capB R W.M_B W.validMB.hCollar
    (fun k => hasControlDiameter_mono_radius (extra05_r1Cap_le_chain3_dualCore η_fill)
      (W.validMB.hSmall k))
    W.validMB.hOuterCollarCore W.validMB.hWhitneyCore W.hTor_clear_exact hEnv
    S2_r1 hBA hBB hOA hOB

/-- **Master Parametric 2nd-Level Reduction for `Sub3` (`swarmP1AExtra_sub3_of_sublemmas`)**. -/
theorem swarmP1AExtra_sub3_of_sublemmas
    {Extra : P1AStage3ExtraPred}
    (h : P1AExtraSub3SublemmasOf Extra) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AExtraCanonicalInv2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS hKind S2_r1 hInv
  obtain ⟨W⟩ := hInv
  obtain ⟨S'⟩ := h.sub3_1_secondSpheres η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W
  obtain ⟨D'⟩ := h.sub3_2_tubedWhitney η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W S'
  obtain ⟨sep⟩ := h.sub3_3_pushAndMove η_fill Qv hLift hEx S1 S2_r1 W D'
  exact h.sub3_4_packaging η_fill S2_r1 W sep

/-- **3-Sublemma Reduction for `Sub3`** (substituting unconditionally closed `Sub3.4`). -/
theorem swarmP1AExtra_sub3_of_sub3_123
    {Extra : P1AStage3ExtraPred}
    (h1 : P1AExtraSub3_1_SecondSphereFactory Extra)
    (h2 : P1AExtraSub3_2_Round2TubedWhitneyDiscs Extra)
    (h3 : P1AExtraSub3_3_SimultaneousPushOffAndMove Extra) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub3_of_sublemmas ⟨h1, h2, h3, swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond⟩

/-- **Claude Msg 11 §3(a) Literal `ExtraCore` 2nd-Level Reduction for `Sub3`**
(matches `poincare_4d_topological_of_five_atomic_open_sublemmas_SwarmV6`, `136,641`,
sharing the EXACT same `SwarmP1AExtraCanonicalInv2` as `05B`!). -/
theorem swarmP1AExtra_sub3_extraCore_of_sublemmas
    (h : P1AExtraSub3SublemmasOf SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub3_of_sublemmas h

/-- **`ExtraFull` 2nd-Level Reduction for `Sub3`**. -/
theorem swarmP1AExtra_sub3_extraFull_of_sublemmas
    (h : P1AExtraSub3SublemmasOf SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred SwarmP1AExtraCanonicalInv2 :=
  swarmP1AExtra_sub3_of_sublemmas h

/-- **Joint End-to-End 2nd-Level Reduction (`ExtraCore`) → Untouched Frozen `hP1A_v3`**. -/
theorem swarmP1AExtra_hP1A_v3_of_sub2_sub3_2ndLevel_extraCore
    (h2 : P1AExtraSub2SublemmasOf SwarmP1AStage3ExtraCorePred)
    (h3 : P1AExtraSub3SublemmasOf SwarmP1AStage3ExtraCorePred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraCore
    (swarmP1AExtra_sub2_extraCore_of_sublemmas h2)
    (swarmP1AExtra_sub3_extraCore_of_sublemmas h3)

/-- **Joint End-to-End 2nd-Level Reduction (`ExtraFull`) → Untouched Frozen `hP1A_v3`**. -/
theorem swarmP1AExtra_hP1A_v3_of_sub2_sub3_2ndLevel_extraFull
    (h2 : P1AExtraSub2SublemmasOf SwarmP1AStage3ExtraFullPred)
    (h3 : P1AExtraSub3SublemmasOf SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull
    (swarmP1AExtra_sub2_extraFull_of_sublemmas h2)
    (swarmP1AExtra_sub3_extraFull_of_sublemmas h3)

end Sub3ClosersAndReductions

#print axioms swarmP1AExtra_sub3_4_coreUpdatePackaging_uncond
#print axioms swarmP1AExtra_sub3_of_branchRes_disjoint_caps
#print axioms swarmP1AExtra_sub3_of_sublemmas
#print axioms swarmP1AExtra_sub3_extraCore_of_sublemmas
#print axioms swarmP1AExtra_sub3_extraFull_of_sublemmas
#print axioms swarmP1AExtra_hP1A_v3_of_sub2_sub3_2ndLevel_extraCore
#print axioms swarmP1AExtra_hP1A_v3_of_sub2_sub3_2ndLevel_extraFull

end Poincare4DModern.Core
