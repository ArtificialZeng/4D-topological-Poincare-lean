import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C4A_Sub33ParametricEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01C_Sub31V2Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.3` — Module BdyV2_02: Obstruction-12-Free `Sub3.3` (`hDisc_fin_whitney`) & Direct `F3-Sub3` Reduction
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_02_Sub33FinWhitney4D`)

Resolves **Obstruction 12 (`D_punct ∪ T_core` vs `S'_m`)** documented in `S32C_01`
(`s32c_puncturedDisc_enters_torus4DInt` & `s32c_secondSphere_disj_puncturedDisc`):

- Any meridian cap around `T_punct(l, j)` using `S'_l` cleanly avoids `s32cStage1Obstacle`
  (including all Stage-1 thickenings, Stage-2 bodies, outer collars, and retained Whitney bases
  `S1.B.swarmRetainedBase S1.ρ l`), while homologically necessarily crossing the deleted puncture
  interior `D_punct°(l, j) ⊆ Set.range (Qv.Q.S.whitney l).core` in finitely many transverse points.
- In `Sub3.3` (`03C2B2` + `03C3B`), global `hDisj_whitney` on all of `parabLens2D` is NEVER needed:
  Step 1 (`v6attack_depth1_push_lf_capB_collar_slope`) only requires that
  `{p ∈ parabLens2D | p 1 < 1 - p 0 ^ 2 ∧ ∃ l, (disc i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}`
  is **finite** (added directly into `Z_W i`, automatically disjoint from `M_B0` hits by
  `hMB0_whitney`!), so every pushed `M_B' k` STILL satisfies literal `hMB'_whitney` globally!
  And Step 2 (`v6attack_cancel_cap_patch_seq`) only checks `L_shared` (which does not contain
  deleted puncture interiors `D_punct°(l, j)`).

Exports:
1. **`BdyV2Round2TubedWhitneyFamily`** & **`BdyV2Sub32FinWhitney`**: Obstruction-12-free
   intermediate interface replacing global `hDisj_whitney` with finite preimage `hDisc_fin_whitney`.
2. **`bdyV2_sub33_round2SeparatedCores_finWhitney`**: unconditionally closes `Sub3.3`
   (`Nonempty (Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1)`) against
   `BdyV2Round2TubedWhitneyFamily`.
3. **`bdyV2_sub3_extraCore_of_finWhitneySub32`** & **`bdyV2_sub3_extraFull_of_finWhitneySub32`**:
   combines compiled `V0_01C` (`Sub3.1` CLOSED) + `bdyV2_sub33_round2SeparatedCores_finWhitney`
   (`Sub3.3` CLOSED) + compiled `V0_01B` (`Sub3.4` CLOSED) to directly close the literal
   `Frontier_Swarm_V9` atomic assumption
   `P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section BdyV2Interface

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Obstruction-12-free Round-2 tubed Whitney family: identical to `V0Round2TubedWhitneyFamilyGen`
except replacing global `hDisj_whitney` with the finite-preimage condition `hDisc_fin_whitney`
(since retained bases are already in `hDisj_stage1`, and transverse crossings with deleted
puncture interiors `D_punct°(l, j)` are finite and avoided by guiding slopes in `03C2B2`!). -/
structure BdyV2Round2TubedWhitneyFamilyGen
    {η η_branch : ControlRadius} (η_r1 η_r2W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) : Type 1 where
  M_B0 : ∀ k : Qv.Q.S.κ,
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k))
  hMB0_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B0 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing)
  hMB0_outerCollar : ∀ k l,
    Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB0_whitney : ∀ k l,
    Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.whitney l).core)
  hMB0_tor : ∀ k l j,
    Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k))
  hMB0_s2Body : ∀ k l j,
    Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k)) ∧
    Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k))
  topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t)
  hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite
  hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)
  hTop0_ownBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩))
      ((S1.T k).stage.toThickened.thickening ∪
        if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier)
  hTop0_otherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
    (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
    Disjoint (Set.range (topCap0 ⟨k, j, b1, b2, i⟩).disc.core)
      (if b1 then
        (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
      else
        (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier))
  hTop0_foreignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core)
      ((S1.T m).stage.toThickened.thickening ∪
        (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier))
  hTop0_ownCollar : ∀ t : Extra05TopCapIdx S2_r1,
    Disjoint (Set.range (topCap0 t).disc.core)
      ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf)
  hTop0_foreignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
    Disjoint (Set.range (topCap0 t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap)
  hTop0_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
    Disjoint (Set.range (topCap0 t).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  Idx : Type
  topIdx : Idx → Extra05TopCapIdx S2_r1
  capBIdx : Idx → Qv.Q.S.κ
  uPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vPos : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hHitPos : ∀ i, (topCap0 (topIdx i)).disc.core (uPos i) = (M_B0 (capBIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i, (topCap0 (topIdx i)).disc.core (uNeg i) = (M_B0 (capBIdx i)).disc.core (vNeg i)
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (topCap0 (topIdx i)).disc)
      (discCoreMap4D (M_B0 (capBIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (topCap0 (topIdx i)).disc)
      (discCoreMap4D (M_B0 (capBIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
    (topCap0 t).disc.core u = (M_B0 k).disc.core v →
      ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  ρ_c : Idx → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc1 : ∀ i, ρ_c i < 1 / 4
  Φ_col : Idx → Euc4 → M
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  φ_F : Idx → (Euc 2 ≃ₜ Euc 2)
  φ_G : Idx → (Euc 2 ≃ₜ Euc 2)
  hφF_cd : ∀ i, ContDiff ℝ ∞ (φ_F i)
  hφF_inv : ∀ i, ContDiff ℝ ∞ (φ_F i).symm
  hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)
  hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm
  δ_strip : Idx → ℝ
  hδs0 : ∀ i, 0 < δ_strip i
  hδs_lt : ∀ i, δ_strip i < ρ_c i / 4
  hφF_pts : ∀ i,
    φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
    φ_F i (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1
  hφG_pts : ∀ i,
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1
  hφF_ball : ∀ i,
    φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hφG_ball : ∀ i,
    φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))
  hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (M_B0 k).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (topCap0 (topIdx i)).disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
      u.1 = φ_G i (WithLp.toLp 2 ![t, s])
  disc : ∀ i, FramedWhitneyDiscOnCollar4D r η_r2W
    (v0Stage4Obs_noCapBdy Qv) (ρ_c i) (Φ_col i)
  hDisc_open_slope_off_capBdy : ∀ (i : Idx) (k : Qv.Q.S.κ) (p_q : Euc 2) (v : ClosedD2),
    p_q ∈ parabLensInt2D → (disc i).wCore p_q = (M_B0 k).disc.core v →
    ∃ c : ℝ, |p_q 0 + c| < 1 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (disc i).wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map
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
  /-- Obstruction-12-free finite preimage replacement for global `hDisj_whitney`. -/
  hDisc_fin_whitney : ∀ i l,
    {p ∈ parabLens2D | p 1 < 1 - p 0 ^ 2 ∧
      (disc i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite
  hSmall : ∀ i, HasControlDiameter r η_r2W ((disc i).wCore '' parabLens2D)
  hDisc_fin_MB : ∀ i k,
    {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ (disc i).wCore pv.1 = (M_B0 k).disc.core pv.2}.Finite
  hDisc_fin_top : ∀ i (t : Extra05TopCapIdx S2_r1),
    {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧
      (disc i).wCore pu.1 = (topCap0 t).disc.core pu.2}.Finite
  hDisc_fin_cross : ∀ i j, i ≠ j →
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (disc i).wCore pq.1 = (disc j).wCore pq.2}.Finite
  hDisc_cross_int : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (disc i).wCore p = (disc j).wCore q → p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D
  hDisc_transv_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v →
      ‖(v : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (M_B0 k).disc) p v.1
  hDisc_transv_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (topCap0 t).disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (topCap0 t).disc) p u.1
  hDisc_transv_cross : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    IsManifoldTransverseAt 4 (disc i).wCore (disc j).wCore p q
  hDisc_MB_no_dp_W : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v →
      ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p
  hDisc_MB_no_dp_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v →
      ∀ v' : ClosedD2, (M_B0 k).disc.core v' = (disc i).wCore p → v' = v
  hDisc_MB_no_cross : ∀ i j, i ≠ j → ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v → (disc i).wCore p ∉ (disc j).wCore '' parabLens2D
  hDisc_MB_no_top : ∀ i k (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (M_B0 k).disc.core v → (disc i).wCore p ∉ Set.range (topCap0 t).disc.core
  hDisc_int_disj_Fstrip : ∀ i j, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ,
    |s| ≤ 1 + δ_strip j → |t| ≤ δ_strip j →
    (disc i).wCore p ≠ Φ_col j (parabSheetF (WithLp.toLp 2 ![s, t]))
  hDisc_int_disj_Garc_self : ∀ i, ∀ p ∈ parabLensInt2D, ∀ s : ℝ,
    |s| ≤ 1 + δ_strip i →
    (disc i).wCore p ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))
  hDisc_int_disj_Gstrip_ne : ∀ i j, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ,
    |s| ≤ 1 + δ_strip j → |t| ≤ δ_strip j →
    (disc i).wCore p ≠ Φ_col j (parabSheetG (WithLp.toLp 2 ![t, s]))
  hDisc_top_no_dp_W : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (topCap0 t).disc.core u →
      ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p
  hDisc_top_no_dp_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
    (disc i).wCore p = (topCap0 t).disc.core u →
      ∀ u' : ClosedD2, (topCap0 t).disc.core u' = (disc i).wCore p → u' = u
  hDisc_top_no_cross : ∀ i j, i ≠ j → ∀ (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2),
    p ∈ parabLensInt2D → (disc i).wCore p = (topCap0 t).disc.core u →
    (disc i).wCore p ∉ (disc j).wCore '' parabLens2D
  hDisc_cross_uniq : ∀ i, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂,
    j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
    (disc i).wCore p = (disc j₁).wCore q₁ → (disc i).wCore p = (disc j₂).wCore q₂ →
    j₁ = j₂ ∧ q₁ = q₂
  hDisc_cross_no_dp : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (disc i).wCore p = (disc j).wCore q →
      ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p
  hDisc_cross_no_top : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
    (disc i).wCore p = (disc j).wCore q → ∀ t, (disc i).wCore p ∉ Set.range (topCap0 t).disc.core

/-- Canonical-radius alias for `BdyV2Round2TubedWhitneyFamilyGen`. -/
abbrev BdyV2Round2TubedWhitneyFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)) : Type 1 :=
  BdyV2Round2TubedWhitneyFamilyGen (extra05_r1CapRadius η_fill) (extra05_r2WhitRadius η_fill)
    Qv hLift S1 S2_r1

/-- Obstruction-12-free `Sub3.2` target proposition against `V0CanonicalInv2V2`. -/
def BdyV2Sub32FinWhitney (Extra : P1AStage3ExtraPred) : Prop :=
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
        (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1),
        V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B →
        Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)

end BdyV2Interface

/-! ## Section 2: Unconditional Obstruction-12-Free `Sub3.3` Engine -/

section Sub33FinWhitney

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private def bdyV2_shrink_rtop_whitney
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (δ : ℝ) (hδ0 : 0 < δ) :
    FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col where
  m := W.m
  ε := W.ε
  lam_box := W.lam_box
  r_W := W.r_W
  r_top := min W.r_top δ
  hε_pos := W.hε_pos
  hε_le := W.hε_le
  hlam_pos := W.hlam_pos
  hlam_lt := W.hlam_lt
  hrW_pos := W.hrW_pos
  hrW_lt := W.hrW_lt
  hrtop_pos := lt_min W.hrtop_pos hδ0
  hrtop_le := (min_le_left _ _).trans W.hrtop_le
  hrtop_lt := lt_of_le_of_lt (min_le_left _ _) W.hrtop_lt
  Ψ_W := W.Ψ_W
  contMDiffOn_Ψ := W.contMDiffOn_Ψ
  bij_fderiv_Ψ := W.bij_fderiv_Ψ
  eq_topTwist_near_bdry := fun z hz =>
    W.eq_topTwist_near_bdry z (Metric.thickening_mono (min_le_left _ _) _ hz)
  eq_parabSheetF := fun s t hs ht =>
    W.eq_parabSheetF s t (hs.trans (by linarith [min_le_left W.r_top δ]))
      (ht.trans_le (by linarith [min_le_left W.r_top δ]))
  eq_parabSheetG := fun t s hs ht =>
    W.eq_parabSheetG t s (hs.trans (by linarith [min_le_left W.r_top δ]))
      (ht.trans_le (by linarith [min_le_left W.r_top δ]))
  disj_K := W.disj_K
  small := W.small
  core_imm := W.core_imm
  core_self_transv := W.core_self_transv
  core_finite_dp := W.core_finite_dp
  core_dp_int := W.core_dp_int
  core_outer_eq_collarTwist := W.core_outer_eq_collarTwist

omit [SecondCountableTopology M] in
private lemma bdyV2_wCore_on_lower_bdry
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
private lemma bdyV2_wCore_on_upper_bdry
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

private lemma bdyV2_extra05_topCapBdry_sub_body
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    Set.range (extra05_topCapBdry S2_r1 t).map ⊆
      (if t.2.2.1 then (S2_r1.GB t.1 t.2.1).bodyCarrier else (S2_r1.GA t.1 t.2.1).bodyCarrier) := by
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1 <;> cases b2 <;> dsimp [extra05_topCapBdry]
  · exact ((S2_r1.GA l j).stage.toThickened.basisA_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GA l j).stage.toThickened.basisB_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisA_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisB_subset i).trans
      (subset_union_left.trans subset_union_left)

private lemma bdyV2_sub33_lf_families
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing))
    (topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)) :
    LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing) ∧
    LocallyFinite (fun k : Qv.Q.S.κ =>
      (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)) ∧
    LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hMB0_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
    have hy_MB : y ∈ Set.range (M_B0 k).disc.framing := ⟨p₀.1, (M_B0 k).disc.agrees_boundary p₀⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (hMB0_small k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)
  let topK (k : Qv.Q.S.κ) : Set M :=
    ⋃ t : {t : Extra05TopCapIdx S2_r1 // t.1 = k}, Set.range (topCap0 t.1).disc.framing
  have hBT_lf : LocallyFinite (fun k : Qv.Q.S.κ => bodyK k ∪ topK k) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
    intro R
    obtain ⟨L₁, hL1_nn, hL1⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    obtain ⟨L₂, hL2_nn, hL2⟩ := exists_bound_controlRadius_on_Iic η_branch (R + L₁)
    obtain ⟨L₃, hL3_nn, hL3⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 η) (R + L₁ + L₂)
    refine ⟨R + L₁ + L₂ + L₃, fun k x hx hxr => ?_⟩
    let y : M := (Qv.Q.S.b_W k).map p₀
    have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing := ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
    have hy_s1 : y ∈ (S1.T k).stage.toThickened.thickening :=
      (S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩
    have hFromS1 : ∀ w ∈ (S1.T k).stage.toThickened.thickening, (r w).1 ≤ R + L₁ + L₂ →
        (r y).1 ≤ R + L₁ + L₂ + L₃ := fun w hw hwr => by
      have hd : |(r w).1 - (r y).1| ≤ L₃ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S1.stage1_small_capSep k w hw y hy_s1).le.trans (hL3 _ hwr)
      linarith [(abs_le.mp hd).1]
    have hFromGA : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GA k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisA j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisA_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GA k j).bodyCarrier :=
        ((S2_r1.GA k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inl j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    have hFromGB : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GB k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisB j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisB_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GB k j).bodyCarrier :=
        ((S2_r1.GB k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inr j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    refine ⟨y, hy_w, ?_⟩
    rcases hx with ((hxS1 | hxGA) | hxGB) | hxTop
    · exact hFromS1 x hxS1 (by linarith)
    · rcases Set.mem_iUnion.mp hxGA with ⟨j, hj⟩
      exact hFromGA j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxGB with ⟨j, hj⟩
      exact hFromGB j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxTop with ⟨⟨t, rfl⟩, ht⟩
      let z : M := (extra05_topCapBdry S2_r1 t).map p₀
      have hz_top : z ∈ Set.range (topCap0 t).disc.framing := ⟨p₀.1, (topCap0 t).disc.agrees_boundary p₀⟩
      have hd : |(r x).1 - (r z).1| ≤ L₁ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (hTop0_small t x ht z hz_top).le.trans (hL1 _ hxr)
      have hzr : (r z).1 ≤ R + L₁ := by linarith [(abs_le.mp hd).1]
      have hz_body := bdyV2_extra05_topCapBdry_sub_body S2_r1 t ⟨p₀, rfl⟩
      rcases t with ⟨k', j, b1, b2, i⟩
      cases b1
      · exact hFromGA j z hz_body hzr
      · exact hFromGB j z hz_body hzr
  have hBody_lf : LocallyFinite bodyK := hBT_lf.subset fun _ => subset_union_left
  have hTop_lf : LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing) := by
    intro x
    obtain ⟨U, hU, hfinK⟩ := (hBT_lf.subset fun _ => subset_union_right) x
    refine ⟨U, hU, ?_⟩
    have hFib (k : Qv.Q.S.κ) : ({t : Extra05TopCapIdx S2_r1 | t.1 = k}).Finite := by
      let f : (Σ (j : Fin (S1.T k).stage.toThickened.genus) (b1 : Bool) (_b2 : Bool),
          Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)) →
          Extra05TopCapIdx S2_r1 := fun ⟨j, b1, b2, i⟩ => ⟨k, j, b1, b2, i⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨l, j, b1, b2, i⟩ (rfl : l = k)
      exact ⟨⟨j, b1, b2, i⟩, rfl⟩
    refine (hfinK.biUnion fun k _ => hFib k).subset fun t ⟨y, hyT, hyU⟩ => ?_
    exact Set.mem_biUnion ⟨y, Set.mem_iUnion.mpr ⟨⟨t, rfl⟩, hyT⟩, hyU⟩ rfl
  exact ⟨hMB0_lf, hBody_lf, hTop_lf⟩

set_option maxHeartbeats 1600000 in
/-- **Unconditional Obstruction-12-Free `Sub3.3` Closure (`bdyV2_sub33_round2SeparatedCores_finWhitney`)**:
Constructs `Nonempty (Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1)` directly from
`BdyV2Round2TubedWhitneyFamily` (adding the finite preimages of `Qv.Q.S.whitney l` into `Z_W i`
for `03C2B2`, preserving `hMB'_whitney` globally while avoiding Obstruction 12!). -/
theorem bdyV2_sub33_round2SeparatedCores_finWhitney
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (D : BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1) :
    Nonempty (Extra05Round2SeparatedCores η_fill Qv hLift S1 S2_r1) := by
  classical
  let η_r1 := extra05_r1CapRadius η_fill
  let η_r2W := extra05_r2WhitRadius η_fill
  let η_top := extra05_topCapRadius η_fill
  have hη_r1 : ∀ t, η_r1 t ≤ chainControlRadius η_top 3 (by omega) t :=
    fun t => chainControlRadius_le_self _ (by omega) t
  have hη_r2W : ∀ t, η_r2W t ≤ chainControlRadius η_top 3 (by omega) t :=
    fun _ => le_rfl
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  let disc0 : ∀ i : D.Idx, FramedWhitneyDiscOnCollar4D r η_r2W (v0Stage4Obs_noCapBdy Qv) (D.ρ_c i) (D.Φ_col i) :=
    fun i => bdyV2_shrink_rtop_whitney (D.disc i) (D.δ_strip i) (D.hδs0 i)
  have hr_proper : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  obtain ⟨W, hW_core0, _, _, _, hW_rtop_le, _, hW_th_lf⟩ :=
    v6attack_exists_lf_narrow_whitney P.continuous_r hr_proper disc0 D.hCol_lf
      (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
  have hW_core (i : D.Idx) : (W i).wCore = (D.disc i).wCore := hW_core0 i
  have hW_rtop_strip (i : D.Idx) : (W i).r_top ≤ D.δ_strip i :=
    (hW_rtop_le i).trans (min_le_right _ _)
  have hW_lf : LocallyFinite fun i : D.Idx => (W i).wCore '' parabLens2D := by
    simpa only [hW_core] using D.hCol_lf
  obtain ⟨hMB0_lf, hBody_lf, hTop0_lf⟩ :=
    bdyV2_sub33_lf_families Qv hLift S1 S2_r1 D.M_B0 D.hMB0_small D.topCap0 D.hTop0_small
  let bodyK (l : Qv.Q.S.κ) : Set M :=
    (S1.T l).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier)
  have hBodyK_cl (l : Qv.Q.S.κ) : IsClosed (bodyK l) :=
    (((S1.T l).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => (S2_r1.GA l j).isCompact_bodyCarrier)).union
      (isCompact_iUnion fun j => (S2_r1.GB l j).isCompact_bodyCarrier)).isClosed
  have hKobs_cl : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') :=
    P.isClosed_K_union_bdy.union
      ((Qv.Q.S.FG'_lf.subset fun i => (Qv.Q.S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (Qv.Q.S.F' i).core.continuous).isClosed)
  have hNeckSlab_cl : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hOuterCollar_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  have hWhitney_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) :=
    (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
      fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
  have hTop0_union_cl : IsClosed (⋃ t : Extra05TopCapIdx S2_r1, Set.range (D.topCap0 t).disc.core) :=
    (hTop0_lf.subset fun t => (D.topCap0 t).disc.range_core_subset).isClosed_iUnion fun t =>
      (isCompact_range (D.topCap0 t).disc.core.continuous).isClosed
  have hStage3_sub : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ v0Stage4Obs_noCapBdy Qv :=
    subset_union_left.trans subset_union_left
  have hNeckSlab_sub (k : Qv.Q.S.κ) :
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ v0Stage4Obs_noCapBdy Qv :=
    (Set.subset_iUnion _ k).trans subset_union_right
  -- Boundary-arc non-hit helpers:
  have hLower_open_no_top (i : D.Idx) (p : Euc 2) (hp0 : |p 0| < 1) (hp1 : p 1 = p 0 ^ 2 - 1)
      (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) :
      (W i).wCore p ≠ (D.topCap0 t).disc.core u := by
    intro hEq
    rw [hW_core i, bdyV2_wCore_on_lower_bdry (D.disc i) hp0.le hp1] at hEq
    have hq_mem : (WithLp.toLp 2 ![p 0, (0 : ℝ)] : Euc 2) ∈
        {q : Euc 2 | |q 0| ≤ 1 + D.δ_strip i ∧ |q 1| ≤ D.δ_strip i} :=
      ⟨by simp; linarith [D.hδs0 i], by simp [(D.hδs0 i).le]⟩
    let v : ClosedD2 := ⟨D.φ_F i (WithLp.toLp 2 ![p 0, 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (D.hφF_ball i ⟨_, hq_mem, rfl⟩))⟩
    have hFv : D.Φ_col i (parabSheetF (WithLp.toLp 2 ![p 0, 0])) = (D.M_B0 (D.capBIdx i)).disc.core v := by
      rw [D.hΦ_sheetF i (p 0) 0 (by linarith [D.hδs0 i]) (by simp [(D.hδs0 i).le]),
        v6attack_discCoreMap4D_eq_core (D.M_B0 (D.capBIdx i)) v]
    obtain ⟨j, _, hjk, hpair⟩ := D.hCoverHits (D.capBIdx i) t u v (hEq.symm.trans hFv)
    have hv_eq : ∃ sgn : ℝ, |sgn| = 1 ∧ v.1 = D.φ_F j (WithLp.toLp 2 ![sgn, 0]) := by
      rcases hpair with ⟨_, hv_p⟩ | ⟨_, hv_n⟩
      · exact ⟨1, by simp, by rw [hv_p]; exact (D.hφF_pts j).1.symm⟩
      · exact ⟨-1, by simp, by rw [hv_n]; exact (D.hφF_pts j).2.symm⟩
    obtain ⟨sgn, hsgn, hvs⟩ := hv_eq
    have hFj : D.Φ_col j (parabSheetF (WithLp.toLp 2 ![sgn, 0])) = (D.M_B0 (D.capBIdx i)).disc.core v := by
      have h1 := D.hΦ_sheetF j sgn 0 (by linarith [D.hδs0 j, hsgn]) (by simp [(D.hδs0 j).le])
      rw [← hvs, v6attack_discCoreMap4D_eq_core] at h1
      exact h1.trans (congrArg (fun k' => (D.M_B0 k').disc.core v) hjk)
    have hColEq : D.Φ_col i (parabSheetF (WithLp.toLp 2 ![p 0, 0])) =
        D.Φ_col j (parabSheetF (WithLp.toLp 2 ![sgn, 0])) := hFv.trans hFj.symm
    have hm_i : parabSheetF (WithLp.toLp 2 ![p 0, 0]) ∈ Metric.thickening (D.ρ_c i) parabLensBdry4D :=
      stage3_parabSheetF_mem_bdryThickening (D.hρc0 i) (by linarith [D.hρc1 i]) (p 0) 0
        (by linarith [D.hρc0 i]) (by simp; linarith [D.hρc0 i])
    have hm_j : parabSheetF (WithLp.toLp 2 ![sgn, 0]) ∈ Metric.thickening (D.ρ_c j) parabLensBdry4D :=
      stage3_parabSheetF_mem_bdryThickening (D.hρc0 j) (by linarith [D.hρc1 j]) sgn 0
        (by linarith [D.hρc0 j, hsgn]) (by simp; linarith [D.hρc0 j])
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (D.hCol_bdry_pw hne) ⟨_, hm_i, rfl⟩ ⟨_, hm_j, hColEq.symm⟩
    subst hij
    have hpz := D.hΦ_inj i hm_i hm_j hColEq
    have hcoord := congrArg (fun z : Euc4 => z 1) hpz
    simp [parabSheetF] at hcoord
    rw [hcoord, hsgn] at hp0
    exact lt_irrefl 1 hp0
  have hUpper_open_no_MB0 (i : D.Idx) (p : Euc 2) (hp0 : |p 0| < 1) (hp1 : p 1 = 1 - p 0 ^ 2)
      (k : Qv.Q.S.κ) (v : ClosedD2) :
      (W i).wCore p ≠ (D.M_B0 k).disc.core v := by
    intro hEq
    rw [hW_core i, bdyV2_wCore_on_upper_bdry (D.disc i) hp0.le hp1] at hEq
    have hq_mem : (WithLp.toLp 2 ![(0 : ℝ), p 0] : Euc 2) ∈
        {q : Euc 2 | |q 0| ≤ D.δ_strip i ∧ |q 1| ≤ 1 + D.δ_strip i} :=
      ⟨by simp [(D.hδs0 i).le], by simp; linarith [D.hδs0 i]⟩
    let u : ClosedD2 := ⟨D.φ_G i (WithLp.toLp 2 ![0, p 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (D.hφG_ball i ⟨_, hq_mem, rfl⟩))⟩
    have hGu : D.Φ_col i (parabSheetG (WithLp.toLp 2 ![0, p 0])) = (D.topCap0 (D.topIdx i)).disc.core u := by
      rw [D.hΦ_sheetG i 0 (p 0) (by linarith [D.hδs0 i]) (by simp [(D.hδs0 i).le]),
        v6attack_discCoreMap4D_eq_core (D.topCap0 (D.topIdx i)) u]
    obtain ⟨j, hjt, _, hpair⟩ := D.hCoverHits k (D.topIdx i) u v (hGu.symm.trans hEq)
    have hu_eq : ∃ sgn : ℝ, |sgn| = 1 ∧ u.1 = D.φ_G j (WithLp.toLp 2 ![0, sgn]) := by
      rcases hpair with ⟨hu_p, _⟩ | ⟨hu_n, _⟩
      · exact ⟨1, by simp, by rw [hu_p]; exact (D.hφG_pts j).1.symm⟩
      · exact ⟨-1, by simp, by rw [hu_n]; exact (D.hφG_pts j).2.symm⟩
    obtain ⟨sgn, hsgn, hus⟩ := hu_eq
    have hGj : D.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, sgn])) = (D.topCap0 (D.topIdx i)).disc.core u := by
      have h1 := D.hΦ_sheetG j 0 sgn (by linarith [D.hδs0 j, hsgn]) (by simp [(D.hδs0 j).le])
      rw [← hus, v6attack_discCoreMap4D_eq_core] at h1
      exact h1.trans (congrArg (fun t' => (D.topCap0 t').disc.core u) hjt)
    have hColEq : D.Φ_col i (parabSheetG (WithLp.toLp 2 ![0, p 0])) =
        D.Φ_col j (parabSheetG (WithLp.toLp 2 ![0, sgn])) := hGu.trans hGj.symm
    have hm_i : parabSheetG (WithLp.toLp 2 ![0, p 0]) ∈ Metric.thickening (D.ρ_c i) parabLensBdry4D :=
      stage3_parabSheetG_mem_bdryThickening (D.hρc0 i) (by linarith [D.hρc1 i]) 0 (p 0)
        (by linarith [D.hρc0 i]) (by simp; linarith [D.hρc0 i])
    have hm_j : parabSheetG (WithLp.toLp 2 ![0, sgn]) ∈ Metric.thickening (D.ρ_c j) parabLensBdry4D :=
      stage3_parabSheetG_mem_bdryThickening (D.hρc0 j) (by linarith [D.hρc1 j]) 0 sgn
        (by linarith [D.hρc0 j, hsgn]) (by simp; linarith [D.hρc0 j])
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (D.hCol_bdry_pw hne) ⟨_, hm_i, rfl⟩ ⟨_, hm_j, hColEq.symm⟩
    subst hij
    have hpz := D.hΦ_inj i hm_i hm_j hColEq
    have hcoord := congrArg (fun z : Euc4 => z 1) hpz
    simp [parabSheetG] at hcoord
    rw [hcoord, hsgn] at hp0
    exact lt_irrefl 1 hp0
  -- ============================================================================
  -- STEP 1: Push `M_B0` off all Whitney interiors `(W i).wCore '' parabLensInt2D`
  --         (putting finite `whitney l` preimages directly into `Z_W i`!)
  -- ============================================================================
  let r_F (i : D.Idx) : ℝ := min ((W i).r_top / 8) (D.ρ_c i / 8)
  have hrF0 (i : D.Idx) : 0 < r_F i := lt_min (by linarith [(W i).hrtop_pos]) (by linarith [D.hρc0 i])
  have hrF_le_strip (i : D.Idx) : r_F i ≤ D.δ_strip i :=
    (min_le_left _ _).trans (by linarith [hW_rtop_strip i, (W i).hrtop_pos])
  let A_F (i : D.Idx) : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_F i ∧ |q 1| ≤ r_F i}
  let P_keep (k : Qv.Q.S.κ) : Set (Euc 2) :=
    ⋃ i : {i : D.Idx // D.capBIdx i = k}, D.φ_F i.1 '' A_F i.1
  have hCapB_fib_fin (k : Qv.Q.S.κ) : ({i : D.Idx | D.capBIdx i = k}).Finite := by
    refine (hW_lf.finite_nonempty_inter_compact (isCompact_range (D.M_B0 k).disc.core.continuous)).subset ?_
    intro i hik
    have h0_mem : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) ∈
        {q : Euc 2 | |q 0| ≤ 1 + D.δ_strip i ∧ |q 1| ≤ D.δ_strip i} :=
      ⟨by simp; linarith [D.hδs0 i], by simp [(D.hδs0 i).le]⟩
    let v₀ : ClosedD2 := ⟨D.φ_F i (WithLp.toLp 2 ![0, 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (D.hφF_ball i ⟨_, h0_mem, rfl⟩))⟩
    have hlo_mem : (WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2) ∈ parabLens2D :=
      ⟨by simp, by simp, by simp⟩
    have hEq : (W i).wCore (WithLp.toLp 2 ![0, -1]) = (D.M_B0 k).disc.core v₀ := by
      rw [hW_core i, bdyV2_wCore_on_lower_bdry (D.disc i) (by simp) (by simp)]
      have h1 := D.hΦ_sheetF i 0 0 (by simp; linarith [D.hδs0 i]) (by simp [(D.hδs0 i).le])
      rw [v6attack_discCoreMap4D_eq_core (D.M_B0 (D.capBIdx i)) v₀] at h1
      exact h1.trans (congrArg (fun k' => (D.M_B0 k').disc.core v₀) hik)
    exact ⟨(D.M_B0 k).disc.core v₀, ⟨WithLp.toLp 2 ![0, -1], hlo_mem, hEq⟩, ⟨v₀, rfl⟩⟩
  have hPkeep_cl (k : Qv.Q.S.κ) : IsClosed (P_keep k) := by
    have : Finite {i : D.Idx // D.capBIdx i = k} := (hCapB_fib_fin k).to_subtype
    refine isClosed_iUnion_of_finite fun i => ?_
    have hAF_cpt : IsCompact (A_F i.1) := by
      have hsub : A_F i.1 ⊆ Metric.closedBall (0 : Euc 2) ((1 + r_F i.1) + r_F i.1) := fun q hq => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (q 0) ^ 2 ≤ (1 + r_F i.1) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), hrF0 i.1]) hq.1
        have h2 : (q 1) ^ 2 ≤ (r_F i.1) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), hrF0 i.1]) hq.2
        nlinarith [norm_nonneg q, hrF0 i.1]
      have hcl : IsClosed (A_F i.1) :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      exact (isCompact_closedBall (0 : Euc 2) _).of_isClosed_subset hcl hsub
    exact (hAF_cpt.image (D.φ_F i.1).continuous).isClosed
  let L_shared : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
      (⋃ l : Qv.Q.S.κ, bodyK l) ∪
      (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)
  have hLshared_cl : IsClosed L_shared :=
    ((hKobs_cl.union hNeckSlab_cl).union (hBody_lf.isClosed_iUnion hBodyK_cl)).union hOuterCollar_cl
  have hW_disj_Lshared (i : D.Idx) : Disjoint ((W i).wCore '' parabLens2D) L_shared := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact ((W i).disj_K.mono_left (fun _ ⟨p, hp, hEq⟩ => hEq ▸ v6attack_wCore_mem_thickening (W i) hp)).mono_right hStage3_sub
    · exact disjoint_iUnion_right.mpr fun m =>
        ((W i).disj_K.mono_left (fun _ ⟨p, hp, hEq⟩ => hEq ▸ v6attack_wCore_mem_thickening (W i) hp)).mono_right (hNeckSlab_sub m)
    · refine disjoint_iUnion_right.mpr fun l =>
        Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · rw [hW_core i]; exact D.hDisj_stage1 i l
      · exact disjoint_iUnion_right.mpr fun j => by
          rw [hW_core i]; exact (D.hDisj_s2Body i l j).mono_right subset_union_left
      · exact disjoint_iUnion_right.mpr fun j => by
          rw [hW_core i]; exact (D.hDisj_s2Body i l j).mono_right subset_union_right
    · exact disjoint_iUnion_right.mpr fun l => by rw [hW_core i]; exact D.hDisj_collar i l
  let K_avoid : Set M :=
    L_shared ∪ (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) ∪
      (⋃ t : Extra05TopCapIdx S2_r1, Set.range (D.topCap0 t).disc.core)
  have hKavoid_cl : IsClosed K_avoid :=
    (hLshared_cl.union hWhitney_cl).union hTop0_union_cl
  -- Obstruction-12 resolution: include the finite set of `Qv.Q.S.whitney l` hits in `Z_W i`!
  let Z_W (i : D.Idx) : Set (Euc 2) :=
    {p ∈ parabLensInt2D | ∃ t u, (W i).wCore p = (D.topCap0 t).disc.core u} ∪
    {p ∈ parabLens2D | ∃ j : D.Idx, j ≠ i ∧ (W i).wCore p ∈ (W j).wCore '' parabLens2D} ∪
    {p ∈ parabLens2D | p 1 < 1 - p 0 ^ 2 ∧ ∃ l : Qv.Q.S.κ, (W i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}
  have hZ_fin (i : D.Idx) : (Z_W i).Finite := by
    have hT_fin : {t : Extra05TopCapIdx S2_r1 |
        ((W i).wCore '' parabLens2D ∩ Set.range (D.topCap0 t).disc.core).Nonempty}.Finite :=
      ((hTop0_lf.subset fun t => (D.topCap0 t).disc.range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (W i))).subset fun t ⟨y, hyW, hyT⟩ => ⟨y, hyT, hyW⟩
    have h1 : {p ∈ parabLensInt2D | ∃ t u, (W i).wCore p = (D.topCap0 t).disc.core u}.Finite := by
      refine (hT_fin.biUnion fun t _ => (D.hDisc_fin_top i t).image Prod.fst).subset ?_
      rintro p ⟨hp, t, u, hEq⟩
      rw [hW_core i] at hEq
      exact Set.mem_biUnion ⟨(D.disc i).wCore p, ⟨p, v6attack_parabLensInt2D_sub hp, by rw [hW_core i]⟩,
        ⟨u, hEq.symm⟩⟩ ⟨(p, u), ⟨hp, hEq⟩, rfl⟩
    have hJ_fin : {j : D.Idx | ((W i).wCore '' parabLens2D ∩ (W j).wCore '' parabLens2D).Nonempty}.Finite :=
      (hW_lf.finite_nonempty_inter_compact (v6attack_wCore_isCompact (W i))).subset
        fun j ⟨y, hyi, hyj⟩ => ⟨y, hyj, hyi⟩
    have h2 : {p ∈ parabLens2D | ∃ j : D.Idx, j ≠ i ∧ (W i).wCore p ∈ (W j).wCore '' parabLens2D}.Finite := by
      let S_j (j : D.Idx) : Set (Euc 2) :=
        {p ∈ parabLens2D | i ≠ j ∧ (D.disc i).wCore p ∈ (D.disc j).wCore '' parabLens2D}
      have hSj_fin (j : D.Idx) : (S_j j).Finite := by
        by_cases hne : i ≠ j
        · exact ((D.hDisc_fin_cross i j hne).image Prod.fst).subset
            fun p ⟨hp, _, q, hq, hEq⟩ => ⟨(p, q), ⟨hp, hq, hEq.symm⟩, rfl⟩
        · exact Set.finite_empty.subset fun p hp => absurd hp.2.1 hne
      refine (hJ_fin.biUnion fun j _ => hSj_fin j).subset ?_
      rintro p ⟨hp, j, hji, q, hq, hEq⟩
      exact Set.mem_biUnion ⟨(W i).wCore p, ⟨p, hp, rfl⟩, ⟨q, hq, hEq⟩⟩
        ⟨hp, hji.symm, q, hq, by simpa only [hW_core] using hEq⟩
    have hL_fin : {l : Qv.Q.S.κ |
        ((W i).wCore '' parabLens2D ∩ Set.range (Qv.Q.S.whitney l).core).Nonempty}.Finite :=
      ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (W i))).subset fun l ⟨y, hyW, hyL⟩ => ⟨y, hyL, hyW⟩
    have h3 : {p ∈ parabLens2D | p 1 < 1 - p 0 ^ 2 ∧
        ∃ l : Qv.Q.S.κ, (W i).wCore p ∈ Set.range (Qv.Q.S.whitney l).core}.Finite := by
      refine (hL_fin.biUnion fun l _ => D.hDisc_fin_whitney i l).subset ?_
      rintro p ⟨hp, hlt, l, hl⟩
      refine Set.mem_biUnion ⟨(W i).wCore p, ⟨p, hp, rfl⟩, hl⟩ ?_
      exact ⟨hp, hlt, by simpa only [hW_core] using hl⟩
    exact (h1.union h2).union h3
  obtain ⟨M_B', hMB'_half, hMB'_keep, hMB'_mov, hMB'_clr, _, hMB'_small, hMB'_lf⟩ :=
    v6attack_depth1_push_lf_capB_collar_slope hη_r1 hη_r2W (fun _ _ => le_rfl)
      W hW_lf hW_th_lf D.hρc0 D.hρc1 D.hΦ_inj D.M_B0 D.hMB0_small hMB0_lf hKobs_cl hZ_fin
      (fun i p hp hmem => absurd hmem (Set.disjoint_left.mp
        ((hW_disj_Lshared i).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
        ⟨p, hp, rfl⟩))
      hKavoid_cl
      (fun i p hp hlt hmem => by
        rcases hmem with (hL | hWh) | hTop
        · exact absurd hL (Set.disjoint_left.mp (hW_disj_Lshared i) ⟨p, hp, rfl⟩)
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          exact Or.inr ⟨hp, hlt, l, hl⟩
        · rcases Set.mem_iUnion.mp hTop with ⟨t, u, hu⟩
          by_cases hpint : p ∈ parabLensInt2D
          · exact Or.inl (Or.inl ⟨hpint, t, u, hu.symm⟩)
          · have hpb : p 1 = p 0 ^ 2 - 1 := by
              by_contra hne
              have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hne)
              have h0sq : p 0 ^ 2 < 1 := by linarith
              exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, hlt⟩
            have hp0_lt : |p 0| < 1 := by
              have h0sq : p 0 ^ 2 < 1 := by linarith
              exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
            exact absurd hu.symm (hLower_open_no_top i p hp0_lt hpb t u))
      (fun i j hne p hp hmem => Or.inl (Or.inr ⟨hp, j, hne.symm, hmem⟩))
      (fun i p hp q hq0 hq1 hEq => by
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext a; fin_cases a <;> rfl
        rw [hqv, hW_core i] at hEq
        exact absurd hEq (D.hDisc_int_disj_Fstrip i i p hp (q 0) (q 1)
          (hq0.trans (by linarith [hW_rtop_strip i, (W i).hrtop_pos]))
          (hq1.trans (by linarith [hW_rtop_strip i, (W i).hrtop_pos]))))
      (fun _ => isOpen_univ) (fun _ _ _ _ _ => trivial)
      hPkeep_cl
      (fun k i u hu p hp hEq => by
        rcases Set.mem_iUnion.mp hu with ⟨⟨j, rfl⟩, q, hq, hqu⟩
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext a; fin_cases a <;> rfl
        have hFq : (D.M_B0 (D.capBIdx j)).disc.core u = D.Φ_col j (parabSheetF (WithLp.toLp 2 ![q 0, q 1])) := by
          rw [D.hΦ_sheetF j (q 0) (q 1) (hq.1.trans (by linarith [hrF_le_strip j])) (hq.2.trans (hrF_le_strip j)),
            ← hqv, hqu, v6attack_discCoreMap4D_eq_core (D.M_B0 (D.capBIdx j)) u]
        rw [hW_core i] at hEq
        exact D.hDisc_int_disj_Fstrip i j p hp (q 0) (q 1)
          (hq.1.trans (by linarith [hrF_le_strip j])) (hq.2.trans (hrF_le_strip j)) (hEq.symm.trans hFq))
      (fun k i => ((D.hDisc_fin_MB i k).image Prod.snd).subset fun u ⟨p, hp, hEq⟩ =>
        ⟨(p, u), ⟨hp, by rw [← hW_core i]; exact hEq.symm⟩, rfl⟩)
      (fun k i u p hp hEq => by
        rw [hW_core i] at hEq
        obtain ⟨hn, htr⟩ := D.hDisc_transv_MB i k p u hp hEq.symm
        refine ⟨hn, ?_,
          fun p' hp' hne => by rw [hW_core i]; exact D.hDisc_MB_no_dp_W i k p u hp hEq.symm p' hp' hne,
          fun u' hu' => D.hDisc_MB_no_dp_MB i k p u hp hEq.symm u' (by rw [← hW_core i]; exact hu'),
          by rw [hW_core i]; exact htr,
          by simpa only [hW_core] using D.hDisc_open_slope_off_capBdy i k p u hp hEq.symm⟩
        rintro ((⟨_, t, u', hT⟩ | ⟨_, j, hji, hC⟩) | ⟨_, _, l, hWh⟩)
        · rw [hW_core i] at hT
          exact D.hDisc_MB_no_top i k t p u hp hEq.symm ⟨u', hT.symm⟩
        · rw [hW_core i] at hC
          have hC' : (D.disc i).wCore p ∈ (D.disc j).wCore '' parabLens2D := by simpa only [hW_core] using hC
          exact D.hDisc_MB_no_cross i j hji.symm k p u hp hEq.symm hC'
        · rw [hW_core i, hEq.symm] at hWh
          exact Set.disjoint_left.mp (D.hMB0_whitney k l) ⟨u, rfl⟩ hWh)
  have hMB'_collar (k : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (M_B' k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    (hMB'_half k p hp).trans (D.hMB0_collar k p hp)
  -- ============================================================================
  -- STEP 2: For each Stage-2 top cap `t`, sequentially Whitney-move `topCap0 t`
  -- ============================================================================
  let K_MB'_off (i : D.Idx) : Set M :=
    (⋃ k : {k : Qv.Q.S.κ // k ≠ D.capBIdx i}, Set.range (M_B' k.1).disc.core) ∪
    ((M_B' (D.capBIdx i)).disc.core '' {v : ClosedD2 | v.1 ∉ D.φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i}})
  have hKMB'_off_cl (i : D.Idx) : IsClosed (K_MB'_off i) := by
    have h1 : IsClosed (⋃ k : {k : Qv.Q.S.κ // k ≠ D.capBIdx i}, Set.range (M_B' k.1).disc.core) :=
      ((hMB'_lf.subset fun k => (M_B' k).disc.range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun k =>
        (isCompact_range (M_B' k.1).disc.core.continuous).isClosed
    have hopenQ : IsOpen {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hopenImg : IsOpen (D.φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i}) :=
      (D.φ_F i).isOpenMap _ hopenQ
    have hclV : IsClosed {v : ClosedD2 | v.1 ∉ D.φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i}} :=
      hopenImg.isClosed_compl.preimage continuous_subtype_val
    exact h1.union (hclV.isCompact.image (M_B' (D.capBIdx i)).disc.core.continuous).isClosed
  have hW_disj_KMB'_off (i : D.Idx) : Disjoint ((W i).wCore '' parabLens2D) (K_MB'_off i) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hmem
    have hAnalyze : ∀ (k : Qv.Q.S.κ) (v : ClosedD2), (M_B' k).disc.core v = (W i).wCore p →
        k = D.capBIdx i ∧ v.1 ∈ D.φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i} := by
      intro k v hEq
      have hsame : (M_B' k).disc.core v = (D.M_B0 k).disc.core v := by
        rcases hMB'_mov k v with h | ⟨_, hnoW⟩
        · exact h
        · exact absurd ⟨p, hp, hEq.symm⟩ (hnoW i)
      have hnot_int : p ∉ parabLensInt2D := fun hpint => hMB'_clr k i p hpint v hEq
      have hEq0 : (D.M_B0 k).disc.core v = (W i).wCore p := hsame.symm.trans hEq
      have hbdry : p 1 = p 0 ^ 2 - 1 ∨ p 1 = 1 - p 0 ^ 2 := by
        by_contra hnb; push Not at hnb
        have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
        have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnb.2
        have h0sq : p 0 ^ 2 < 1 := by linarith
        exact hnot_int ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
      have hlo : p 1 = p 0 ^ 2 - 1 := by
        rcases hbdry with h1 | h1
        · exact h1
        · by_cases hlt : |p 0| < 1
          · exact absurd hEq0.symm (hUpper_open_no_MB0 i p hlt h1 k v)
          · have hsq : p 0 ^ 2 = 1 := by
              have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
              rw [← sq_abs, hab]; norm_num
            linarith
      rw [hW_core i, bdyV2_wCore_on_lower_bdry (D.disc i) hp.1 hlo] at hEq0
      obtain ⟨hk, hv⟩ := D.hF_strip_clean i k v (p 0) 0 (by linarith [hp.1, D.hδs0 i]) (by simp [(D.hδs0 i).le]) hEq0
      refine ⟨hk, WithLp.toLp 2 ![p 0, 0], ⟨by simp; linarith [hp.1, hrF0 i], by simp [hrF0 i]⟩, hv.symm⟩
    rcases hmem with hFor | ⟨v, hv_out, hEq⟩
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨k, hkne⟩, v, hEq⟩
      exact hkne (hAnalyze k v hEq).1
    · exact hv_out (hAnalyze (D.capBIdx i) v hEq).2
  have hEachTop : ∀ t : Extra05TopCapIdx S2_r1, ∃ A' : SmoothCap4D (extra05_topCapBdry S2_r1 t),
      A'.disc.doublePoints.Finite ∧
      HasControlDiameter r η_top (Set.range A'.disc.framing) ∧
      (∀ (S_ob : Set M), S_ob ⊆ L_shared → Disjoint (swarmTwoRoundOpenCap (D.topCap0 t)) S_ob →
        Disjoint (swarmTwoRoundOpenCap A') S_ob) ∧
      (∀ (S_ob : Set M), S_ob ⊆ L_shared → Disjoint (Set.range (D.topCap0 t).disc.core) S_ob →
        Disjoint (Set.range A'.disc.core) S_ob) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range A'.disc.core)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) := by
    intro t
    have hIt_fin : ({i : D.Idx | D.topIdx i = t}).Finite := by
      refine (hW_lf.finite_nonempty_inter_compact (isCompact_range (D.topCap0 t).disc.core.continuous)).subset ?_
      intro i hit
      have h0_mem : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) ∈
          {q : Euc 2 | |q 0| ≤ D.δ_strip i ∧ |q 1| ≤ 1 + D.δ_strip i} :=
        ⟨by simp [(D.hδs0 i).le], by simp; linarith [D.hδs0 i]⟩
      let u₀ : ClosedD2 := ⟨D.φ_G i (WithLp.toLp 2 ![0, 0]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (D.hφG_ball i ⟨_, h0_mem, rfl⟩))⟩
      have hhi_mem : (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2) ∈ parabLens2D :=
        ⟨by simp, by simp, by simp⟩
      have hEq : (W i).wCore (WithLp.toLp 2 ![0, 1]) = (D.topCap0 t).disc.core u₀ := by
        rw [hW_core i, bdyV2_wCore_on_upper_bdry (D.disc i) (by simp) (by simp)]
        have h1 := D.hΦ_sheetG i 0 0 (by simp; linarith [D.hδs0 i]) (by simp [(D.hδs0 i).le])
        rw [v6attack_discCoreMap4D_eq_core (D.topCap0 (D.topIdx i)) u₀] at h1
        exact h1.trans (congrArg (fun t' => (D.topCap0 t').disc.core u₀) hit)
      exact ⟨(D.topCap0 t).disc.core u₀, ⟨WithLp.toLp 2 ![0, 1], hhi_mem, hEq⟩, ⟨u₀, rfl⟩⟩
    let s : Finset D.Idx := hIt_fin.toFinset
    let e : Fin s.card ≃ {i : D.Idx // i ∈ s} := s.equivFin.symm
    let idx : Fin s.card → D.Idx := fun a => (e a).1
    have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
    have hidx_top (a : Fin s.card) : D.topIdx (idx a) = t := hIt_fin.mem_toFinset.mp (e a).2
    have hCoreTopEq (a : Fin s.card) (u : ClosedD2) :
        (D.topCap0 (D.topIdx (idx a))).disc.core u = (D.topCap0 t).disc.core u :=
      congrArg (fun t' => (D.topCap0 t').disc.core u) (hidx_top a)
    have hDiscCoreMapEq (a : Fin s.card) (x : Euc 2) :
        discCoreMap4D (D.topCap0 (D.topIdx (idx a))).disc x = discCoreMap4D (D.topCap0 t).disc x :=
      congrArg (fun t' => discCoreMap4D (D.topCap0 t').disc x) (hidx_top a)
    let δ_s (a : Fin s.card) : ℝ := min (D.δ_strip (idx a)) (D.ρ_c (idx a) / 8)
    have hδs'_pos (a : Fin s.card) : 0 < δ_s a := lt_min (D.hδs0 _) (by linarith [D.hρc0 (idx a)])
    have hδs'_le_strip (a : Fin s.card) : δ_s a ≤ D.δ_strip (idx a) := min_le_left _ _
    have hδs'_le_rho (a : Fin s.card) : δ_s a ≤ D.ρ_c (idx a) / 8 := min_le_right _ _
    have hBdy_sub_L : Set.range (extra05_topCapBdry S2_r1 t).map ⊆ L_shared := by
      refine (bdyV2_extra05_topCapBdry_sub_body S2_r1 t).trans ?_
      intro y hy
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t.1, ?_⟩))
      cases hb : t.2.2.1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, hy⟩))
      · simp only [hb, ↓reduceIte] at hy
        exact Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, hy⟩)
    obtain ⟨t_0, s_0, A', S_all, hts, _, hSdisj, _, hout, hin, _, hopen, hfinDP, hSmall⟩ :=
      v6attack_cancel_cap_patch_seq P.orient hη_r1 hη_r2W s.card (D.topCap0 t) (D.hTop0_finDP t) (D.hTop0_small t)
        (fun _ _ => le_rfl) hδs'_pos (fun a => D.hρc0 (idx a)) (fun a => D.hρc1 (idx a)) hδs'_le_rho
        (fun a => D.hΦ_sm (idx a)) (fun a => D.hΦ_inj (idx a)) (fun a => D.hΦ_bij (idx a))
        (fun a => W (idx a)) (fun a => hrF0 (idx a)) (fun _ => le_rfl)
        (fun a => D.φ_G (idx a)) (fun a => D.hφG_cd (idx a)) (fun a => D.hφG_inv (idx a))
        (fun a _ ⟨p, hp, hpeq⟩ => D.hφG_ball (idx a)
          ⟨p, ⟨hp.1.trans (hδs'_le_strip a), hp.2.trans (by linarith [hδs'_le_strip a])⟩, hpeq⟩)
        (fun a b hab => by
          dsimp only
          rw [Set.disjoint_left]
          rintro u ⟨p, hp, rfl⟩ ⟨q, hq, hqu⟩
          have hpv : p = WithLp.toLp 2 ![p 0, p 1] := by ext c; fin_cases c <;> rfl
          have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext c; fin_cases c <;> rfl
          have h1 : D.Φ_col (idx a) (parabSheetG p) = discCoreMap4D (D.topCap0 t).disc (D.φ_G (idx a) p) := by
            rw [hpv]
            exact (D.hΦ_sheetG (idx a) (p 0) (p 1) (hp.2.trans (by linarith [hδs'_le_strip a]))
              (hp.1.trans (hδs'_le_strip a))).trans (hDiscCoreMapEq a _)
          have h2 : D.Φ_col (idx b) (parabSheetG q) = discCoreMap4D (D.topCap0 t).disc (D.φ_G (idx b) q) := by
            rw [hqv]
            exact (D.hΦ_sheetG (idx b) (q 0) (q 1) (hq.2.trans (by linarith [hδs'_le_strip b]))
              (hq.1.trans (hδs'_le_strip b))).trans (hDiscCoreMapEq b _)
          have hm1 : parabSheetG p ∈ Metric.thickening (D.ρ_c (idx a)) parabLensBdry4D := by
            rw [hpv]
            exact stage3_parabSheetG_mem_bdryThickening (D.hρc0 _) (by linarith [D.hρc1 (idx a)]) (p 0) (p 1)
              (hp.2.trans (by linarith [hδs'_le_rho a])) (hp.1.trans (hδs'_le_rho a))
          have hm2 : parabSheetG q ∈ Metric.thickening (D.ρ_c (idx b)) parabLensBdry4D := by
            rw [hqv]
            exact stage3_parabSheetG_mem_bdryThickening (D.hρc0 _) (by linarith [D.hρc1 (idx b)]) (q 0) (q 1)
              (hq.2.trans (by linarith [hδs'_le_rho b])) (hq.1.trans (hδs'_le_rho b))
          exact Set.disjoint_left.mp (D.hCol_bdry_pw fun h => hab (hidx_inj h))
            ⟨_, hm1, rfl⟩ ⟨_, hm2, (h2.trans (hqu ▸ h1.symm))⟩)
        (fun a b hab => D.hCol_bdry_pw fun h => hab (hidx_inj h))
        (fun a t0 s0 hs0 ht0 =>
          (D.hΦ_sheetG (idx a) t0 s0 (hs0.trans (by linarith [hδs'_le_strip a]))
            (ht0.trans (hδs'_le_strip a))).trans (hDiscCoreMapEq a _))
        (fun a u t0 s0 hs0 ht0 hEq =>
          D.hG_strip_clean (idx a) u t0 s0 (hs0.trans (by linarith [hδs'_le_strip a]))
            (ht0.trans (hδs'_le_strip a)) ((hCoreTopEq a u).trans hEq))
        (fun a p hp q hq0 hq1 hEq => by
          have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext c; fin_cases c <;> rfl
          rw [hqv, hW_core (idx a)] at hEq
          exact D.hDisc_int_disj_Fstrip (idx a) (idx a) p hp (q 0) (q 1)
            (hq0.trans (by linarith [hrF_le_strip (idx a)])) (hq1.trans (hrF_le_strip (idx a))) hEq)
        (fun a p hp s0 hs0 => by
          rw [hW_core (idx a)]
          exact D.hDisc_int_disj_Garc_self (idx a) p hp s0 (hs0.trans (by linarith [hδs'_le_strip a])))
        (fun a b hab p hp t0 s0 hs0 ht0 => by
          rw [hW_core (idx a)]
          exact D.hDisc_int_disj_Gstrip_ne (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp t0 s0
            (hs0.trans (by linarith [hδs'_le_strip b])) (ht0.trans (hδs'_le_strip b)))
        (fun a => by simpa only [hW_core] using D.hDisc_fin_top (idx a) t)
        (fun a p hp u hEq => by
          rw [hW_core (idx a)] at hEq ⊢
          exact D.hDisc_transv_top (idx a) t p u hp hEq)
        (fun a p hp u hEq u' hu' => by
          rw [hW_core (idx a)] at hEq hu'
          exact D.hDisc_top_no_dp_top (idx a) t p u hp hEq u' hu')
        (fun a b hab p hp u hEq hmem => by
          rw [hW_core (idx a)] at hEq hmem
          have hmem' : (D.disc (idx a)).wCore p ∈ (D.disc (idx b)).wCore '' parabLens2D := by
            simpa only [hW_core] using hmem
          exact D.hDisc_top_no_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) t p u hp hEq hmem')
        (fun a p hp u hEq => by
          have hhi : p 1 = 1 - p 0 ^ 2 := by
            rcases hp.2 with hlo | hhi
            · by_cases hlt : |p 0| < 1
              · exact absurd hEq (hLower_open_no_top (idx a) p hlt hlo t u)
              · have hsq : p 0 ^ 2 = 1 := by
                  have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                  rw [← sq_abs, hab]; norm_num
                linarith
            · exact hhi
          rw [hW_core (idx a), bdyV2_wCore_on_upper_bdry (D.disc (idx a)) hp.1 hhi] at hEq
          exact ⟨hhi, D.hG_strip_clean (idx a) u 0 (p 0) (by linarith [hp.1, D.hδs0 (idx a)])
            (by simp [(D.hδs0 (idx a)).le]) ((hCoreTopEq a u).trans hEq.symm)⟩)
        (fun a b hab p hp q hq hEq => by
          rw [hW_core, hW_core] at hEq
          exact D.hDisc_cross_int (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq hEq)
        (fun a b hab p hp q hq => by
          rw [hW_core, hW_core]
          exact D.hDisc_transv_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq)
        (fun a p hp b₁ q₁ b₂ q₂ hb₁ hb₂ hq₁ hq₂ h1 h2 => by
          rw [hW_core, hW_core] at h1 h2
          have ⟨hj, hq⟩ := D.hDisc_cross_uniq (idx a) p hp (idx b₁) q₁ (idx b₂) q₂
            (fun h => hb₁ (hidx_inj h)) (fun h => hb₂ (hidx_inj h)) hq₁ hq₂ h1 h2
          exact ⟨hidx_inj hj, hq⟩)
        (K_disj := fun a => L_shared ∪ K_MB'_off (idx a)) (L_global := L_shared)
        (fun a => hLshared_cl.union (hKMB'_off_cl (idx a))) hLshared_cl
        (fun a => (hW_disj_Lshared (idx a)).union_right (hW_disj_KMB'_off (idx a)))
        (fun a => hW_disj_Lshared (idx a))
        (subset_union_left.trans (subset_union_left.trans subset_union_left))
        hBdy_sub_L
    let P_G (a : Fin s.card) : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 a ∧ |p 1| ≤ s_0 a}
    refine ⟨A', hfinDP, hSmall, ?_, ?_, ?_⟩
    · intro S_ob hSob hD0
      exact ((hD0.union_left (hSdisj.mono_right hSob)).mono_left hopen)
    · intro S_ob hSob hD0
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxS
      by_cases hmem : ∃ a : Fin s.card, x.1 ∈ D.φ_G (idx a) '' P_G a
      · rcases hmem with ⟨a, ha⟩
        exact (hin a x ha).1 (Or.inl (hSob hxS))
      · push Not at hmem
        rw [hout x hmem] at hxS
        exact Set.disjoint_left.mp hD0 ⟨x, rfl⟩ hxS
    · intro k
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B' k) (hMB'_collar k)]
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ (hNS | ⟨v, _, hv⟩)
      · by_cases hmem : ∃ a : Fin s.card, x.1 ∈ D.φ_G (idx a) '' P_G a
        · rcases hmem with ⟨a, ha⟩
          exact (hin a x ha).1 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hNS⟩)))))
        · push Not at hmem
          rw [hout x hmem] at hNS
          exact Set.disjoint_left.mp (D.hTop0_clear_neckSlab k t) ⟨x, rfl⟩ hNS
      · by_cases hmem : ∃ a : Fin s.card, x.1 ∈ D.φ_G (idx a) '' P_G a
        · rcases hmem with ⟨a, ha⟩
          obtain ⟨hnoK, hnoF⟩ := hin a x ha
          by_cases hk : k = D.capBIdx (idx a)
          · subst hk
            by_cases hv_in : v.1 ∈ D.φ_F (idx a) '' {q : Euc 2 | |q 0| < 1 + r_F (idx a) ∧ |q 1| < r_F (idx a)}
            · rcases hv_in with ⟨q, hq, hqv⟩
              have hv_keep : v.1 ∈ P_keep (D.capBIdx (idx a)) :=
                Set.mem_iUnion.mpr ⟨⟨idx a, rfl⟩, q, ⟨hq.1.le, hq.2.le⟩, hqv⟩
              have hsame := hMB'_keep (D.capBIdx (idx a)) v hv_keep
              have hqv' : q = WithLp.toLp 2 ![q 0, q 1] := by ext c; fin_cases c <;> rfl
              have hEqF : (M_B' (D.capBIdx (idx a))).disc.core v = D.Φ_col (idx a) (parabSheetF q) := by
                rw [hsame, hqv']
                have h1 := D.hΦ_sheetF (idx a) (q 0) (q 1)
                  (hq.1.le.trans (by linarith [hrF_le_strip (idx a)])) (hq.2.le.trans (hrF_le_strip (idx a)))
                rw [← hqv', hqv, v6attack_discCoreMap4D_eq_core (D.M_B0 (D.capBIdx (idx a))) v] at h1
                exact h1.symm
              exact hnoF q hq.1.le hq.2.le (hv.symm.trans hEqF)
            · exact hnoK (Or.inr (Or.inr ⟨v, hv_in, hv⟩))
          · exact hnoK (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, v, hv⟩)))
        · push Not at hmem
          rw [hout x hmem] at hv
          have hsame : (M_B' k).disc.core v = (D.M_B0 k).disc.core v := by
            rcases hMB'_mov k v with h | ⟨hnoK, _⟩
            · exact h
            · exact absurd (Or.inr (Set.mem_iUnion.mpr ⟨t, ⟨x, hv.symm⟩⟩) : (M_B' k).disc.core v ∈ K_avoid) hnoK
          obtain ⟨i, hit, _, hpair⟩ := D.hCoverHits k t x v (hv.symm.trans hsame)
          have his : i ∈ s := hIt_fin.mem_toFinset.mpr hit
          let a : Fin s.card := e.symm ⟨i, his⟩
          have ha_eq : idx a = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, his⟩)
          refine hmem a ?_
          rw [ha_eq]
          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ⟨WithLp.toLp 2 ![0, 1], ⟨by simp [(hts a).1.le], by simp [(hts a).2.2.1.le]⟩, (D.hφG_pts i).1⟩
          · exact ⟨WithLp.toLp 2 ![0, -1], ⟨by simp [(hts a).1.le], by simp [(hts a).2.2.1.le]⟩, (D.hφG_pts i).2⟩
  choose topCap' hTopFinDP hTopSmall hTopOpenDisj hTopCoreDisj hTopCore_clear using hEachTop
  refine ⟨{
    topCap' := topCap'
    hTopFinDP := hTopFinDP
    hTopSmall := hTopSmall
    hTopOwnBranch := fun k j b1 b2 i => hTopOpenDisj ⟨k, j, b1, b2, i⟩ _ (by
      rintro y (hS | hB)
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inl (Or.inl hS)⟩))
      · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
        cases b1
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩))
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)) (D.hTop0_ownBranch k j b1 b2 i)
    hTopOtherOwn := fun k j b1 b2 i => hTopCoreDisj ⟨k, j, b1, b2, i⟩ _ (by
      intro y hy
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
      cases b1
      · rcases hy with hA | hB
        · rcases Set.mem_iUnion.mp hA with ⟨j', hj'⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
        · exact Or.inr hB
      · rcases hy with hA | hB
        · exact Or.inl (Or.inr hA)
        · rcases Set.mem_iUnion.mp hB with ⟨j', hj'⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩)) (D.hTop0_otherOwn k j b1 b2 i)
    hTopForeignBody := fun t m hm => hTopCoreDisj t _
      (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩))) (D.hTop0_foreignBody t m hm)
    hTopOwnCollar := fun t => hTopCoreDisj t _
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨t.1, Set.image_subset_range _ _ hy⟩)) (D.hTop0_ownCollar t)
    hTopForeignCollar := fun t m hm => hTopCoreDisj t _
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)) (D.hTop0_foreignCollar t m hm)
    M_B' := M_B'
    hMB'_collar := hMB'_collar
    hMB'_small := hMB'_small
    hMB'_outerCollar := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hl
      rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
      · rw [hsame] at hl; exact Set.disjoint_left.mp (D.hMB0_outerCollar k l) ⟨u, rfl⟩ hl
      · exact hnoK (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
    hMB'_whitney := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hl
      rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
      · rw [hsame] at hl; exact Set.disjoint_left.mp (D.hMB0_whitney k l) ⟨u, rfl⟩ hl
      · exact hnoK (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩)))
    hTor_clear := fun k l j => by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B' k) (hMB'_collar k)]
      refine Disjoint.union_right
        ((D.hMB0_tor k l j).mono_right (extra05_neckSlab_sub_exactDualCore Qv k (D.M_B0 k) (D.hMB0_collar k))) ?_
      rw [Set.disjoint_left]; rintro _ hT ⟨u, _, hu⟩
      rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
      · rw [hsame] at hu
        exact Set.disjoint_left.mp (D.hMB0_tor k l j) hT (Or.inr ⟨u, hu⟩)
      · have hS1 : (M_B' k).disc.core u ∈ (S1.T l).stage.toThickened.thickening := by
          rw [hu, S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hT⟩)
        exact hnoK (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inl (Or.inl hS1)⟩)))))
    hS2Body_clear := fun k l j => by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B' k) (hMB'_collar k)]
      constructor
      · refine Disjoint.union_right
          ((D.hMB0_s2Body k l j).1.mono_right (extra05_neckSlab_sub_exactDualCore Qv k (D.M_B0 k) (D.hMB0_collar k))) ?_
        rw [Set.disjoint_left]; rintro _ hG ⟨u, _, hu⟩
        rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
        · rw [hsame] at hu
          exact Set.disjoint_left.mp (D.hMB0_s2Body k l j).1 hG (Or.inr ⟨u, hu⟩)
        · exact hnoK (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,
            Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hu ▸ hG⟩))⟩)))))
      · refine Disjoint.union_right
          ((D.hMB0_s2Body k l j).2.mono_right (extra05_neckSlab_sub_exactDualCore Qv k (D.M_B0 k) (D.hMB0_collar k))) ?_
        rw [Set.disjoint_left]; rintro _ hG ⟨u, _, hu⟩
        rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
        · rw [hsame] at hu
          exact Set.disjoint_left.mp (D.hMB0_s2Body k l j).2 hG (Or.inr ⟨u, hu⟩)
        · exact hnoK (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,
            Or.inr (Set.mem_iUnion.mpr ⟨j, hu ▸ hG⟩)⟩)))))
    hTopCore_clear := fun k t => hTopCore_clear t k
  }⟩

/-- **Obstruction-12-Free Reduction to Literal `F3-Sub3` (`ExtraCore`, `V0CanonicalInv2V2`)**:
substitutes compiled `V0_01C` (`Sub3.1` CLOSED) + `bdyV2_sub33_round2SeparatedCores_finWhitney`
(`Sub3.3` CLOSED) + compiled `V0_01B` (`Sub3.4` CLOSED)! -/
theorem bdyV2_sub3_extraCore_of_finWhitneySub32
    (h32 : BdyV2Sub32FinWhitney SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hTorNS hKind S2_r1 hInv
  obtain ⟨W⟩ := hInv
  obtain ⟨S'⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond
    η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hEx S1 hTorNS hKind S2_r1 W S'
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep

/-- **Obstruction-12-Free Reduction to Literal `Frontier_Swarm_V9` Atomic Item #2 (`F3-Sub3`, `ExtraFull`)**:
proves `P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2` directly
from `BdyV2Sub32FinWhitney SwarmP1AStage3ExtraFullPred`! -/
theorem bdyV2_sub3_extraFull_of_finWhitneySub32
    (h32 : BdyV2Sub32FinWhitney SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull S1 hTorNS hKind S2_r1 hInv
  obtain ⟨W⟩ := hInv
  obtain ⟨S'⟩ := swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond
    η_fill Qv hLift hFull S1 hTorNS hKind S2_r1 W
  obtain ⟨D'⟩ := h32 η_fill Qv hLift hFull S1 hTorNS hKind S2_r1 W S'
  obtain ⟨sep⟩ := bdyV2_sub33_round2SeparatedCores_finWhitney η_fill Qv hLift S1 S2_r1 D'
  have hle : ∀ t : HalfLine,
      chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega) t ≤
        SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill) t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  exact swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2 S2_r1
    (fun k j => ⟨hasControlDiameter_mono_radius hle (W.hBody_small k j).1,
      hasControlDiameter_mono_radius hle (W.hBody_small k j).2⟩) sep

end Sub33FinWhitney

#print axioms bdyV2_sub33_round2SeparatedCores_finWhitney
#print axioms bdyV2_sub3_extraCore_of_finWhitneySub32
#print axioms bdyV2_sub3_extraFull_of_finWhitneySub32

end Poincare4DModern.Core
