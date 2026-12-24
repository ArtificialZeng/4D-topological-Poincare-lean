import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_02B_FirstSphereFactory4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_01_Sub2V2Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A1_SingleCapCleanEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Close_01D_WideShellClosersV5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` V2 — Module 03A2: Stage-0 Global Parallel-Subcap Cleanup (`Sub24Stage0CleanFamily`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D`)

Executes the countable locally-finite Stage-0 Obstruction-11A cleanup of the Stage-1 parallel
subcap family `C_par0 → C_par` while keeping the base cap family `M_0 = (outCaps.clean.capA,
outCaps.clean.capB)` **100% untouched** (preserving our Round-1 first contraction spheres `S_m`
from `Sub24_02B` and untouched `Z_slab` fills on `M_0 ∩ M_0`) and fixing `{1/2 ≤ ‖p.1‖}` of every
`C_par c` **verbatim**:

1. **Exact Initial `(M_0, C_par0)` Geometry**:
   - Casts `((outCaps.toF3S2.clean.capA/B l).swarmParSubCap ...)` onto `(S1.T k).stage.toThickened.basisA/B j`
     via `swarmGuideCapCastBoundary`.
   - Proves `sub24_stage1_parTorus_alpha_ne` (`x ≠ y → l_x = l_y → α_x ≠ α_y`).
   - Proves ALL off-diagonal hits of `(M_0, M_0)`, `(C_par0, M_0)`, and `(C_par0, C_par0)` lie
     strictly inside `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}` and that `C_par0 c` framing avoids every foreign
     `C_par0 c'` attaching boundary.
   - Proves `LocallyFinite` for `M_0` and `C_par0` (yielding `Countable (Sub24ParCapIdx S1)`),
     plus all `S1.T`, `v5cStage1ExtObstacle`, `extra05_bodyAndNeckSlabObs`, `v0Stage4Obs`, and
     `v0ModelArchedCrescent` clearances.
   - Transfers the tight `Sub24_01` `Z_slab` fills (`sub24_r1SlabQuarter η_fill`, avoiding
     `extra05_bodyAndNeckSlabObs Qv`) from `extra05E_combinedCapFamily` directly onto `(M_0, C_par0)`.
2. **Countable Locally-Finite Stage-0 Cleanup (`sub24_stage0_clean_family_exists`)**:
   - Enumerates `e : Sub24ParCapIdx S1 ↪ ℕ` and recursively applies `sub24_single_parCap_clean_step_half`
     once per index (`C_par c := state (e c + 1) c`), eliminating all 4 cases of Obstruction 11A on
     `C_par ∩ M_0` with zero scale loss (`sub24_r1SlabQuarter η_fill`) and exact outer half-collar
     preservation!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Stage0GeometryAndDefs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Index type for base caps `(M_A0, M_B0)`: `(k, false)` is `capA k`, `(k, true)` is `capB k`. -/
abbrev Sub24BaseCapIdx {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Type :=
  Qv.Q.S.κ × Bool

/-- Index type for Stage-1 parallel subcaps `(C_parA, C_parB)`: `(x, false)` is `A`, `(x, true)` is `B`. -/
abbrev Sub24ParCapIdx {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Type :=
  SwarmV5.SwarmStage1ParPunctureIdx S1 × Bool

/-- Prepared cap index on `Qv.Q.transverseSurface k` for `(k, isB)`. -/
def sub24_capIdx {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) (isB : Bool) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  if isB then extra05_capBIdx Qv k else extra05_capAIdx Qv k

/-- Base cap attaching boundary for `α : Sub24BaseCapIdx Qv`. -/
def sub24_baseCapBdry {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (α : Sub24BaseCapIdx Qv) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  preparedCapBoundary (Qv.Q.transverseSurface α.1) (sub24_capIdx Qv α.1 α.2)

/-- Base cap `M_0 α` from `outCaps : Sub24OutwardCapsGen`. -/
def sub24_baseCap0 {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift) (α : Sub24BaseCapIdx Qv) :
    SmoothCap4D (sub24_baseCapBdry Qv α) :=
  match α with
  | (k, false) => outCaps.toF3S2.clean.capA k
  | (k, true) => outCaps.toF3S2.clean.capB k

/-- Target Stage-1 basis attaching boundary for `c : Sub24ParCapIdx S1`. -/
def sub24_parCapBdry {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (c : Sub24ParCapIdx S1) :
    FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F') :=
  if c.2 then (S1.T c.1.1).stage.toThickened.basisB (c.1.2.1.cast (hG_eq c.1.1).symm)
  else (S1.T c.1.1).stage.toThickened.basisA (c.1.2.1.cast (hG_eq c.1.1).symm)

/-- Raw parallel subcap of `outCaps.toF3S2.clean.capA/B l` BEFORE boundary cast. -/
def sub24_parCap0Raw {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (c : Sub24ParCapIdx S1) :
    let l := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
    let sgn := S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2
    let hb := S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2
    let ho : |(if c.2 then -(8 * S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)
               else 8 * S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)| ≤ 1 / 2 :=
      if h : c.2 then by simpa [h] using extra05E_abs_neg_eight_le_half hb.1
      else by simpa [h] using extra05E_abs_eight_le_half hb.1
    SmoothCap4D ((sub24_baseCapBdry Qv (l, c.2)).swarmParSubDisc sgn ho hb.2.1 hb.2.2) := by
  intro l sgn hb ho
  exact (sub24_baseCap0 outCaps (l, c.2)).swarmParSubCap sgn ho hb.2.1 hb.2.2

/-- Exact attaching-boundary identification between `sub24_parCap0Raw` and `sub24_parCapBdry`. -/
lemma sub24_parCap0_bdry_eq {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (_outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1) :
    let l := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
    let sgn := S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2
    let hb := S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2
    let ho : |(if c.2 then -(8 * S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)
               else 8 * S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)| ≤ 1 / 2 :=
      if h : c.2 then by simpa [h] using extra05E_abs_neg_eight_le_half hb.1
      else by simpa [h] using extra05E_abs_eight_le_half hb.1
    (sub24_baseCapBdry Qv (l, c.2)).swarmParSubDisc sgn ho hb.2.1 hb.2.2 =
      sub24_parCapBdry S1 hG_eq c := by
  rcases c with ⟨⟨k, j, hpar⟩, isB⟩
  dsimp only
  cases hk : S1.kind k j with
  | localFill =>
    exact False.elim (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar)
  | parallelTorus l sgn α ρ hα hρ0 hρ hA_eq hB_eq =>
    obtain ⟨hl, hsgn, hαe, hρe⟩ := S1.parTorus_eq_of_kind k j hk hpar
    apply framedDiskBoundary_ext_map; funext p
    have hA8 : |8 * α| ≤ 1 / 2 := extra05E_abs_eight_le_half hα
    have hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
    cases isB
    · simp only [sub24_parCapBdry, Bool.false_eq_true, ↓reduceIte]
      rw [hB_A k j p, hA_eq p]
      have h1 := ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn hA8 hρ0 hρ).disc.agrees_boundary p
      change ((sub24_baseCapBdry Qv (S1.parTorusLabel k j hpar, false)).swarmParSubDisc
        (S1.parTorusSgn k j hpar) _ _ _).map p =
        ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap sgn hA8 hρ0 hρ).disc.framing p.1
      rw [h1]
      change ((sub24_baseCapBdry Qv (S1.parTorusLabel k j hpar, false)).swarmParSubDisc
        (S1.parTorusSgn k j hpar) _ _ _).map p =
        ((sub24_baseCapBdry Qv (l, false)).swarmParSubDisc sgn hA8 hρ0 hρ).map p
      congr 1
      cases hl; cases hsgn; cases hαe; cases hρe; rfl
    · simp only [sub24_parCapBdry, ↓reduceIte]
      rw [hB_B k j p, hB_eq p]
      have h1 := ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hρ0 hρ).disc.agrees_boundary p
      change ((sub24_baseCapBdry Qv (S1.parTorusLabel k j hpar, true)).swarmParSubDisc
        (S1.parTorusSgn k j hpar) _ _ _).map p =
        ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap sgn hB8 hρ0 hρ).disc.framing p.1
      rw [h1]
      change ((sub24_baseCapBdry Qv (S1.parTorusLabel k j hpar, true)).swarmParSubDisc
        (S1.parTorusSgn k j hpar) _ _ _).map p =
        ((sub24_baseCapBdry Qv (l, true)).swarmParSubDisc sgn hB8 hρ0 hρ).map p
      congr 1
      cases hl; cases hsgn; cases hαe; cases hρe; rfl

/-- Initial Stage-1 parallel subcap `C_par0 c` cast onto `sub24_parCapBdry S1 hG_eq c`. -/
def sub24_parCap0 {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1) :
    SmoothCap4D (sub24_parCapBdry S1 hG_eq c) :=
  SwarmV5.swarmGuideCapCastBoundary
    (sub24_parCap0_bdry_eq outCaps S1 hG_eq hB_A hB_B c)
    (sub24_parCap0Raw outCaps S1 c)

lemma sub24_parCap0_framing_eq {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1) :
    (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing =
      (sub24_parCap0Raw outCaps S1 c).disc.framing :=
  SwarmV5.swarmGuideCapCastBoundary_framing _ _

lemma sub24_parCap0_core_eq {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1) (u : ClosedD2) :
    (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core u =
      (sub24_parCap0Raw outCaps S1 c).disc.core u := by
  have h := sub24_parCap0_framing_eq outCaps S1 hG_eq hB_A hB_B c
  exact congrFun (congrArg DFunLike.coe h) (u, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- Canonical base attaching point `(basePointS1, 0) : attachingRegion`. -/
private def sub24_baseAttPt : attachingRegion :=
  ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
    basePointS1.2⟩

private lemma sub24_torusBasisAMap_baseAtt_mem :
    torusBasisAMap sub24_baseAttPt ∈ modelPuncturedTorus4D := by
  refine ⟨((⟨basePointS1.1, basePointS1.2⟩, ⟨torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_torusAntiE0]⟩),
    ⟨torusBaseE0, by rw [mem_closedBall_zero_iff, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, ?_⟩
  · change (1 / 16 : ℝ) ≤ ‖basePointS1.1 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    have hdiff : torusAntiE0 - torusBaseE0 = (-2 : ℝ) • torusBaseE0 := by
      ext i; fin_cases i <;> (simp [torusAntiE0, torusBaseE0]; try ring)
    have hnorm : ‖torusAntiE0 - torusBaseE0‖ = 2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        norm_torusBaseE0, mul_one]
    rw [hnorm]; nlinarith [sq_nonneg ‖basePointS1.1 - torusBaseE0‖]
  · unfold torusBasisAMap sub24_baseAttPt; simp [rotAngle2D]

private lemma sub24_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have h1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr h1⟩),
      ⟨_, mem_closedBall_zero_iff.mpr h2.le⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 +
    ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2
  have ht : |((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)| ≤ 1 / 8 := by
    have h0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have hlt : |((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)| ≤ 1 := by linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)]
    linarith
  have h0_le : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0 ≤ -1 := by
    simp [rotAngle2D, torusAntiE0, torusBaseE0]; linarith
  have hsq_ge : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0)
    have hab : (1 : ℝ) ≤ |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    nlinarith [norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0)]
  nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

private lemma sub24_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have h1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  refine ⟨((⟨_, mem_sphere_zero_iff_norm.mpr h1⟩, ⟨p.1.1.1, p.2⟩),
      ⟨_, mem_closedBall_zero_iff.mpr h2.le⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
    ‖p.1.1.1 - torusBaseE0‖ ^ 2
  have ht : |((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)| ≤ 1 / 8 := by
    have h0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 0).trans
        (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0)]
    linarith
  have h0_le : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0 ≤ -1 := by
    simp [rotAngle2D, torusAntiE0, torusBaseE0]; linarith
  have hsq_ge : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
      (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0)
    have hab : (1 : ℝ) ≤ |(rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    nlinarith [norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 - torusBaseE0)]
  nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]

private lemma sub24_torusBasisA_disj_basisB :
    Disjoint (Set.range torusBasisAMap) (Set.range torusBasisBMap) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have hinvA : torusThickInvV (torusBasisAMap p) =
      rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0 := by
    let vA := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0
    have hvA : ‖vA‖ = 1 := by dsimp [vA]; rw [norm_rotAngle2D, norm_torusBaseE0]
    have h1 := torusThickInv_leftInverse_open
      (θ := p.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (v := vA)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vA 0).trans hvA.le; linarith)
      (by have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vA 1).trans hvA.le; linarith)
    exact h1.2.2.1
  have hinvB : torusThickInvV (torusBasisBMap q) =
      rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0 := by
    let vB := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
    have hvB : ‖vB‖ = 1 := by dsimp [vB]; rw [norm_rotAngle2D, norm_torusAntiE0]
    have h1 := torusThickInv_leftInverse_open
      (θ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
      (φ := q.1.1.1)
      (v := vB)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (mem_sphere_zero_iff_norm.mp q.2)
      (by have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vB 0).trans hvB.le; linarith)
      (by have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vB 1).trans hvB.le; linarith)
    exact h1.2.2.1
  have hvEq : rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0 =
      rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0 := by
    rw [← hinvA, ← hinvB, hq]
  have h0 := congrArg (fun v : Euc 2 => v 0) hvEq
  have hp1 : |((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hq1 : |((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1)| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp q.1.2.2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
  have hcp : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1)]
    linarith
  have hcq : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 1)
    have hsq : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1)]
    linarith
  simp [rotAngle2D, torusBaseE0, torusAntiE0] at h0
  linarith

/-- Distinct Stage-1 `.parallelTorus` punctures targeting the same label `l` have distinct `α`. -/
theorem sub24_stage1_parTorus_alpha_ne
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {x y : SwarmV5.SwarmStage1ParPunctureIdx S1} (hne : x ≠ y)
    (hl : S1.parTorusLabel x.1 x.2.1 x.2.2 = S1.parTorusLabel y.1 y.2.1 y.2.2) :
    S1.parTorusAlpha x.1 x.2.1 x.2.2 ≠ S1.parTorusAlpha y.1 y.2.1 y.2.2 := by
  intro hα
  rcases x with ⟨k₁, j₁, h₁⟩; rcases y with ⟨k₂, j₂, h₂⟩
  have hcore_eq (l : Qv.Q.S.κ) (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2)
      (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
      ((Qv.capSmooth l (extra05_capAIdx Qv l)).swarmParSubCap s ho hρ0 hρ).disc.framing sub24_baseAttPt.1 =
        discOffsetCore4D (Qv.capSmooth l (extra05_capAIdx Qv l)).disc
          (SwarmV5.swarmCapOffset o) (swarmPuncDiskDiffeo2D.toEquiv basePointS1.1) := by
    let C := Qv.capSmooth l (extra05_capAIdx Qv l)
    change (C.swarmParSubCap s ho hρ0 hρ).disc.framing sub24_baseAttPt.1 = _
    rw [← (C.swarmParSubCap s ho hρ0 hρ).disc.extMap_eq sub24_baseAttPt.1]
    exact C.swarm_parallel_coreMap_eq_v5 s ho hρ0 hρ basePointS1.1
  cases hk₁ : S1.kind k₁ j₁ with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk₁] at h₁
  | parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ hbasisA₁ _ =>
    cases hk₂ : S1.kind k₂ j₂ with
    | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk₂] at h₂
    | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hbasisA₂ _ =>
      obtain ⟨hl₁, _, hαe₁, _⟩ := S1.parTorus_eq_of_kind k₁ j₁ hk₁ h₁
      obtain ⟨hl₂, _, hαe₂, _⟩ := S1.parTorus_eq_of_kind k₂ j₂ hk₂ h₂
      have hl' : l₁ = l₂ := hl₁.symm.trans (hl.trans hl₂)
      have hα' : α₁ = α₂ := hαe₁.symm.trans (hα.trans hαe₂)
      have h1 := hbasisA₁ sub24_baseAttPt
      have h2 := hbasisA₂ sub24_baseAttPt
      rw [hcore_eq] at h1 h2
      have hpt : (S1.t k₁).torusMap j₁ (torusBasisAMap sub24_baseAttPt) =
          (S1.t k₂).torusMap j₂ (torusBasisAMap sub24_baseAttPt) := by rw [h1, h2, hl', hα']
      by_cases hk : k₁ = k₂
      · subst hk
        have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
        exact Set.disjoint_left.mp ((S1.t k₁).htor_pw hj)
          ⟨torusBasisAMap sub24_baseAttPt, sub24_torusBasisAMap_baseAtt_mem, rfl⟩
          ⟨torusBasisAMap sub24_baseAttPt, sub24_torusBasisAMap_baseAtt_mem, hpt.symm⟩
      · exact Set.disjoint_left.mp (S1.torus_pw_cross hk)
          (Set.mem_iUnion.mpr ⟨j₁, torusBasisAMap sub24_baseAttPt, sub24_torusBasisAMap_baseAtt_mem, rfl⟩)
          (Set.mem_iUnion.mpr ⟨j₂, torusBasisAMap sub24_baseAttPt, sub24_torusBasisAMap_baseAtt_mem, hpt.symm⟩)

/-- `sub24_baseCap0` inner `{‖u‖ ≤ 1/2}` agrees identically with `Qv.capSmooth`. -/
lemma sub24_baseCap0_inner_core_eq {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (α : Sub24BaseCapIdx Qv) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
    (sub24_baseCap0 outCaps α).disc.core u = (Qv.capSmooth α.1 (sub24_capIdx Qv α.1 α.2)).disc.core u := by
  rcases α with ⟨k, b⟩
  cases b
  · exact outCaps.toF3S2.clean.capA_inner_core_eq k u hu
  · exact outCaps.toF3S2.clean.capB_inner_core_eq k u hu

/-- `sub24_parCap0` inner `{‖u‖ ≤ 1/2}` agrees identically with `extra05E_combinedCapFamily`! -/
lemma sub24_parCap0_inner_core_eq_combined
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧
      |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
    (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core u =
      ((extra05E_combinedCapFamily hε S1 hOff).cap (Sum.inl c)).disc.core u := by
  rw [sub24_parCap0_core_eq]
  rcases c with ⟨x, b⟩
  cases b
  · have h1 := f3s2_outCapA_parSubCap_inner_eq_orig outCaps.toF3S2
      (S1.parTorusLabel x.1 x.2.1 x.2.2) (S1.parTorusSgn x.1 x.2.1 x.2.2)
      (S1.parTorusSgn x.1 x.2.1 x.2.2)
      (extra05E_abs_eight_le_half (S1.parTorus_bounds x.1 x.2.1 x.2.2).1)
      (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2
      (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2 u hu
    have hEq6 : -(3 / 4 * (8 * S1.parTorusAlpha x.1 x.2.1 x.2.2)) =
        -(6 * S1.parTorusAlpha x.1 x.2.1 x.2.2) := by ring
    change ((outCaps.toF3S2.clean.capA (S1.parTorusLabel x.1 x.2.1 x.2.2)).swarmParSubCap
        (S1.parTorusSgn x.1 x.2.1 x.2.2)
        (extra05E_abs_eight_le_half (S1.parTorus_bounds x.1 x.2.1 x.2.2).1)
        (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).disc.core u =
      ((Qv.capSmooth (S1.parTorusLabel x.1 x.2.1 x.2.2) (extra05_capAIdx Qv _)).swarmParSubCap
        (S1.parTorusSgn x.1 x.2.1 x.2.2)
        (by
          have h6 : |-(6 * S1.parTorusAlpha x.1 x.2.1 x.2.2)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
            linarith [(S1.parTorus_bounds x.1 x.2.1 x.2.2).1]
          exact h6)
        (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).disc.core u
    have hSub : ∀ (o₁ o₂ : ℝ) (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2), o₁ = o₂ →
        ((Qv.capSmooth (S1.parTorusLabel x.1 x.2.1 x.2.2) (extra05_capAIdx Qv _)).swarmParSubCap
          (S1.parTorusSgn x.1 x.2.1 x.2.2) ho₁
          (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).disc.core u =
        ((Qv.capSmooth (S1.parTorusLabel x.1 x.2.1 x.2.2) (extra05_capAIdx Qv _)).swarmParSubCap
          (S1.parTorusSgn x.1 x.2.1 x.2.2) ho₂
          (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).disc.core u := by
      rintro _ _ _ _ rfl; rfl
    exact h1.trans (hSub _ _ _ _ hEq6)
  · dsimp only [sub24_parCap0Raw, sub24_baseCap0, extra05E_combinedCapFamily,
      SwarmV5.SwarmSelectedParSubcapFamily.cap]
    simp only [Sum.elim_inl, outCaps.toF3S2.capB_eq_orig]
    rfl

/-- `sub24_baseCap0` inner `{‖u‖ ≤ 1/2}` agrees identically with `extra05E_combinedCapFamily` at `.inr`! -/
lemma sub24_baseCap0_inner_core_eq_combined
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧
      |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩)
    (α : Sub24BaseCapIdx Qv) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2) :
    (sub24_baseCap0 outCaps α).disc.core u =
      ((extra05E_combinedCapFamily hε S1 hOff).cap (Sum.inr α)).disc.core u := by
  rw [sub24_baseCap0_inner_core_eq outCaps α u hu]
  let C := Qv.capSmooth α.1 (sub24_capIdx Qv α.1 α.2)
  have h0_le : |(0 : ℝ)| ≤ 1 / 2 := by norm_num
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hρ1 : (1 / 32 : ℝ) ≤ 1 / 32 := le_rfl
  change C.disc.core u = (C.swarmParSubCap false h0_le hρ0 hρ1).disc.core u
  have h1 : (C.swarmParSubCap false h0_le hρ0 hρ1).disc.core u =
      C.disc.extMap (euc2ProdToEuc4 (swarmPuncDiskDiffeo2D.toEquiv u.1, SwarmV5.swarmCapOffset 0)) := by
    change (C.swarmParSubCap false h0_le hρ0 hρ1).disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [← (C.swarmParSubCap false h0_le hρ0 hρ1).disc.extMap_eq]
    exact C.swarm_parallel_coreMap_eq_v5 false h0_le hρ0 hρ1 u.1
  rw [h1]
  have h0 : SwarmV5.swarmCapOffset 0 = (0 : Euc 2) := by ext i; fin_cases i <;> simp [SwarmV5.swarmCapOffset]
  have hpd : swarmPuncDiskDiffeo2D.toEquiv u.1 = u.1 :=
    swarmPuncDiskDiffeo2D_eq_id_of_norm_le hu
  rw [h0, hpd]
  exact (C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

/-- Outer collar `(capA k).disc.framing p` (`1/2 ≤ ‖p.1‖`, `‖p.2‖ ≤ deltaInjA k`) NEVER meets the
inner half `{‖q.1‖ ≤ 1/2}` of ANY `Qv.capSmooth l b` (same or foreign label!). -/
private lemma sub24_capA_outer_disj_any_innerOrig
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (k l : Qv.Q.S.κ) (isB : Bool)
    (p q : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) (hq : ‖(q.1 : Euc 2)‖ < 1 / 2) :
    (outCaps.toF3S2.clean.capA k).disc.framing p ≠
      (Qv.capSmooth l (sub24_capIdx Qv l isB)).disc.framing q := by
  intro hEq
  by_cases hkl : k = l
  · subst hkl
    cases isB
    · by_cases h25 : ‖(p.1 : Euc 2)‖ ≤ 25 / 32
      · rw [outCaps.toF3S2.capA_outer_framing_eq k p hp] at hEq
        have heq_in := spOutA_ext_eq_inner (outCaps.toF3S2.epsA k)
          (z := handleToEuc4 (spOutA_qThin p))
          (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_qThin] using h25)
        rw [heq_in] at hEq
        let qf : StandardHandle :=
          (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
            rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
        have hmer : swarmMeridianAExt (euc2ProdToEuc4
            (euc4FstCLM (handleToEuc4 (spOutA_qThin p)),
             spOutA_flipW1 (euc4SndCLM (handleToEuc4 (spOutA_qThin p))))) =
            swarmModelMeridianA.framing qf := by
          rw [← swarmModelMeridianA.extMap_eq qf]
          change swarmMeridianAExt _ = swarmMeridianAExt _
          congr 1
        rw [hmer] at hEq
        exact hFull.cap_outer_meridian_disj k k false false q (Or.inr hq)
          ⟨_, ⟨qf, hp, rfl⟩, hEq⟩
      · push Not at h25
        exact Set.disjoint_left.mp (outCaps.capA_outer25_disj_innerOrig k)
          ⟨p, h25, rfl⟩ ⟨q, hq.le, hEq.symm⟩
    · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB k)
        ⟨p, hp, rfl⟩ ⟨q, by rw [outCaps.toF3S2.capB_eq_orig k]; exact hEq.symm⟩
  · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps k l hkl)
      ⟨p, hp, rfl⟩ (by
        cases isB
        · exact Or.inl ⟨q, hEq.symm⟩
        · exact Or.inr ⟨q, hEq.symm⟩)

/-- **Master Outer-Collar Disjointness (`sub24_combined_hit_lt_half`)**:
For the combined family `G = (C_par0, M_0)` indexed by `SwarmCombinedCapIdx S1`, EVERY off-diagonal
intersection `G a .core u = G b .core v` lies strictly inside `{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`! -/
theorem sub24_combined_hit_lt_half
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (a b : SwarmV5.SwarmCombinedCapIdx S1) (u v : ClosedD2)
    (hne : (a, u) ≠ (b, v))
    (hEq : (Sum.elim (fun c => (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core)
              (fun α => (sub24_baseCap0 outCaps α).disc.core) a) u =
           (Sum.elim (fun c => (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core)
              (fun α => (sub24_baseCap0 outCaps α).disc.core) b) v) :
    ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := by
  let hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧
      |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩ :=
    fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩
  let F := extra05E_combinedCapFamily hε S1 hOff
  let Gcore : SwarmV5.SwarmCombinedCapIdx S1 → ClosedD2 → M :=
    Sum.elim (fun c => (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core)
      (fun α => (sub24_baseCap0 outCaps α).disc.core)
  -- Express any `Gcore d w` as a handle point of `sub24_baseCap0 outCaps (lab d)` with preserved base norm!
  have hToHandle : ∀ (d : SwarmV5.SwarmCombinedCapIdx S1) (w : ClosedD2),
      ∃ p : StandardHandle,
        ‖(p.1 : Euc 2)‖ = ‖(w : Euc 2)‖ ∧
        (p.1 : Euc 2) = (match d with
          | Sum.inl _ => swarmPuncDiskDiffeo2D.toEquiv w.1
          | Sum.inr _ => w.1) ∧
        ((F.label d).2 = extra05_capAIdx Qv (F.label d).1 → ‖(p.2 : Euc 2)‖ ≤ outCaps.toF3S2.deltaInjA (F.label d).1) ∧
        (p.2 : Euc 2) 1 = (match d with
          | Sum.inl (x, false) => 8 * S1.parTorusAlpha x.1 x.2.1 x.2.2
          | Sum.inl (x, true) => -(8 * S1.parTorusAlpha x.1 x.2.1 x.2.2)
          | Sum.inr _ => 0) ∧
        Gcore d w = (sub24_baseCap0 outCaps ((F.label d).1, match d with | Sum.inl p => p.2 | Sum.inr p => p.2)).disc.framing p := by
    rintro (⟨x, isB⟩ | ⟨m, isB⟩) w
    · dsimp only [Gcore, Sum.elim_inl]
      rw [sub24_parCap0_core_eq]
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
      let o : ℝ := if isB then -(8 * α) else 8 * α
      have ho : |o| ≤ 1 / 2 := by
        cases isB
        · exact extra05E_abs_eight_le_half (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
      let p : StandardHandle :=
        (⟨swarmPuncDiskDiffeo2D.toEquiv w.1, by
            rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp w.2⟩,
         ⟨SwarmV5.swarmCapOffset o, by
            rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]; linarith⟩)
      refine ⟨p, norm_swarmPuncDiskDiffeo2D w.1, rfl, ?_, ?_, ?_⟩
      · intro hA
        have hnotB : isB = false := by
          cases isB
          · rfl
          · exfalso
            dsimp only [F, extra05E_combinedCapFamily, Sum.elim_inl, extra05_capAIdx, extra05_capBIdx] at hA
            cases hA
        subst hnotB
        change ‖SwarmV5.swarmCapOffset (8 * α)‖ ≤ outCaps.toF3S2.deltaInjA l
        rw [SwarmV5.swarmCapOffset_norm]
        have h1 := (hOff x).1
        have h2 := hεA l
        have h3 := outCaps.toF3S2.deltaInjA_pos l
        linarith
      · dsimp only [p, o]; cases isB <;> simp [SwarmV5.swarmCapOffset, Matrix.cons_val_one, α]
      · dsimp only [sub24_parCap0Raw]
        change ((sub24_baseCap0 outCaps (l, isB)).swarmParSubCap
            (S1.parTorusSgn x.1 x.2.1 x.2.2) ho
            (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).disc.framing
          (w, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (sub24_baseCap0 outCaps (l, isB)).disc.framing p
        rw [← ((sub24_baseCap0 outCaps (l, isB)).swarmParSubCap
            (S1.parTorusSgn x.1 x.2.1 x.2.2) ho
            (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2).disc.extMap_eq]
        exact ((sub24_baseCap0 outCaps (l, isB)).swarm_parallel_coreMap_eq_v5
            (S1.parTorusSgn x.1 x.2.1 x.2.2) ho
            (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1 (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2 w.1).trans
          ((sub24_baseCap0 outCaps (l, isB)).disc.extMap_eq p)
    · refine ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, rfl, fun _ => by
        change ‖(0 : Euc 2)‖ ≤ _; rw [norm_zero]; exact (outCaps.toF3S2.deltaInjA_pos m).le, rfl, rfl⟩
  -- For any `d`, `Gcore d w` for `‖w‖ < 1/2` is an inner handle point of `Qv.capSmooth (F.label d)`.
  have hInnerOrig : ∀ (d : SwarmV5.SwarmCombinedCapIdx S1) (w : ClosedD2), ‖(w : Euc 2)‖ < 1 / 2 →
      ∃ q : StandardHandle, ‖(q.1 : Euc 2)‖ < 1 / 2 ∧
        Gcore d w = (Qv.capSmooth (F.label d).1 (F.label d).2).disc.framing q := by
    intro d w hw
    have hEqF : Gcore d w = (F.cap d).disc.core w := by
      cases d with
      | inl c => exact sub24_parCap0_inner_core_eq_combined outCaps hε S1 hOff hG_eq hB_A hB_B c w hw.le
      | inr α => exact sub24_baseCap0_inner_core_eq_combined outCaps hε S1 hOff α w hw.le
    obtain ⟨e, _, hfr, hnorm, _, _⟩ :=
      (Qv.capSmooth (F.label d).1 (F.label d).2).swarmParSubCap_handle_control_v5
        (F.sgn d) (F.offset_le d) (F.width_pos d) (F.width_le d)
    refine ⟨e (w, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [hnorm]; exact hw, ?_⟩
    rw [hEqF]; exact hfr (w, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Helper: prove `‖u‖ < 1/2` from `(a, u) ≠ (b, v)` and `Gcore a u = Gcore b v`.
  have hOneSide : ∀ (a b : SwarmV5.SwarmCombinedCapIdx S1) (u v : ClosedD2),
      (a, u) ≠ (b, v) → Gcore a u = Gcore b v → ‖(u : Euc 2)‖ < 1 / 2 := by
    intro a b u v hne hE
    have hD_bool (d : SwarmV5.SwarmCombinedCapIdx S1) :
        (F.label d).2 = sub24_capIdx Qv (F.label d).1 (match d with | Sum.inl p => p.2 | Sum.inr p => p.2) := by
      rcases d with ⟨x, b⟩ | ⟨m, b⟩ <;> cases b <;> rfl
    cases haB : (match a with | Sum.inl p => p.2 | Sum.inr p => p.2)
    · -- `a` is an A-cap (`capA l_a`)
      by_contra hu_not; have hu_ge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hu_not
      obtain ⟨pa, hpa_n, hpa_f, hpa_del, hpa_o, hpa_eq⟩ := hToHandle a u
      have hpa_ge : (1 / 2 : ℝ) ≤ ‖(pa.1 : Euc 2)‖ := by rw [hpa_n]; exact hu_ge
      rw [haB] at hpa_eq
      have hpa_eq' : Gcore a u = (outCaps.toF3S2.clean.capA (F.label a).1).disc.framing pa := hpa_eq
      have hpa_d : ‖(pa.2 : Euc 2)‖ ≤ outCaps.toF3S2.deltaInjA (F.label a).1 :=
        hpa_del (by rw [hD_bool a, haB]; rfl)
      by_cases hv_lt : ‖(v : Euc 2)‖ < 1 / 2
      · obtain ⟨qb, hqb_lt, hqb_eq⟩ := hInnerOrig b v hv_lt
        rw [hpa_eq', hqb_eq, hD_bool b] at hE
        exact sub24_capA_outer_disj_any_innerOrig hFull outCaps (F.label a).1 (F.label b).1 _ pa qb hpa_ge hqb_lt hE
      · have hv_ge : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ := not_lt.mp hv_lt
        obtain ⟨pb, hpb_n, hpb_f, hpb_del, hpb_o, hpb_eq⟩ := hToHandle b v
        have hpb_ge : (1 / 2 : ℝ) ≤ ‖(pb.1 : Euc 2)‖ := by rw [hpb_n]; exact hv_ge
        cases hbB : (match b with | Sum.inl p => p.2 | Sum.inr p => p.2)
        · -- `b` is also an A-cap (`capA l_b`)
          rw [hbB] at hpb_eq
          have hpb_eq' : Gcore b v = (outCaps.toF3S2.clean.capA (F.label b).1).disc.framing pb := hpb_eq
          rw [hpa_eq', hpb_eq'] at hE
          by_cases hlab : (F.label a).1 = (F.label b).1
          · rw [← hlab] at hE
            have hpb_d : ‖(pb.2 : Euc 2)‖ ≤ outCaps.toF3S2.deltaInjA (F.label a).1 := by
              rw [hlab]; exact hpb_del (by rw [hD_bool b, hbB]; rfl)
            have hpab : pa = pb := outCaps.toF3S2.capA_outer_injOn (F.label a).1 ⟨hpa_ge, hpa_d⟩ ⟨hpb_ge, hpb_d⟩ hE
            have ho_eq : (pa.2 : Euc 2) 1 = (pb.2 : Euc 2) 1 := by rw [hpab]
            have hfst_eq : (pa.1 : Euc 2) = (pb.1 : Euc 2) := by rw [hpab]
            rw [hpa_o, hpb_o] at ho_eq
            rw [hpa_f, hpb_f] at hfst_eq
            rcases a with ⟨xa, ba⟩ | ⟨ma, ba⟩ <;> rcases b with ⟨xb, bb⟩ | ⟨mb, bb⟩
            · simp only at haB hbB; subst haB; subst hbB
              by_cases hx : xa = xb
              · subst hx
                exact hne (by rw [Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective hfst_eq)])
              · exact sub24_stage1_parTorus_alpha_ne S1 hx hlab (by linarith)
            · simp only at haB hbB; subst haB; subst hbB
              have hpos := (hClear.1 xa).1; linarith
            · simp only at haB hbB; subst haB; subst hbB
              have hpos := (hClear.1 xb).1; linarith
            · simp only at haB hbB; subst haB; subst hbB
              have hmeq : ma = mb := hlab; subst hmeq
              exact hne (by rw [Subtype.ext hfst_eq])
          · exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hlab)
              (outCaps.toF3S2.capA_outer_mem_imgBall (F.label a).1 pa hpa_ge)
              (hE ▸ outCaps.toF3S2.capA_outer_mem_imgBall (F.label b).1 pb hpb_ge)
        · -- `b` is a B-cap (`capB l_b = Qv.capSmooth l_b B`)
          rw [hbB] at hpb_eq
          have hpb_eq' : Gcore b v = (outCaps.toF3S2.clean.capB (F.label b).1).disc.framing pb := hpb_eq
          rw [hpa_eq', hpb_eq'] at hE
          by_cases hlab : (F.label a).1 = (F.label b).1
          · rw [← hlab] at hE
            exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB (F.label a).1)
              ⟨pa, hpa_ge, rfl⟩ ⟨pb, hE.symm⟩
          · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps (F.label a).1 (F.label b).1 hlab)
              ⟨pa, hpa_ge, rfl⟩ (Or.inr ⟨pb, by rw [← outCaps.toF3S2.capB_eq_orig]; exact hE.symm⟩)
    · -- `a` is a B-cap (`capB l_a = Qv.capSmooth l_a B`)
      by_contra hu_not; have hu_ge : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖ := not_lt.mp hu_not
      obtain ⟨pa, hpa_n, hpa_f, _, hpa_o, hpa_eq⟩ := hToHandle a u
      have hpa_ge : (1 / 2 : ℝ) ≤ ‖(pa.1 : Euc 2)‖ := by rw [hpa_n]; exact hu_ge
      rw [haB] at hpa_eq
      have hpa_eq' : Gcore a u = (Qv.capSmooth (F.label a).1 (extra05_capBIdx Qv (F.label a).1)).disc.framing pa := by
        rw [← outCaps.toF3S2.capB_eq_orig]; exact hpa_eq
      have hpa_mer : (Qv.capSmooth (F.label a).1 (extra05_capBIdx Qv (F.label a).1)).disc.framing pa =
          (Qv.Q.cornerChart (F.label a).1).chart.scaledEmbed (swarmModelMeridianB.framing pa) := by
        rw [← outCaps.toF3S2.capB_eq_orig]; exact outCaps.toF3S2.clean.capB_outer_eq _ pa hpa_ge
      by_cases hv_lt : ‖(v : Euc 2)‖ < 1 / 2
      · obtain ⟨qb, hqb_lt, hqb_eq⟩ := hInnerOrig b v hv_lt
        rw [hpa_eq', hpa_mer, hqb_eq, hD_bool b] at hE
        exact hFull.cap_outer_meridian_disj (F.label b).1 (F.label a).1 _ true qb (Or.inr hqb_lt)
          ⟨_, ⟨pa, hpa_ge, rfl⟩, hE⟩
      · have hv_ge : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ := not_lt.mp hv_lt
        obtain ⟨pb, hpb_n, hpb_f, _, hpb_o, hpb_eq⟩ := hToHandle b v
        have hpb_ge : (1 / 2 : ℝ) ≤ ‖(pb.1 : Euc 2)‖ := by rw [hpb_n]; exact hv_ge
        cases hbB : (match b with | Sum.inl p => p.2 | Sum.inr p => p.2)
        · -- `b` is an A-cap: symmetric to above!
          rw [hbB] at hpb_eq
          have hpb_eq' : Gcore b v = (outCaps.toF3S2.clean.capA (F.label b).1).disc.framing pb := hpb_eq
          rw [hpa_eq', hpb_eq'] at hE
          by_cases hlab : (F.label a).1 = (F.label b).1
          · rw [hlab] at hE
            exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_ownCapB (F.label b).1)
              ⟨pb, hpb_ge, rfl⟩ ⟨pa, by rw [outCaps.toF3S2.capB_eq_orig]; exact hE⟩
          · exact Set.disjoint_left.mp (outCaps.toF3S2.capA_outer_disj_foreignCaps (F.label b).1 (F.label a).1 (Ne.symm hlab))
              ⟨pb, hpb_ge, rfl⟩ (Or.inr ⟨pa, hE⟩)
        · -- `b` is also a B-cap: both equal `scaledEmbed (swarmModelMeridianB.framing ...)`!
          rw [hbB] at hpb_eq
          have hpb_eq' : Gcore b v = (Qv.capSmooth (F.label b).1 (extra05_capBIdx Qv (F.label b).1)).disc.framing pb := by
            rw [← outCaps.toF3S2.capB_eq_orig]; exact hpb_eq
          have hpb_mer : (Qv.capSmooth (F.label b).1 (extra05_capBIdx Qv (F.label b).1)).disc.framing pb =
              (Qv.Q.cornerChart (F.label b).1).chart.scaledEmbed (swarmModelMeridianB.framing pb) := by
            rw [← outCaps.toF3S2.capB_eq_orig]; exact outCaps.toF3S2.clean.capB_outer_eq _ pb hpb_ge
          rw [hpa_eq', hpa_mer, hpb_eq', hpb_mer] at hE
          by_cases hlab : (F.label a).1 = (F.label b).1
          · rw [← hlab] at hE
            have hInj4 := (Qv.Q.cornerChart (F.label a).1).chart.scaledEmbed_injOn (Qv.Q.cornerChart (F.label a).1).scale_four.le
            have hpa4 : swarmModelMeridianB.framing pa ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 pa)
            have hpb4 : swarmModelMeridianB.framing pb ∈ Metric.closedBall (0 : Euc4) 4 :=
              Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 pb)
            have hpab : pa = pb := swarmMeridianB_handle_injective (hInj4 hpa4 hpb4 hE)
            have ho_eq : (pa.2 : Euc 2) 1 = (pb.2 : Euc 2) 1 := by rw [hpab]
            have hfst_eq : (pa.1 : Euc 2) = (pb.1 : Euc 2) := by rw [hpab]
            rw [hpa_o, hpb_o] at ho_eq
            rw [hpa_f, hpb_f] at hfst_eq
            rcases a with ⟨xa, ba⟩ | ⟨ma, ba⟩ <;> rcases b with ⟨xb, bb⟩ | ⟨mb, bb⟩
            · simp only at haB hbB; subst haB; subst hbB
              by_cases hx : xa = xb
              · subst hx
                exact hne (by rw [Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective hfst_eq)])
              · exact sub24_stage1_parTorus_alpha_ne S1 hx hlab (by linarith)
            · simp only at haB hbB; subst haB; subst hbB
              have hpos := (hClear.1 xa).1; linarith
            · simp only at haB hbB; subst haB; subst hbB
              have hpos := (hClear.1 xb).1; linarith
            · simp only at haB hbB; subst haB; subst hbB
              have hmeq : ma = mb := hlab; subst hmeq
              exact hne (by rw [Subtype.ext hfst_eq])
          · have hma : (Qv.Q.cornerChart (F.label a).1).chart.scaledEmbed (swarmModelMeridianB.framing pa) ∈
                (Qv.Q.cornerChart (F.label a).1).chart.imgBall :=
              (Qv.Q.cornerChart (F.label a).1).chart.scaledEmbed_subset_imgBall
                (Qv.Q.cornerChart (F.label a).1).scale_four.le
                ⟨_, Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 pa), rfl⟩
            have hmb : (Qv.Q.cornerChart (F.label b).1).chart.scaledEmbed (swarmModelMeridianB.framing pb) ∈
                (Qv.Q.cornerChart (F.label b).1).chart.imgBall :=
              (Qv.Q.cornerChart (F.label b).1).chart.scaledEmbed_subset_imgBall
                (Qv.Q.cornerChart (F.label b).1).scale_four.le
                ⟨_, Metric.ball_subset_closedBall (SwarmV5Geom.swarmModelMeridianB_subset_ball4 pb), rfl⟩
            exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hlab) hma (hE ▸ hmb)
  have hGeq : Gcore a u = Gcore b v := by cases a <;> cases b <;> exact hEq
  exact ⟨hOneSide a b u v hne hGeq, hOneSide b a v u hne.symm hGeq.symm⟩

/-- `sub24_parCap0` framing for `c₁` is 100% disjoint from the attaching boundary of `c₂` (`c₁ ≠ c₂`). -/
theorem sub24_parCap0_framing_disj_other_bdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    {c₁ c₂ : Sub24ParCapIdx S1} (hne : c₁ ≠ c₂) :
    Disjoint (Set.range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c₁).disc.framing)
      (Set.range (sub24_parCapBdry S1 hG_eq c₂).map) := by
  rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hqEq⟩
  by_cases hp1 : ‖(p.1 : Euc 2)‖ = 1
  · let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    have h1 := (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c₁).disc.agrees_boundary pa
    -- Both lie on Stage-1 torus boundaries!
    have hMem (c : Sub24ParCapIdx S1) (a : attachingRegion) :
        (sub24_parCapBdry S1 hG_eq c).map a =
          (S1.t c.1.1).torusMap c.1.2.1 (if c.2 then torusBasisBMap a else torusBasisAMap a) ∧
        (if c.2 then torusBasisBMap a else torusBasisAMap a) ∈ modelPuncturedTorus4D := by
      cases hc : c.2
      · simp only [sub24_parCapBdry, hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hB_A c.1.1 c.1.2.1 a, sub24_torusBasisAMap_mem a⟩
      · simp only [sub24_parCapBdry, hc, ↓reduceIte]
        exact ⟨hB_B c.1.1 c.1.2.1 a, sub24_torusBasisBMap_mem a⟩
    obtain ⟨hm1, hmt1⟩ := hMem c₁ pa
    obtain ⟨hm2, hmt2⟩ := hMem c₂ q
    have hEqT : (S1.t c₁.1.1).torusMap c₁.1.2.1 (if c₁.2 then torusBasisBMap pa else torusBasisAMap pa) =
        (S1.t c₂.1.1).torusMap c₂.1.2.1 (if c₂.2 then torusBasisBMap q else torusBasisAMap q) :=
      hm1.symm.trans (h1.symm.trans (hqEq.symm.trans hm2))
    by_cases hk : c₁.1.1 = c₂.1.1
    · rcases c₁ with ⟨⟨k₁, j₁, hp₁⟩, b₁⟩; rcases c₂ with ⟨⟨k₂, j₂, hp₂⟩, b₂⟩
      dsimp only at hk; subst hk
      by_cases hj : j₁ = j₂
      · subst hj
        have hb : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
        have hzeq := (S1.t k₁).htor_inj j₁ hmt1 hmt2 hEqT
        cases b₁ <;> cases b₂
        · exact hb rfl
        · exact Set.disjoint_left.mp sub24_torusBasisA_disj_basisB ⟨pa, rfl⟩ ⟨q, hzeq.symm⟩
        · exact Set.disjoint_left.mp sub24_torusBasisA_disj_basisB ⟨q, rfl⟩ ⟨pa, hzeq⟩
        · exact hb rfl
      · exact Set.disjoint_left.mp ((S1.t k₁).htor_pw hj) ⟨_, hmt1, rfl⟩ ⟨_, hmt2, hEqT.symm⟩
    · exact Set.disjoint_left.mp (S1.torus_pw_cross hk)
        (Set.mem_iUnion.mpr ⟨c₁.1.2.1, _, hmt1, rfl⟩)
        (Set.mem_iUnion.mpr ⟨c₂.1.2.1, _, hmt2, hEqT.symm⟩)
  · -- `‖p.1‖ < 1`: `C_par0 c₁` maps `OpenD2` outside ALL `body.thickening m`!
    have hpOpen : (p.1 : Euc 2) ∈ OpenD2 :=
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1)
    let l₁ := S1.parTorusLabel c₁.1.1 c₁.1.2.1 c₁.1.2.2
    let l₂ := S1.parTorusLabel c₂.1.1 c₂.1.2.1 c₂.1.2.2
    have hho2 : |(if c₂.2 then -(8 * S1.parTorusAlpha c₂.1.1 c₂.1.2.1 c₂.1.2.2)
        else 8 * S1.parTorusAlpha c₂.1.1 c₂.1.2.1 c₂.1.2.2)| ≤ 1 / 2 := by
      cases c₂.2
      · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c₂.1.1 c₂.1.2.1 c₂.1.2.2).1
      · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c₂.1.1 c₂.1.2.1 c₂.1.2.2).1
    have hho1 : |(if c₁.2 then -(8 * S1.parTorusAlpha c₁.1.1 c₁.1.2.1 c₁.1.2.2)
        else 8 * S1.parTorusAlpha c₁.1.1 c₁.1.2.1 c₁.1.2.2)| ≤ 1 / 2 := by
      cases c₁.2
      · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c₁.1.1 c₁.1.2.1 c₁.1.2.2).1
      · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c₁.1.1 c₁.1.2.1 c₁.1.2.2).1
    have hq_in_body : (sub24_parCapBdry S1 hG_eq c₂).map q ∈
        (Qv.Q.transverseSurface l₂).body.thickening := by
      have hqfr := (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c₂).disc.agrees_boundary q
      rw [← hqfr, sub24_parCap0_framing_eq]
      obtain ⟨e₂, _, hfr₂, hnorm₂, _, _⟩ :=
        (sub24_baseCap0 outCaps (l₂, c₂.2)).swarmParSubCap_handle_control_v5
          (S1.parTorusSgn c₂.1.1 c₂.1.2.1 c₂.1.2.2) hho2
          (S1.parTorus_bounds c₂.1.1 c₂.1.2.1 c₂.1.2.2).2.1
          (S1.parTorus_bounds c₂.1.1 c₂.1.2.1 c₂.1.2.2).2.2
      change (sub24_parCap0Raw outCaps S1 c₂).disc.framing q.1 ∈ _
      rw [show (sub24_parCap0Raw outCaps S1 c₂).disc.framing q.1 =
          (sub24_baseCap0 outCaps (l₂, c₂.2)).disc.framing (e₂ q.1) from hfr₂ q.1]
      have hq1_norm : ‖((e₂ q.1).1 : Euc 2)‖ = 1 := (hnorm₂ q.1).trans (mem_sphere_zero_iff_norm.mp q.2)
      let qa : attachingRegion := ⟨e₂ q.1, mem_sphere_zero_iff_norm.mpr hq1_norm⟩
      rw [(sub24_baseCap0 outCaps (l₂, c₂.2)).disc.agrees_boundary qa]
      cases hc2 : c₂.2
      · exact (Qv.Q.transverseSurface l₂).body.basisA_subset _ ⟨qa, rfl⟩
      · exact (Qv.Q.transverseSurface l₂).body.basisB_subset _ ⟨qa, rfl⟩
    rw [sub24_parCap0_framing_eq] at hqEq
    obtain ⟨e₁, _, hfr₁, hnorm₁, _, _⟩ :=
      (sub24_baseCap0 outCaps (l₁, c₁.2)).swarmParSubCap_handle_control_v5
        (S1.parTorusSgn c₁.1.1 c₁.1.2.1 c₁.1.2.2) hho1
        (S1.parTorus_bounds c₁.1.1 c₁.1.2.1 c₁.1.2.2).2.1
        (S1.parTorus_bounds c₁.1.1 c₁.1.2.1 c₁.1.2.2).2.2
    have hp_eq : (sub24_parCap0Raw outCaps S1 c₁).disc.framing p =
        (sub24_baseCap0 outCaps (l₁, c₁.2)).disc.framing (e₁ p) := hfr₁ p
    have he1_open : ((e₁ p).1 : Euc 2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff, hnorm₁]; exact mem_ball_zero_iff.mp hpOpen
    have hq_eq_e1 : (sub24_parCapBdry S1 hG_eq c₂).map q = (sub24_baseCap0 outCaps (l₁, c₁.2)).disc.framing (e₁ p) :=
      hqEq.trans hp_eq
    rw [hq_eq_e1] at hq_in_body
    by_cases hl : l₁ = l₂
    · rw [← hl] at hq_in_body
      cases hc1 : c₁.2
      · rw [hc1] at hq_in_body
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_open_disj_own_body l₁) ⟨e₁ p, he1_open, rfl⟩ hq_in_body
      · rw [hc1] at hq_in_body
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_open_disj_own_body l₁) ⟨e₁ p, he1_open, rfl⟩ hq_in_body
    · cases hc1 : c₁.2
      · rw [hc1] at hq_in_body
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capA_disj_foreign_body l₁ l₂ hl) ⟨e₁ p, rfl⟩ hq_in_body
      · rw [hc1] at hq_in_body
        exact Set.disjoint_left.mp (outCaps.toF3S2.clean.capB_disj_foreign_body l₁ l₂ hl) ⟨e₁ p, rfl⟩ hq_in_body

omit [SecondCountableTopology M] in
/-- Any `SmoothCap4D b` whose 4D framing range lies inside `D`'s framing range sends every open
core point `u ∈ OpenD2` into `D.disc.framing '' {p | p.1 ∈ OpenD2}`. -/
lemma sub24_open_core_subset_of_framing_subset
    {K_b : Set M} {b : FramedDiskBoundary M K_b} {D' D : SmoothCap4D b}
    (hsub : Set.range D'.disc.framing ⊆ Set.range D.disc.framing) :
    D'.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨q, hq⟩ := hsub (D'.disc.range_core_subset ⟨u, rfl⟩)
  refine ⟨q, ?_, hq⟩
  by_contra hnot
  have hq1 : ‖(q.1 : Euc 2)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp q.1.2)
      (le_of_not_gt fun h => hnot (mem_ball_zero_iff.mpr h))
  let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
  exact Set.disjoint_left.mp D'.open_disj_bdy
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
    ⟨qa, (D.disc.agrees_boundary qa).symm.trans hq⟩

/-- Full open-framing clearances and global external clearances of `sub24_parCap0`. -/
theorem sub24_parCap0_clearances
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (c : Sub24ParCapIdx S1) :
    let D0 := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c
    HasControlDiameter r (sub24_r1PreSlab2 η_fill) (Set.range D0.disc.framing) ∧
    (∀ m, Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((S1.T m).stage.toThickened.thickening)) ∧
    Disjoint (Set.range D0.disc.framing) (SwarmV5Close.v5cStage1ExtObstacle S1 c.1.1) ∧
    Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (extra05_bodyAndNeckSlabObs Qv) ∧
    Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (v0Stage4Obs Qv) ∧
    (∀ m, Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) := by
  intro D0
  let l := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
  let α := S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2
  let ρ := S1.parTorusRho c.1.1 c.1.2.1 c.1.2.2
  have hho : |(if c.2 then -(8 * α) else 8 * α)| ≤ 1 / 2 := by
    cases c.2
    · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
    · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
  obtain ⟨e, _, hfr, hnorm, _, _⟩ :=
    (sub24_baseCap0 outCaps (l, c.2)).swarmParSubCap_handle_control_v5
      (S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2) hho
      (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.1
      (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.2
  have hD0_fr (p : StandardHandle) :
      D0.disc.framing p = (sub24_baseCap0 outCaps (l, c.2)).disc.framing (e p) := by
    change (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing p = _
    rw [sub24_parCap0_framing_eq]; exact hfr p
  have hD0_sub_base : Set.range D0.disc.framing ⊆ Set.range (sub24_baseCap0 outCaps (l, c.2)).disc.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨e p, (hD0_fr p).symm⟩
  have hD0_sub_car : Set.range D0.disc.framing ⊆ outCaps.toF3S2.clean.carrierUnion :=
    hD0_sub_base.trans fun _ hx => Set.mem_iUnion.mpr ⟨l, by
      cases hc : c.2
      · rw [hc] at hx; exact Or.inl hx
      · rw [hc] at hx; exact Or.inr hx⟩
  have hD0_open_sub : D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      (sub24_baseCap0 outCaps (l, c.2)).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨e p, ?_, (hD0_fr p).symm⟩
    change ((e p).1 : Euc 2) ∈ OpenD2
    rw [mem_ball_zero_iff, hnorm]; exact mem_ball_zero_iff.mp hp
  have hBase_open_disj_bp (m : Qv.Q.S.κ) :
      Disjoint ((sub24_baseCap0 outCaps (l, c.2)).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
        ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) := by
    refine Disjoint.union_right ?_ ?_
    · by_cases hlm : l = m
      · subst hlm
        cases hc : c.2 <;> simp only [sub24_baseCap0]
        · exact outCaps.toF3S2.clean.capA_open_disj_own_body l
        · exact outCaps.toF3S2.clean.capB_open_disj_own_body l
      · cases hc : c.2 <;> simp only [sub24_baseCap0]
        · exact (outCaps.toF3S2.clean.capA_disj_foreign_body l m hlm).mono_left (Set.image_subset_range _ _)
        · exact (outCaps.toF3S2.clean.capB_disj_foreign_body l m hlm).mono_left (Set.image_subset_range _ _)
    · cases hc : c.2 <;> simp only [sub24_baseCap0]
      · exact (outCaps.toF3S2.clean.capA_disj_punc l m).mono_left (Set.image_subset_range _ _)
      · exact (outCaps.toF3S2.clean.capB_disj_punc l m).mono_left (Set.image_subset_range _ _)
  have hD0_open_disj_bp (m : Qv.Q.S.κ) :
      Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) :=
    (hBase_open_disj_bp m).mono_left hD0_open_sub
  have hD0_open_disj_ns (m : Qv.Q.S.κ) :
      Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    cases hc : c.2
    · refine (outCaps.toF3S2.clean.capA_open_disj_exactNeckAndSlab l m).mono_left ?_
      rw [hc] at hD0_open_sub; exact hD0_open_sub
    · have h1 := outCaps.toF3S2.clean.capB_parSubCap_disj_exactNeckAndSlab l m
        (S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2) (hClear.1 c.1).1 (hClear.1 c.1).2.1
        (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.1 (hClear.1 c.1).2.2.1
      refine h1.mono_left ((Set.image_subset_range _ _).trans ?_)
      rintro _ ⟨p, rfl⟩
      refine ⟨p, ?_⟩
      dsimp only [D0]
      rw [sub24_parCap0_framing_eq]
      dsimp only [sub24_parCap0Raw]
      cases c with | mk cx cb =>
        simp only at hc; subst hc; rfl
  have hD0_open_disj_stage1 (m : Qv.Q.S.κ) :
      Disjoint (D0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((S1.T m).stage.toThickened.thickening) := by
    rw [S1.stage1_thickening_eq m]
    refine Disjoint.union_right
      ((hClear.2.2.2.2.1 m).symm.mono_left ((Set.image_subset_range _ _).trans hD0_sub_car))
      (disjoint_iUnion_right.mpr fun j => ?_)
    have hkj := hClear.2.2.2.1 m j
    cases hk : S1.kind m j with
    | localFill =>
      rw [hk] at hkj
      exact hkj.2.symm.mono_left ((Set.image_subset_range _ _).trans
        (hD0_sub_car.trans (subset_union_left.trans subset_union_left)))
    | parallelTorus l' sgn' α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hkj
      rcases hkj with ⟨K_n, _, hsub, hdisjKn⟩
      refine (Disjoint.union_right
        (hdisjKn.symm.mono_left ((Set.image_subset_range _ _).trans
          (hD0_sub_car.trans (subset_union_left.trans subset_union_left))))
        ((hD0_open_disj_bp l').mono_right
          (SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ0' hρ').subset_body_union_puncture)).mono_right hsub
  have hD0_disj_collar (m : Qv.Q.S.κ) :
      Disjoint (Set.range D0.disc.framing) (Set.range (Qv.Q.S.outerCollar m).collarMap) := by
    refine Disjoint.mono_left hD0_sub_base ?_
    cases hc : c.2 <;> simp only [sub24_baseCap0]
    · exact outCaps.toF3S2.clean.capA_disj_collar l m
    · exact outCaps.toF3S2.clean.capB_disj_collar l m
  refine ⟨?_, hD0_open_disj_stage1, ?_, ?_, ?_, ?_⟩
  · have hSmallBase : HasControlDiameter r (sub24_r1PreSlab2 η_fill)
        (Set.range (sub24_baseCap0 outCaps (l, c.2)).disc.framing) := by
      cases hc : c.2 <;> simp only [sub24_baseCap0]
      · exact outCaps.capA_small_preSlab2 l
      · exact outCaps.capB_small_preSlab2 l
    exact hSmallBase.mono hD0_sub_base
  · -- `Disjoint (Set.range D0.disc.framing) (v5cStage1ExtObstacle S1 c.1.1)`
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · refine disjoint_iUnion_right.mpr fun ⟨m, hmk⟩ => ?_
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hm
      by_cases hp1 : ‖(p.1 : Euc 2)‖ = 1
      · let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have h1 := D0.disc.agrees_boundary pa
        have hmem_k : D0.disc.framing p ∈ (S1.T c.1.1).stage.toThickened.thickening := by
          rw [h1]
          cases hc : c.2
          · simp only [sub24_parCapBdry, hc, Bool.false_eq_true, ↓reduceIte]
            exact (S1.T c.1.1).stage.toThickened.basisA_subset _ ⟨pa, rfl⟩
          · simp only [sub24_parCapBdry, hc, ↓reduceIte]
            exact (S1.T c.1.1).stage.toThickened.basisB_subset _ ⟨pa, rfl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hmk.symm) hmem_k hm
      · have hpOpen : (p.1 : Euc 2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1)
        exact Set.disjoint_left.mp (hD0_open_disj_stage1 m) ⟨p, hpOpen, rfl⟩ hm
    · refine disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun j₂ => ?_
      have hkj := hClear.2.2.2.1 k₂ j₂
      cases hk : S1.kind k₂ j₂ with
      | localFill =>
        rw [hk] at hkj
        exact hkj.1.symm.mono_left (hD0_sub_car.trans (subset_union_left.trans subset_union_left))
      | parallelTorus => exact Set.disjoint_empty _
    · exact (hD0_disj_collar c.1.1).mono_right (Set.image_subset_range _ _)
    · exact disjoint_iUnion_right.mpr fun m => hD0_disj_collar m.1
  · -- `Disjoint (D0.disc.framing '' OpenD2) (extra05_bodyAndNeckSlabObs Qv)`
    refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr hD0_open_disj_ns)
    refine Disjoint.union_right (Disjoint.union_right
      (D0.disc.disjoint_K.mono_left (Set.image_subset_range _ _))
      (disjoint_iUnion_right.mpr fun m =>
        ((hD0_disj_collar m).mono_left (Set.image_subset_range _ _)).mono_right (Set.image_subset_range _ _)))
      (disjoint_iUnion_right.mpr hD0_open_disj_bp)
  · -- `Disjoint (D0.disc.framing '' OpenD2) (v0Stage4Obs Qv)`
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (D0.disc.disjoint_K.mono_left (Set.image_subset_range _ _))
      (disjoint_iUnion_right.mpr fun m =>
        ((hD0_disj_collar m).mono_left (Set.image_subset_range _ _)).mono_right (Set.image_subset_range _ _)))
      (disjoint_iUnion_right.mpr fun m =>
        (hD0_open_disj_bp m).mono_right (Set.union_subset
          ((Qv.Q.transverseSurface m).body.basisA_subset _ |>.trans subset_union_left)
          ((Qv.Q.transverseSurface m).body.basisB_subset _ |>.trans subset_union_left))))
      (disjoint_iUnion_right.mpr hD0_open_disj_ns)
  · -- `Disjoint (D0.disc.framing '' OpenD2) (scaledEmbed '' v0ModelArchedCrescent)`
    intro m
    exact (hD0_open_disj_bp m).mono_right (extra05E_crescent_sub_body_union_punc Qv hLift m)

/-- Local finiteness of both `M_0` and `C_par0` families. -/
theorem sub24_lf_base_and_parCaps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p)) :
    LocallyFinite (fun α : Sub24BaseCapIdx Qv => Set.range (sub24_baseCap0 outCaps α).disc.framing) ∧
    LocallyFinite (fun c : Sub24ParCapIdx S1 => Set.range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hLF_k : LocallyFinite (fun k : Qv.Q.S.κ =>
      Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
      Set.range (outCaps.toF3S2.clean.capB k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic (sub24_r1PreSlab2 η_fill) R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    rcases hx with hA | hB
    · let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map sub24_baseAttPt
      have hy_A : y ∈ Set.range (outCaps.toF3S2.clean.capA k).disc.framing :=
        ⟨sub24_baseAttPt.1, (outCaps.toF3S2.clean.capA k).disc.agrees_boundary sub24_baseAttPt⟩
      have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
        Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ ⟨sub24_baseAttPt, rfl⟩))
      have hd : |(r x).1 - (r y).1| ≤ L := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (outCaps.capA_small_preSlab2 k x hA y hy_A).le.trans (hL _ hxr)
      exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
    · let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map sub24_baseAttPt
      have hy_B : y ∈ Set.range (outCaps.toF3S2.clean.capB k).disc.framing :=
        ⟨sub24_baseAttPt.1, (outCaps.toF3S2.clean.capB k).disc.agrees_boundary sub24_baseAttPt⟩
      have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
        Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨sub24_baseAttPt, rfl⟩))
      have hd : |(r x).1 - (r y).1| ≤ L := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (outCaps.capB_small_preSlab2 k x hB y hy_B).le.trans (hL _ hxr)
      exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  have hLF_base : LocallyFinite (fun α : Sub24BaseCapIdx Qv => Set.range (sub24_baseCap0 outCaps α).disc.framing) := by
    intro x
    obtain ⟨U, hU, hfin⟩ := hLF_k x
    refine ⟨U, hU, (hfin.prod (Set.toFinite (Set.univ : Set Bool))).subset fun ⟨k, b⟩ ⟨y, hy, hyU⟩ => ?_⟩
    refine ⟨⟨y, ?_, hyU⟩, Set.mem_univ b⟩
    cases b <;> [exact Or.inl hy; exact Or.inr hy]
  have hLF_par : LocallyFinite (fun c : Sub24ParCapIdx S1 =>
      Set.range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing) := by
    intro x
    obtain ⟨U, hU, hfin⟩ := hLF_k x
    refine ⟨U, hU, (hfin.biUnion fun l _ => (S1.parTorus_finite_fiber l).prod (Set.toFinite (Set.univ : Set Bool))).subset
        fun ⟨xp, b⟩ ⟨y, hy, hyU⟩ => ?_⟩
    let l := S1.parTorusLabel xp.1 xp.2.1 xp.2.2
    have hsub : Set.range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (xp, b)).disc.framing ⊆
        Set.range (outCaps.toF3S2.clean.capA l).disc.framing ∪ Set.range (outCaps.toF3S2.clean.capB l).disc.framing := by
      rw [sub24_parCap0_framing_eq]
      have hho : |(if b then -(8 * S1.parTorusAlpha xp.1 xp.2.1 xp.2.2)
          else 8 * S1.parTorusAlpha xp.1 xp.2.1 xp.2.2)| ≤ 1 / 2 := by
        cases b
        · exact extra05E_abs_eight_le_half (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).1
        · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).1
      have h1 := (sub24_baseCap0 outCaps (l, b)).swarmParSubCap_range_subset
        (S1.parTorusSgn xp.1 xp.2.1 xp.2.2) hho
        (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).2.1 (S1.parTorus_bounds xp.1 xp.2.1 xp.2.2).2.2
      cases b <;> [exact h1.trans subset_union_left; exact h1.trans subset_union_right]
    exact Set.mem_biUnion ⟨y, hsub hy, hyU⟩ ⟨rfl, Set.mem_univ b⟩
  exact ⟨hLF_base, hLF_par⟩

end Stage0GeometryAndDefs

/-! ## Section 2: Stage-0 Clean Family (`Sub24Stage0CleanFamily`) & Countable Cleanup Theorem -/

section Stage0CleanFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Helper: local equality of cores on `{‖u‖ ≤ 1/2}` preserves `manifoldTransverseSign4D` and
`IsManifoldTransverseAt 4` at every point `(u, v)` with `‖u‖ < 1/2 ∧ ‖v‖ < 1/2`. -/
private lemma sub24_sign_eq_of_inner_core_eq
    (orient : SmoothOrientation4D M)
    {K₁ K₂ K₁' K₂' : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    {b₁' : FramedDiskBoundary M K₁'} {b₂' : FramedDiskBoundary M K₂'}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (D₁' : CInfFramedDisc b₁') (D₂' : CInfFramedDisc b₂')
    (h1 : ∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 1 / 2 → D₁'.core u = D₁.core u)
    (h2 : ∀ v : ClosedD2, ‖(v : Euc 2)‖ ≤ 1 / 2 → D₂'.core v = D₂.core v)
    {u v : ClosedD2} (hu : ‖(u : Euc 2)‖ < 1 / 2) (hv : ‖(v : Euc 2)‖ < 1 / 2) :
    manifoldTransverseSign4D orient (discCoreMap4D D₁') (discCoreMap4D D₂') u.1 v.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) u.1 v.1 := by
  have hev1 : discCoreMap4D D₁' =ᶠ[𝓝 u.1] discCoreMap4D D₁ := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1 / 2)).mem_nhds (mem_ball_zero_iff.mpr hu)] with w hw
    have hw_half : ‖w‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hw).le
    have hw_cl : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
    rw [discCoreMap4D_eq_core D₁' ⟨w, hw_cl⟩, discCoreMap4D_eq_core D₁ ⟨w, hw_cl⟩, h1 ⟨w, hw_cl⟩ hw_half]
  have hev2 : discCoreMap4D D₂' =ᶠ[𝓝 v.1] discCoreMap4D D₂ := by
    filter_upwards [(Metric.isOpen_ball (x := (0 : Euc 2)) (ε := 1 / 2)).mem_nhds (mem_ball_zero_iff.mpr hv)] with w hw
    have hw_half : ‖w‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hw).le
    have hw_cl : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
    rw [discCoreMap4D_eq_core D₂' ⟨w, hw_cl⟩, discCoreMap4D_eq_core D₂ ⟨w, hw_cl⟩, h2 ⟨w, hw_cl⟩ hw_half]
  unfold manifoldTransverseSign4D
  rw [hev1.self_of_nhds]
  have hev1c : (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁') =ᶠ[𝓝 u.1]
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁) :=
    hev1.mono fun _ hw => congrArg (chartAt Euc4 (discCoreMap4D D₁ u.1)) hw
  have hev2c : (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₂') =ᶠ[𝓝 v.1]
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₂) :=
    hev2.mono fun _ hw => congrArg (chartAt Euc4 (discCoreMap4D D₁ u.1)) hw
  dsimp only
  congr 1
  unfold transverseSign
  have hT : transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁')
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₂') u.1 v.1 =
      transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₁)
      (chartAt Euc4 (discCoreMap4D D₁ u.1) ∘ discCoreMap4D D₂) u.1 v.1 := by
    unfold transverseDiffMap; rw [hev1c.fderiv_eq, hev2c.fderiv_eq]
  rw [hT]

/-- **Stage-0 Clean Family (`Sub24Stage0CleanFamilyGen`)**:
Output of Stage-0 cleanup of `C_par0 → C_par` (keeping `M_0 := sub24_baseCap0 outCaps` untouched!)
ready for Round-1 embedded tubed Whitney disc construction (`Sub24_03B`). -/
structure Sub24Stage0CleanFamilyGen
    {η : ControlRadius} (η_cap η_pre2 η_slab : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M) : Type where
  hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g
  hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
    ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
      (S1.t k).torusMap j (torusBasisAMap p)
  hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
    ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
      (S1.t k).torusMap j (torusBasisBMap p)
  C_par : ∀ c : Sub24ParCapIdx S1, SmoothCap4D (sub24_parCapBdry S1 hG_eq c)
  hCpar_sub_orig : ∀ c,
    Set.range (C_par c).disc.framing ⊆ Set.range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing
  hCpar_collar : ∀ c (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (C_par c).disc.framing p = (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.framing p
  hCpar_small : ∀ c, HasControlDiameter r η_pre2 (Set.range (C_par c).disc.framing)
  hCpar_finDP : ∀ c, (C_par c).disc.doublePoints.Finite
  hCpar_self_inner : ∀ c (x y : ClosedD2), x ≠ y →
    (C_par c).disc.core x = (C_par c).disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2
  hCpar_cross_good : ∀ c₁ c₂, c₁ ≠ c₂ →
    (∀ x y : ClosedD2, (C_par c₁).disc.core x = (C_par c₂).disc.core y →
      ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (C_par c₁).disc) (discCoreMap4D (C_par c₂).disc) x.1 y.1) ∧
    {p : ClosedD2 × ClosedD2 | (C_par c₁).disc.core p.1 = (C_par c₂).disc.core p.2}.Finite
  hCpar_open_disj_stage1 : ∀ c m,
    Disjoint ((C_par c).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((S1.T m).stage.toThickened.thickening)
  hCpar_clear_ext : ∀ c,
    Disjoint (Set.range (C_par c).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 c.1.1)
  hCpar_open_clear_bodyNeckSlab : ∀ c,
    Disjoint ((C_par c).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (extra05_bodyAndNeckSlabObs Qv)
  hCpar_open_clear_v0Stage4Obs : ∀ c,
    Disjoint ((C_par c).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v0Stage4Obs Qv)
  hCpar_open_clear_crescent : ∀ c m,
    Disjoint ((C_par c).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)
  hCpar_lf : LocallyFinite (fun c : Sub24ParCapIdx S1 => Set.range (C_par c).disc.framing)
  hM0_lf : LocallyFinite (fun α : Sub24BaseCapIdx Qv => Set.range (sub24_baseCap0 outCaps α).disc.framing)
  hM0_hit_inner : ∀ (α β : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (α, u) ≠ (β, v) →
    (sub24_baseCap0 outCaps α).disc.core u = (sub24_baseCap0 outCaps β).disc.core v →
      ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2
  hM0_hit_transv : ∀ (α β : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (α, u) ≠ (β, v) →
    (sub24_baseCap0 outCaps α).disc.core u = (sub24_baseCap0 outCaps β).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (sub24_baseCap0 outCaps α).disc)
        (discCoreMap4D (sub24_baseCap0 outCaps β).disc) u.1 v.1
  hM0_pair_slab : ∀ (α β : Sub24BaseCapIdx Qv),
    let f := (sub24_baseCap0 outCaps α).disc.core
    let g := (sub24_baseCap0 outCaps β).disc.core
    let S := {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ f p.1 = g p.2}
    ∃ pair_M : SwarmV5.SwarmFilledPairing r η_slab (extra05_bodyAndNeckSlabObs Qv)
        f g S
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (sub24_baseCap0 outCaps α).disc)
          (discCoreMap4D (sub24_baseCap0 outCaps β).disc) p.1.1 p.2.1),
      ∀ p : S, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (pair_M.inv p).1.1 p.1.2 (pair_M.inv p).1.2
            (pair_M.hit p) (pair_M.hit (pair_M.inv p)) z) ∧
        Set.range D ⊆ Z_slab ∧
        HasControlDiameter r η_slab (Set.range D)
  hHit_inner : ∀ (c : Sub24ParCapIdx S1) (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v → ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2
  hHit_transv : ∀ (c : Sub24ParCapIdx S1) (α : Sub24BaseCapIdx Qv) (u v : ClosedD2),
    (C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C_par c).disc)
        (discCoreMap4D (sub24_baseCap0 outCaps α).disc) u.1 v.1
  hPair_par_base : ∀ (c : Sub24ParCapIdx S1) (α : Sub24BaseCapIdx Qv),
    SwarmV5.SwarmFilledPairing r η_slab (extra05_bodyAndNeckSlabObs Qv)
      (C_par c).disc.core (sub24_baseCap0 outCaps α).disc.core
      {p : ClosedD2 × ClosedD2 | (C_par c).disc.core p.1 = (sub24_baseCap0 outCaps α).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (C_par c).disc) (discCoreMap4D (sub24_baseCap0 outCaps α).disc) p.1.1 p.2.1)
  hNoDP_Cpar_on_M0 : ∀ c α (u v : ClosedD2),
    (C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v →
    ∀ u' : ClosedD2, (C_par c).disc.core u' = (C_par c).disc.core u → u' = u
  hNoDP_M0_on_Cpar : ∀ c α (u v : ClosedD2),
    (C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v →
    ∀ v' : ClosedD2, (sub24_baseCap0 outCaps α).disc.core v' = (sub24_baseCap0 outCaps α).disc.core v → v' = v
  hNoCross_M0_on_Cpar : ∀ c α β (u v w : ClosedD2), α ≠ β →
    (C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v →
    (sub24_baseCap0 outCaps α).disc.core v ≠ (sub24_baseCap0 outCaps β).disc.core w
  hNoCross_Cpar_on_M0 : ∀ c₁ c₂ α (u₁ u₂ v : ClosedD2), c₁ ≠ c₂ →
    (C_par c₁).disc.core u₁ = (sub24_baseCap0 outCaps α).disc.core v →
    (C_par c₂).disc.core u₂ ≠ (sub24_baseCap0 outCaps α).disc.core v

/-- Canonical-radius specialization of `Sub24Stage0CleanFamilyGen`. -/
abbrev Sub24Stage0CleanFamily
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M) : Type :=
  Sub24Stage0CleanFamilyGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) Qv hLift outCaps S1 Z_slab

set_option maxHeartbeats 1600000 in
/-- **Global Stage-0 Parallel-Subcap Cleanup (`sub24_stage0_clean_family_exists`)**:
Unconditionally builds `Sub24Stage0CleanFamily` from the exact `P1AExtraSub2_4_Round1CapSeparation_V2`
inputs, keeping `M_0` 100% untouched and fixing `{1/2 ≤ ‖p.1‖}` of every `C_par c` verbatim! -/
theorem sub24_stage0_clean_family_exists
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (pair : ∀ a b : (extra05E_combinedCapFamily hε S1
        (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).Idx,
      SwarmV5.SwarmFilledPairing r (sub24_r1PreSlabQuarter η_fill) Qv.Q.bodyObstacle_v4
        ((extra05E_combinedCapFamily hε S1
          (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap a).disc.core
        ((extra05E_combinedCapFamily hε S1
          (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).label a, p.1,
           (extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).offset a) ≠
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).label b, p.2,
           (extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).offset b) ∧
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap a).disc.core p.1 =
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap a).disc)
          (discCoreMap4D ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap b).disc) p.1.1 p.2.1))
    (Z_slab : Set M) (_hZsl_cl : IsClosed Z_slab)
    (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (hZsl_disc : ∀ (a b : (extra05E_combinedCapFamily hε S1
        (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).Idx)
      (p : {p : ClosedD2 × ClosedD2 |
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).label a, p.1,
           (extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).offset a) ≠
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).label b, p.2,
           (extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).offset b) ∧
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap a).disc.core p.1 =
          ((extra05E_combinedCapFamily hε S1
            (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap b).disc.core p.2}),
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) =
          whitneySegLoop
            ((extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap a).disc.core
            ((extra05E_combinedCapFamily hε S1
              (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)).cap b).disc.core
            p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
            ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
        Set.range D' ⊆ Z_slab ∧
        HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D')) :
    Nonempty (Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  choose hG_eq hT_eq hB_A hB_B using S1.stage1_basis_props
  revert pair hZsl_disc
  set F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε :=
    extra05E_combinedCapFamily hε S1 (fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩)
  intro pair hZsl_disc
  let hOff : ∀ x : SwarmV5.SwarmStage1ParPunctureIdx S1,
      let l := S1.parTorusLabel x.1 x.2.1 x.2.2
      let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
      |8 * α| < ε ⟨l, extra05_capAIdx Qv l⟩ ∧ |-(8 * α)| < ε ⟨l, extra05_capBIdx Qv l⟩ :=
    fun x => ⟨(hClear.1 x).2.2.2.1, (hClear.1 x).2.2.2.2⟩
  let M0 : ∀ α : Sub24BaseCapIdx Qv, SmoothCap4D (sub24_baseCapBdry Qv α) := sub24_baseCap0 outCaps
  let C0 : ∀ c : Sub24ParCapIdx S1, SmoothCap4D (sub24_parCapBdry S1 hG_eq c) :=
    sub24_parCap0 outCaps S1 hG_eq hB_A hB_B
  have hEx := hFull.toV6AttackExtra
  have hZobs_cl : IsClosed (extra05_bodyAndNeckSlabObs Qv) :=
    extra05_isClosed_bodyAndNeckSlabObs Qv hLift
  obtain ⟨hM0_lf, hC0_lf⟩ := sub24_lf_base_and_parCaps outCaps S1 hG_eq hB_A hB_B
  -- Step 1: Transfer `pair` + `Z_slab` fills from `F` onto `M0 × M0` and `C0 × M0`!
  have hF_inner_eq : ∀ (a : F.Idx) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (Sum.elim (fun c => (C0 c).disc.core) (fun α => (M0 α).disc.core) a) u = (F.cap a).disc.core u := by
    rintro (c | α) u hu
    · exact sub24_parCap0_inner_core_eq_combined outCaps hε S1 hOff hG_eq hB_A hB_B c u hu
    · exact sub24_baseCap0_inner_core_eq_combined outCaps hε S1 hOff α u hu
  -- Helper: `(F.label a, p.1, F.offset a) = (F.label b, p.2, F.offset b) ↔ (a, p.1) = (b, p.2)`!
  have hKey_iff : ∀ (a b : F.Idx) (u v : ClosedD2),
      (F.label a, u, F.offset a) ≠ (F.label b, v, F.offset b) ↔ (a, u) ≠ (b, v) := by
    intro a b u v
    constructor
    · intro hne hEq
      have ha : a = b := congrArg Prod.fst hEq
      have hu : u = v := congrArg Prod.snd hEq
      subst ha; subst hu; exact hne rfl
    · intro hne hEq
      have hlab : F.label a = F.label b := congrArg Prod.fst hEq
      have huv : u = v := congrArg (fun z => z.2.1) hEq
      have hoff : F.offset a = F.offset b := congrArg (fun z => z.2.2) hEq
      apply hne; apply Prod.ext _ huv
      rcases a with ⟨xa, ba⟩ | ⟨ma, ba⟩ <;> rcases b with ⟨xb, bb⟩ | ⟨mb, bb⟩
      · have hl : S1.parTorusLabel xa.1 xa.2.1 xa.2.2 = S1.parTorusLabel xb.1 xb.2.1 xb.2.2 :=
          congrArg Sigma.fst hlab
        have hba : ba = bb := by
          cases ba <;> cases bb <;> try rfl
          all_goals
            exfalso
            have h2h := (Sigma.ext_iff.mp hlab).2
            dsimp only [F, extra05E_combinedCapFamily, Sum.elim_inl] at h2h
            have h2 : (if false = true then extra05_capBIdx Qv (S1.parTorusLabel xa.1 xa.2.1 xa.2.2)
                else extra05_capAIdx Qv (S1.parTorusLabel xa.1 xa.2.1 xa.2.2)) ≍
                (if true = true then extra05_capBIdx Qv (S1.parTorusLabel xb.1 xb.2.1 xb.2.2)
                else extra05_capAIdx Qv (S1.parTorusLabel xb.1 xb.2.1 xb.2.2)) ∨
              (if true = true then extra05_capBIdx Qv (S1.parTorusLabel xa.1 xa.2.1 xa.2.2)
                else extra05_capAIdx Qv (S1.parTorusLabel xa.1 xa.2.1 xa.2.2)) ≍
                (if false = true then extra05_capBIdx Qv (S1.parTorusLabel xb.1 xb.2.1 xb.2.2)
                else extra05_capAIdx Qv (S1.parTorusLabel xb.1 xb.2.1 xb.2.2)) := by
              first | exact Or.inl h2h | exact Or.inr h2h
            rcases h2 with h2 | h2 <;>
            · simp only [Bool.false_eq_true, ↓reduceIte, extra05_capAIdx, extra05_capBIdx] at h2
              generalize S1.parTorusLabel xa.1 xa.2.1 xa.2.2 = la at hl h2
              generalize S1.parTorusLabel xb.1 xb.2.1 xb.2.2 = lb at hl h2
              subst hl
              cases eq_of_heq h2
        subst hba
        have hα : S1.parTorusAlpha xa.1 xa.2.1 xa.2.2 = S1.parTorusAlpha xb.1 xb.2.1 xb.2.2 := by
          cases ba <;> simp only [F, extra05E_combinedCapFamily, Sum.elim_inl, Bool.false_eq_true, ↓reduceIte] at hoff <;> linarith
        have hx : xa = xb := by
          by_contra hne_x
          exact sub24_stage1_parTorus_alpha_ne S1 hne_x hl hα
        rw [hx]
      · exfalso
        have hpos := (hClear.1 xa).1
        cases ba <;> simp only [F, extra05E_combinedCapFamily, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] at hoff <;> linarith
      · exfalso
        have hpos := (hClear.1 xb).1
        cases bb <;> simp only [F, extra05E_combinedCapFamily, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte] at hoff <;> linarith
      · have hm : ma = mb := congrArg Sigma.fst hlab
        subst hm
        have hba : ba = bb := by
          cases ba <;> cases bb <;> try rfl
          all_goals
            exfalso
            have h2 := eq_of_heq (Sigma.ext_iff.mp hlab).2
            dsimp only [F, extra05E_combinedCapFamily, Sum.elim_inr, extra05_capAIdx, extra05_capBIdx] at h2
            cases h2
        rw [hba]
  -- Transfer `pair` + `Z_slab` fills for ANY `(a, b) : F.Idx × F.Idx`!
  have hTransfer : ∀ (a b : F.Idx),
      let f := Sum.elim (fun c => (C0 c).disc.core) (fun α => (M0 α).disc.core) a
      let g := Sum.elim (fun c => (C0 c).disc.core) (fun α => (M0 α).disc.core) b
      let S := {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧ f p.1 = g p.2}
      let fD := Sum.elim (fun c => discCoreMap4D (C0 c).disc) (fun α => discCoreMap4D (M0 α).disc) a
      let gD := Sum.elim (fun c => discCoreMap4D (C0 c).disc) (fun α => discCoreMap4D (M0 α).disc) b
      (∀ u v : ClosedD2, (a, u) ≠ (b, v) → f u = g v →
        ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 fD gD u.1 v.1) ∧
      ∃ pair_ab : SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
          f g S (fun p => manifoldTransverseSign4D P.orient fD gD p.1.1 p.2.1),
        ∀ p : S, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f g p.1.1 (pair_ab.inv p).1.1 p.1.2 (pair_ab.inv p).1.2
              (pair_ab.hit p) (pair_ab.hit (pair_ab.inv p)) z) ∧
          Set.range D ⊆ Z_slab ∧
          HasControlDiameter r (sub24_r1SlabQuarter η_fill) (Set.range D) := by
    intro a b
    dsimp only
    let f := Sum.elim (fun c => (C0 c).disc.core) (fun α => (M0 α).disc.core) a
    let g := Sum.elim (fun c => (C0 c).disc.core) (fun α => (M0 α).disc.core) b
    let S := {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧ f p.1 = g p.2}
    let SF := {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
    let fD := Sum.elim (fun c => discCoreMap4D (C0 c).disc) (fun α => discCoreMap4D (M0 α).disc) a
    let gD := Sum.elim (fun c => discCoreMap4D (C0 c).disc) (fun α => discCoreMap4D (M0 α).disc) b
    have hSetEq : S = SF := by
      ext ⟨u, v⟩; constructor
      · rintro ⟨hne, hEq⟩
        obtain ⟨hu, hv⟩ := sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B a b u v hne hEq
        exact ⟨(hKey_iff a b u v).mpr hne, by rw [← hF_inner_eq a u hu.le, ← hF_inner_eq b v hv.le]; exact hEq⟩
      · rintro ⟨hne, hEq⟩
        have hu : ‖(u : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hEx F hne hEq
        have hv : ‖(v : Euc 2)‖ < 1 / 2 := f3s2_selectedParSubcap_hit_lt_half hEx F (Ne.symm hne) hEq.symm
        exact ⟨(hKey_iff a b u v).mp hne, by rw [hF_inner_eq a u hu.le, hF_inner_eq b v hv.le]; exact hEq⟩
    have hSgnEq : ∀ p : S,
        manifoldTransverseSign4D P.orient fD gD p.1.1.1 p.1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1.1 p.1.2.1 := by
      intro p
      obtain ⟨hu, hv⟩ := sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B a b p.1.1 p.1.2 p.2.1 p.2.2
      cases a <;> cases b
      · exact sub24_sign_eq_of_inner_core_eq P.orient (F.cap _).disc (F.cap _).disc (C0 _).disc (C0 _).disc
          (fun u h => hF_inner_eq (Sum.inl _) u h) (fun v h => hF_inner_eq (Sum.inl _) v h) hu hv
      · exact sub24_sign_eq_of_inner_core_eq P.orient (F.cap _).disc (F.cap _).disc (C0 _).disc (M0 _).disc
          (fun u h => hF_inner_eq (Sum.inl _) u h) (fun v h => hF_inner_eq (Sum.inr _) v h) hu hv
      · exact sub24_sign_eq_of_inner_core_eq P.orient (F.cap _).disc (F.cap _).disc (M0 _).disc (C0 _).disc
          (fun u h => hF_inner_eq (Sum.inr _) u h) (fun v h => hF_inner_eq (Sum.inl _) v h) hu hv
      · exact sub24_sign_eq_of_inner_core_eq P.orient (F.cap _).disc (F.cap _).disc (M0 _).disc (M0 _).disc
          (fun u h => hF_inner_eq (Sum.inr _) u h) (fun v h => hF_inner_eq (Sum.inr _) v h) hu hv
    have hHitGood : ∀ u v : ClosedD2, (a, u) ≠ (b, v) → f u = g v →
        ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 fD gD u.1 v.1 := by
      intro u v hne hEq
      obtain ⟨hu, hv⟩ := sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B a b u v hne hEq
      refine ⟨hu, hv, ?_⟩
      have hpS : (u, v) ∈ S := ⟨hne, hEq⟩
      have hpF : (u, v) ∈ SF := hSetEq ▸ hpS
      have hsgn_ne : manifoldTransverseSign4D P.orient fD gD u.1 v.1 ≠ 0 := by
        rw [hSgnEq ⟨(u, v), hpS⟩]
        have habs := (pair a b).sign_abs ⟨(u, v), hpF⟩
        intro h0; rw [h0] at habs; norm_num at habs
      have hEqD : fD u.1 = gD v.1 := by
        cases a <;> cases b <;> simp only [fD, gD, f, g, Sum.elim_inl, Sum.elim_inr] at hEq ⊢ <;>
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] <;> exact hEq
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEqD).mp hsgn_ne
    let toSF : S → SF := fun p => ⟨p.1, hSetEq ▸ p.2⟩
    let ofSF : SF → S := fun q => ⟨q.1, hSetEq.symm ▸ q.2⟩
    let invS : S → S := fun p => ofSF ((pair a b).inv (toSF p))
    have hLoopEq : ∀ (p : S) (z : BoundaryS1),
        whitneySegLoop f g p.1.1 (invS p).1.1 p.1.2 (invS p).1.2 p.2.2 (invS p).2.2 z =
        whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
          (toSF p).1.1 ((pair a b).inv (toSF p)).1.1 (toSF p).1.2 ((pair a b).inv (toSF p)).1.2
          ((pair a b).hit (toSF p)) ((pair a b).hit ((pair a b).inv (toSF p))) z := by
      intro p z
      obtain ⟨hu1, hv1, _⟩ := hHitGood p.1.1 p.1.2 p.2.1 p.2.2
      obtain ⟨hu2, hv2, _⟩ := hHitGood (invS p).1.1 (invS p).1.2 (invS p).2.1 (invS p).2.2
      dsimp only [whitneySegLoop, ContinuousMap.coe_mk, toSF, invS, ofSF]
      split_ifs with hz
      · let t : ℝ := (1 - (z : Euc 2) 0) / 2
        have ht0 : 0 ≤ t := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z : Euc 2) 0).trans (mem_sphere_zero_iff_norm.mp z.2).le
          dsimp only [t]; linarith [(abs_le.mp this).2]
        have ht1 : t ≤ 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z : Euc 2) 0).trans (mem_sphere_zero_iff_norm.mp z.2).le
          dsimp only [t]; linarith [(abs_le.mp this).1]
        have h1 : ‖(1 - t) • p.1.1.1 + t • ((pair a b).inv (toSF p)).1.1.1‖ ≤
            (1 - t) * ‖p.1.1.1‖ + t * ‖((pair a b).inv (toSF p)).1.1.1‖ := by
          calc _ ≤ ‖(1 - t) • p.1.1.1‖ + ‖t • ((pair a b).inv (toSF p)).1.1.1‖ := norm_add_le _ _
            _ = (1 - t) * ‖p.1.1.1‖ + t * ‖((pair a b).inv (toSF p)).1.1.1‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        have hseg_le : ‖(closedD2Seg p.1.1 ((pair a b).inv (toSF p)).1.1 t ht0 ht1 : Euc 2)‖ ≤ 1 / 2 := by
          change ‖(1 - t) • p.1.1.1 + t • ((pair a b).inv (toSF p)).1.1.1‖ ≤ 1 / 2
          nlinarith [hu1, hu2]
        have hfa : f (closedD2Seg p.1.1 ((pair a b).inv (toSF p)).1.1 t ht0 ht1) =
            (F.cap a).disc.core (closedD2Seg p.1.1 ((pair a b).inv (toSF p)).1.1 t ht0 ht1) :=
          hF_inner_eq a _ hseg_le
        exact hfa.trans (congrArg (F.cap a).disc.core (Subtype.ext rfl))
      · let t : ℝ := (1 - (z : Euc 2) 0) / 2
        have ht0 : 0 ≤ t := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z : Euc 2) 0).trans (mem_sphere_zero_iff_norm.mp z.2).le
          dsimp only [t]; linarith [(abs_le.mp this).2]
        have ht1 : t ≤ 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (z : Euc 2) 0).trans (mem_sphere_zero_iff_norm.mp z.2).le
          dsimp only [t]; linarith [(abs_le.mp this).1]
        have h1 : ‖(1 - t) • p.1.2.1 + t • ((pair a b).inv (toSF p)).1.2.1‖ ≤
            (1 - t) * ‖p.1.2.1‖ + t * ‖((pair a b).inv (toSF p)).1.2.1‖ := by
          calc _ ≤ ‖(1 - t) • p.1.2.1‖ + ‖t • ((pair a b).inv (toSF p)).1.2.1‖ := norm_add_le _ _
            _ = (1 - t) * ‖p.1.2.1‖ + t * ‖((pair a b).inv (toSF p)).1.2.1‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
        have hseg_le : ‖(closedD2Seg p.1.2 ((pair a b).inv (toSF p)).1.2 t ht0 ht1 : Euc 2)‖ ≤ 1 / 2 := by
          change ‖(1 - t) • p.1.2.1 + t • ((pair a b).inv (toSF p)).1.2.1‖ ≤ 1 / 2
          nlinarith [hv1, hv2]
        have hgb : g (closedD2Seg p.1.2 ((pair a b).inv (toSF p)).1.2 t ht0 ht1) =
            (F.cap b).disc.core (closedD2Seg p.1.2 ((pair a b).inv (toSF p)).1.2 t ht0 ht1) :=
          hF_inner_eq b _ hseg_le
        exact hgb.trans (congrArg (F.cap b).disc.core (Subtype.ext rfl))
    let pair_ab : SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
        f g S (fun p => manifoldTransverseSign4D P.orient fD gD p.1.1 p.2.1) := {
      finite := hSetEq ▸ (pair a b).finite
      inv := invS
      involutive := fun p => Subtype.ext (by
        change ((pair a b).inv ((pair a b).inv (toSF p))).1 = (toSF p).1
        exact congrArg Subtype.val ((pair a b).involutive (toSF p)))
      no_fixed := fun p h => (pair a b).no_fixed (toSF p) (Subtype.ext (by
        have hv : (invS p).1 = p.1 := congrArg Subtype.val h
        exact hv))
      sign_abs := fun p => by rw [hSgnEq p]; exact (pair a b).sign_abs (toSF p)
      opposite := fun p => by
        rw [hSgnEq (invS p), hSgnEq p]
        exact (pair a b).opposite (toSF p)
      hit := fun p => p.2.2
      fill := fun p => by
        obtain ⟨D', hDbdy, hDsub, hDsm⟩ := hZsl_disc a b (toSF p)
        exact ⟨D', fun z => (hDbdy z).trans (hLoopEq p z).symm,
          hZsl_disj.mono_left hDsub, hDsm⟩
    }
    refine ⟨hHitGood, pair_ab, fun p => ?_⟩
    obtain ⟨D', hDbdy, hDsub, hDsm⟩ := hZsl_disc a b (toSF p)
    exact ⟨D', fun z => (hDbdy z).trans (hLoopEq p z).symm, hDsub, hDsm⟩
  -- Helper: any inner handle point `(C0 c).disc.framing (y, w)` with `‖y.1‖ < 1/2` maps into
  -- an inner handle point (`‖q'.1‖ < 1/2`) of `Qv.capSmooth l_c (sub24_capIdx Qv l_c c.2)`!
  have hC0_inner_orig : ∀ (c : Sub24ParCapIdx S1) (y w : ClosedD2), ‖(y : Euc 2)‖ < 1 / 2 →
      ∃ q' : StandardHandle, ‖(q'.1 : Euc 2)‖ < 1 / 2 ∧
        (C0 c).disc.framing (y, w) =
          (Qv.capSmooth (S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2)
            (sub24_capIdx Qv (S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2) c.2)).disc.framing q' := by
    intro c y w hy
    rcases c with ⟨xc, bc⟩
    let l := S1.parTorusLabel xc.1 xc.2.1 xc.2.2
    have hho : |(if bc then -(8 * S1.parTorusAlpha xc.1 xc.2.1 xc.2.2)
        else 8 * S1.parTorusAlpha xc.1 xc.2.1 xc.2.2)| ≤ 1 / 2 := by
      cases bc
      · exact extra05E_abs_eight_le_half (S1.parTorus_bounds xc.1 xc.2.1 xc.2.2).1
      · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds xc.1 xc.2.1 xc.2.2).1
    obtain ⟨e, _, hfr, hnorm, _, _⟩ :=
      (sub24_baseCap0 outCaps (l, bc)).swarmParSubCap_handle_control_v5
        (S1.parTorusSgn xc.1 xc.2.1 xc.2.2) hho
        (S1.parTorus_bounds xc.1 xc.2.1 xc.2.2).2.1
        (S1.parTorus_bounds xc.1 xc.2.1 xc.2.2).2.2
    have hfr0 : (C0 (xc, bc)).disc.framing (y, w) = (sub24_baseCap0 outCaps (l, bc)).disc.framing (e (y, w)) := by
      dsimp only [C0]; rw [sub24_parCap0_framing_eq]; exact hfr (y, w)
    have hq_lt : ‖((e (y, w)).1 : Euc 2)‖ < 1 / 2 := by rw [hnorm]; exact hy
    rw [hfr0]
    cases bc
    · let q := e (y, w)
      have hq1_lt : ‖(q.1 : Euc 2)‖ < 1 / 2 := hq_lt
      let q' : StandardHandle :=
        (q.1, ⟨spOutA_flipW1 (spOutA_qThin q).2.1, by
          rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin q).2.2⟩)
      refine ⟨q', hq1_lt, ?_⟩
      change (outCaps.toF3S2.clean.capA l).disc.framing q = (Qv.capSmooth l (extra05_capAIdx Qv l)).disc.framing q'
      rw [← (outCaps.toF3S2.clean.capA l).disc.extMap_eq q]
      have hfst : ‖euc4FstCLM (handleToEuc4 q)‖ < 11 / 16 := by
        simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(q.1 : Euc 2)‖ < 11 / 16)
      have hsnd : ‖euc4SndCLM (handleToEuc4 q)‖ ≤ 11 / 10 := by
        have h2 : ‖(q.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
        simpa [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(q.2 : Euc 2)‖ ≤ 11 / 10)
      rw [outCaps.toF3S2.capA_inner_extMap_eq l (handleToEuc4 q) hfst, spOutA_thinCl_eq_thin hsnd]
      rw [← (Qv.capSmooth l (extra05_capAIdx Qv l)).disc.extMap_eq q']
      congr 1
      dsimp only [q']
      simp [spOutA_flipW1_4D, spOutA_thinMap, handleToEuc4, spOutA_qThin,
        euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    · refine ⟨e (y, w), hq_lt, ?_⟩
      change (outCaps.toF3S2.clean.capB l).disc.framing _ = (Qv.capSmooth l (extra05_capBIdx Qv l)).disc.framing _
      rw [outCaps.toF3S2.capB_eq_orig l]
  -- Helper: outer core `(C0 c).disc.core x` (`1/2 ≤ ‖x.1‖`) is disjoint from ANY inner original handle point!
  have hC0_outer_disj_inner_orig : ∀ (c : Sub24ParCapIdx S1) (x : ClosedD2) (l : Qv.Q.S.κ) (isB : Bool)
      (q' : StandardHandle), (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ → ‖(q'.1 : Euc 2)‖ < 1 / 2 →
      (C0 c).disc.core x ≠ (Qv.capSmooth l (sub24_capIdx Qv l isB)).disc.framing q' := by
    intro c x l isB q' hx_ge hq'_lt hEq
    let lc := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
    have hho : |(if c.2 then -(8 * S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)
        else 8 * S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2)| ≤ 1 / 2 := by
      cases c.2
      · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
      · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
    obtain ⟨e, _, hfr, hnorm, _, _⟩ :=
      (sub24_baseCap0 outCaps (lc, c.2)).swarmParSubCap_handle_control_v5
        (S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2) hho
        (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.1
        (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.2
    let p₀ := e (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hp₀_ge : (1 / 2 : ℝ) ≤ ‖(p₀.1 : Euc 2)‖ := by rw [hnorm]; exact hx_ge
    have hp₀_eq : (C0 c).disc.core x = (sub24_baseCap0 outCaps (lc, c.2)).disc.framing p₀ := by
      dsimp only [C0]; rw [sub24_parCap0_core_eq]; exact hfr (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hp₀_eq] at hEq
    cases hc : c.2
    · rw [hc] at hEq
      exact sub24_capA_outer_disj_any_innerOrig hFull outCaps lc l isB p₀ q' hp₀_ge hq'_lt hEq
    · rw [hc] at hEq
      change (outCaps.toF3S2.clean.capB lc).disc.framing p₀ = _ at hEq
      rw [outCaps.toF3S2.clean.capB_outer_eq lc p₀ hp₀_ge] at hEq
      exact hFull.cap_outer_meridian_disj l lc isB true q' (Or.inr hq'_lt)
        ⟨_, ⟨p₀, hp₀_ge, rfl⟩, hEq⟩
  -- Helper: symmetry of `IsManifoldTransverseAt 4`
  have hTrSymm : ∀ {f g : Euc 2 → M} {u v : Euc 2},
      IsManifoldTransverseAt 4 f g u v → IsManifoldTransverseAt 4 g f v u := fun h hEq => by
    unfold IsManifoldTransverseAt at h
    dsimp only
    rw [hEq, sup_comm]
    exact h hEq.symm
  -- Step 2: Enumerate `Sub24ParCapIdx S1 ↪ ℕ` and run the countable Stage-0 cleanup recursion!
  have hCnt : Countable (Sub24ParCapIdx S1) :=
    swarmW09B_countable_of_locallyFinite_nonempty hC0_lf fun c =>
      ⟨(C0 c).disc.core ⟨0, mem_closedBall_self zero_le_one⟩, (C0 c).disc.range_core_subset ⟨_, rfl⟩⟩
  let e_emb : Sub24ParCapIdx S1 ↪ ℕ :=
    ⟨(Countable.exists_injective_nat (Sub24ParCapIdx S1)).choose,
     (Countable.exists_injective_nat (Sub24ParCapIdx S1)).choose_spec⟩
  -- Inductive state after processing all `c` with `e_emb c < n`:
  let StepState (n : ℕ) :=
    { st : ∀ c : Sub24ParCapIdx S1, SmoothCap4D (sub24_parCapBdry S1 hG_eq c) //
      (∀ c, Set.range (st c).disc.framing ⊆ Set.range (C0 c).disc.framing) ∧
      (∀ c (p : StandardHandle), ∃ w : ClosedD2, (st c).disc.framing p = (C0 c).disc.framing (p.1, w)) ∧
      (∀ c (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (st c).disc.framing p = (C0 c).disc.framing p) ∧
      (∀ c, n ≤ e_emb c → st c = C0 c) ∧
      (∀ c, e_emb c < n → (st c).disc.doublePoints.Finite) ∧
      (∀ c, e_emb c < n → ∀ x y : ClosedD2, x ≠ y → (st c).disc.core x = (st c).disc.core y → ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2) ∧
      (∀ c₁ c₂, e_emb c₁ < n → e_emb c₂ < n → c₁ ≠ c₂ →
        (∀ x y : ClosedD2, (st c₁).disc.core x = (st c₂).disc.core y →
          ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 ∧
          IsManifoldTransverseAt 4 (discCoreMap4D (st c₁).disc) (discCoreMap4D (st c₂).disc) x.1 y.1) ∧
        {p : ClosedD2 × ClosedD2 | (st c₁).disc.core p.1 = (st c₂).disc.core p.2}.Finite) ∧
      (∀ c α (u v : ClosedD2), (st c).disc.core u = (M0 α).disc.core v →
        ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D (st c).disc) (discCoreMap4D (M0 α).disc) u.1 v.1) ∧
      (∀ c α, Nonempty (SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
        (st c).disc.core (M0 α).disc.core
        {p : ClosedD2 × ClosedD2 | (st c).disc.core p.1 = (M0 α).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (st c).disc) (discCoreMap4D (M0 α).disc) p.1.1 p.2.1))) ∧
      (∀ c, e_emb c < n → ∀ α (u v : ClosedD2), (st c).disc.core u = (M0 α).disc.core v →
        (∀ u' : ClosedD2, (st c).disc.core u' = (st c).disc.core u → u' = u) ∧
        (∀ v' : ClosedD2, (M0 α).disc.core v' = (M0 α).disc.core v → v' = v) ∧
        (∀ β (w : ClosedD2), α ≠ β → (M0 α).disc.core v ≠ (M0 β).disc.core w)) ∧
      (∀ c₁ c₂, e_emb c₁ < n → e_emb c₂ < n → c₁ ≠ c₂ → ∀ α (u₁ u₂ v : ClosedD2),
        (st c₁).disc.core u₁ = (M0 α).disc.core v → (st c₂).disc.core u₂ ≠ (M0 α).disc.core v) }
  -- Base state `n = 0`:
  have hBasePair : ∀ c α,
      (∀ u v : ClosedD2, (C0 c).disc.core u = (M0 α).disc.core v →
        ‖u.1‖ < 1 / 2 ∧ ‖v.1‖ < 1 / 2 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D (C0 c).disc) (discCoreMap4D (M0 α).disc) u.1 v.1) ∧
      Nonempty (SwarmV5.SwarmFilledPairing r (sub24_r1SlabQuarter η_fill) (extra05_bodyAndNeckSlabObs Qv)
        (C0 c).disc.core (M0 α).disc.core
        {p : ClosedD2 × ClosedD2 | (C0 c).disc.core p.1 = (M0 α).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (C0 c).disc) (discCoreMap4D (M0 α).disc) p.1.1 p.2.1)) := by
    intro c α
    obtain ⟨hG, pCM, _⟩ := hTransfer (Sum.inl c) (Sum.inr α)
    have hSet : {p : ClosedD2 × ClosedD2 | (Sum.inl c, p.1) ≠ (Sum.inr α, p.2) ∧ (C0 c).disc.core p.1 = (M0 α).disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | (C0 c).disc.core p.1 = (M0 α).disc.core p.2} := by
      ext p; simp [Prod.ext_iff]
    refine ⟨fun u v h => hG u v (fun he => by cases congrArg Prod.fst he) h, ⟨hSet ▸ pCM⟩⟩
  let st0 : StepState 0 := ⟨C0,
    fun _ => Subset.rfl, fun _ p => ⟨p.2, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ h => False.elim (Nat.not_lt_zero _ h),
    fun c α => (hBasePair c α).1,
    fun c α => (hBasePair c α).2,
    fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  -- Inductive step `n → n + 1`:
  let nextState : ∀ n : ℕ, StepState n → StepState (n + 1) :=
    fun n ⟨st, hsub, hbase, hcol, hge, hfinDP, hself, hcross, hhit, hpair, hno1, hno2⟩ => by
    by_cases hex : ∃ c₀ : Sub24ParCapIdx S1, e_emb c₀ = n
    · let c₀ := hex.choose
      have hc₀_eq : e_emb c₀ = n := hex.choose_spec
      have hPrev_fin : {c : Sub24ParCapIdx S1 | e_emb c < n ∧
          (Set.range (C0 c₀).disc.framing ∩ Set.range (st c).disc.framing).Nonempty}.Finite :=
        (hC0_lf.finite_nonempty_inter_compact (isCompact_range (C0 c₀).disc.framing.continuous)).subset
          fun c ⟨_, y, hy0, hyc⟩ => ⟨y, hsub c hyc, hy0⟩
      have hBase_fin : {α : Sub24BaseCapIdx Qv |
          (Set.range (C0 c₀).disc.framing ∩ Set.range (M0 α).disc.framing).Nonempty}.Finite :=
        (hM0_lf.finite_nonempty_inter_compact (isCompact_range (C0 c₀).disc.framing.continuous)).subset
          fun α ⟨y, hy0, hyα⟩ => ⟨y, hyα, hy0⟩
      let eP : Fin hPrev_fin.toFinset.card ≃ {c : Sub24ParCapIdx S1 // c ∈ hPrev_fin.toFinset} :=
        hPrev_fin.toFinset.equivFin.symm
      let eB : Fin hBase_fin.toFinset.card ≃ {α : Sub24BaseCapIdx Qv // α ∈ hBase_fin.toFinset} :=
        hBase_fin.toFinset.equivFin.symm
      let prevIdx (j : Fin hPrev_fin.toFinset.card) : Sub24ParCapIdx S1 := (eP j).1
      let baseIdx (j : Fin hBase_fin.toFinset.card) : Sub24BaseCapIdx Qv := (eB j).1
      let Z_dpM : Set M := ⋃ j : Fin hBase_fin.toFinset.card,
        (fun p : ClosedD2 × ClosedD2 => (M0 (baseIdx j)).disc.core p.1) '' (M0 (baseIdx j)).disc.doublePoints
      let Z_crM : Set M := ⋃ j₁ : Fin hBase_fin.toFinset.card, ⋃ j₂ : {j₂ : Fin hBase_fin.toFinset.card // j₂ ≠ j₁},
        (fun p : ClosedD2 × ClosedD2 => (M0 (baseIdx j₁)).disc.core p.1) ''
          {p : ClosedD2 × ClosedD2 | (M0 (baseIdx j₁)).disc.core p.1 = (M0 (baseIdx j₂.1)).disc.core p.2}
      let Z_prevM : Set M := ⋃ jP : Fin hPrev_fin.toFinset.card, ⋃ jB : Fin hBase_fin.toFinset.card,
        (fun p : ClosedD2 × ClosedD2 => (M0 (baseIdx jB)).disc.core p.2) ''
          {p : ClosedD2 × ClosedD2 | (st (prevIdx jP)).disc.core p.1 = (M0 (baseIdx jB)).disc.core p.2}
      let Z_av : Set M := Z_dpM ∪ Z_crM ∪ Z_prevM
      have hZav_fin : Z_av.Finite := by
        have h1 : Z_dpM.Finite := Set.finite_iUnion fun j => by
          have hfdp : (M0 (baseIdx j)).disc.doublePoints.Finite := by
            rcases h : baseIdx j with ⟨k, b⟩
            cases b <;> [exact outCaps.capA_finDP k; exact outCaps.capB_finDP k]
          exact hfdp.image _
        have h2 : Z_crM.Finite := Set.finite_iUnion fun j₁ => Set.finite_iUnion fun j₂ => by
          obtain ⟨_, pM, _⟩ := hTransfer (Sum.inr (baseIdx j₁)) (Sum.inr (baseIdx j₂.1))
          have hne_idx : baseIdx j₁ ≠ baseIdx j₂.1 := fun h => j₂.2 (eB.injective (Subtype.ext h.symm))
          exact (pM.finite.subset fun p hp => ⟨fun h => hne_idx (by injection h with h1; exact Sum.inr.inj h1), hp⟩).image _
        have h3 : Z_prevM.Finite := Set.finite_iUnion fun jP => Set.finite_iUnion fun jB =>
          (Classical.choice (hpair (prevIdx jP) (baseIdx jB))).finite.image _
        exact (h1.union h2).union h3
      have hZav_cent : ∀ x : ClosedD2, (C0 c₀).disc.core x ∈ Z_av → ‖x.1‖ < 1 / 2 := by
        intro x hx
        have hExM : ∃ jB : Fin hBase_fin.toFinset.card, ∃ v : ClosedD2, (C0 c₀).disc.core x = (M0 (baseIdx jB)).disc.core v := by
          rcases hx with (h1 | h2) | h3
          · rcases Set.mem_iUnion.mp h1 with ⟨j, ⟨u, _⟩, _, hEq⟩; exact ⟨j, u, hEq.symm⟩
          · rcases Set.mem_iUnion.mp h2 with ⟨j₁, h2'⟩
            rcases Set.mem_iUnion.mp h2' with ⟨_, ⟨u, _⟩, _, hEq⟩; exact ⟨j₁, u, hEq.symm⟩
          · rcases Set.mem_iUnion.mp h3 with ⟨_, h3'⟩
            rcases Set.mem_iUnion.mp h3' with ⟨jB, ⟨_, v⟩, _, hEq⟩; exact ⟨jB, v, hEq.symm⟩
        rcases hExM with ⟨jB, v, hEq⟩
        exact ((hBasePair c₀ (baseIdx jB)).1 x v hEq).1
      have hStep := sub24_single_parCap_clean_step_half P.continuous_r P.orient
        (sub24_r1SlabQuarter η_fill) hZobs_cl (C0 c₀)
        (fun x y hne hEq => sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B
          (Sum.inl c₀) (Sum.inl c₀) x y (fun h => hne (congrArg Prod.snd h)) hEq)
        (fun j => st (prevIdx j))
        (fun j x y hEq => by
          have hPrev_lt : e_emb (prevIdx j) < n := (hPrev_fin.mem_toFinset.mp (eP j).2).1
          have hne_c : c₀ ≠ prevIdx j := fun h => by rw [← h, hc₀_eq] at hPrev_lt; exact lt_irrefl _ hPrev_lt
          constructor
          · by_contra hge_x; push Not at hge_x
            by_cases hy_ge : (1 / 2 : ℝ) ≤ ‖y.1‖
            · have hy_eq : (st (prevIdx j)).disc.core y = (C0 (prevIdx j)).disc.core y :=
                hcol (prevIdx j) (y, ⟨0, mem_closedBall_self zero_le_one⟩) hy_ge
              have hlt := (sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B
                (Sum.inl c₀) (Sum.inl (prevIdx j)) x y (fun h => hne_c (Sum.inl.inj (congrArg Prod.fst h)))
                (hEq.trans hy_eq)).1
              linarith
            · push Not at hy_ge
              obtain ⟨w, hw⟩ := hbase (prevIdx j) (y, ⟨0, mem_closedBall_self zero_le_one⟩)
              obtain ⟨q', hq'_lt, hq'_eq⟩ := hC0_inner_orig (prevIdx j) y w hy_ge
              exact hC0_outer_disj_inner_orig c₀ x _ (prevIdx j).2 q' hge_x hq'_lt
                (hEq.trans (hw.trans hq'_eq))
          · by_contra hge_y; push Not at hge_y
            have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge_y
            let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
            exact Set.disjoint_left.mp (sub24_parCap0_framing_disj_other_bdy outCaps S1 hG_eq hB_A hB_B hne_c)
              ((C0 c₀).disc.range_core_subset ⟨x, rfl⟩)
              ⟨py, ((st (prevIdx j)).disc.agrees_boundary py).symm.trans hEq.symm⟩)
        (fun j => sub24_parCap0_framing_disj_other_bdy outCaps S1 hG_eq hB_A hB_B
          (fun h => by
            have hlt := (hPrev_fin.mem_toFinset.mp (eP j).2).1
            dsimp only [prevIdx] at h
            rw [← h, hc₀_eq] at hlt; exact lt_irrefl _ hlt))
        (fun j => M0 (baseIdx j))
        (fun j u v h => ⟨((hBasePair c₀ (baseIdx j)).1 u v h).1, ((hBasePair c₀ (baseIdx j)).1 u v h).2.1⟩)
        (fun j u v h => ((hBasePair c₀ (baseIdx j)).1 u v h).2.2)
        (fun j => Classical.choice (hBasePair c₀ (baseIdx j)).2)
        isClosed_empty (fun _ _ h => False.elim h)
        hZav_fin hZav_cent
        (fun j₁ j₂ hne v₁ v₂ hEq => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₁, Set.mem_iUnion.mpr ⟨⟨j₂, hne.symm⟩, (v₁, v₂), hEq, rfl⟩⟩)))
        (fun j v₁ v₂ hne hEq => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, (v₁, v₂), ⟨hne, hEq⟩, rfl⟩)))
      let D' : SmoothCap4D (sub24_parCapBdry S1 hG_eq c₀) := hStep.choose
      have hD' := hStep.choose_spec
      rcases hD' with ⟨hD'_sub, hD'_base, hD'_col, hD'_finDP, hD'_self, hD'_prev, hD'_prevF,
        _, hD'_disjZ, hD'_mb_in, hD'_mb_tr, hD'_mb_pair, hD'_noSelfOnBase⟩
      let st' : ∀ c : Sub24ParCapIdx S1, SmoothCap4D (sub24_parCapBdry S1 hG_eq c) :=
        fun c => if h : c = c₀ then h ▸ D' else st c
      have hst'_c0 : st' c₀ = D' := by simp [st']
      have hst'_ne : ∀ {c}, c ≠ c₀ → st' c = st c := fun h => by simp [st', h]
      have hlt_of_ne : ∀ {c}, e_emb c < n + 1 → c ≠ c₀ → e_emb c < n := fun {c} hlt hne =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h => hne (e_emb.injective (h.trans hc₀_eq.symm)))
      have hMemBase : ∀ {α : Sub24BaseCapIdx Qv} {u v : ClosedD2},
          D'.disc.core u = (M0 α).disc.core v →
          ∃ jB : Fin hBase_fin.toFinset.card, baseIdx jB = α := fun {α u v} hEq => by
        have hmem : α ∈ hBase_fin.toFinset := hBase_fin.mem_toFinset.mpr
          ⟨D'.disc.core u, hD'_sub (D'.disc.range_core_subset ⟨u, rfl⟩),
            hEq ▸ (M0 α).disc.range_core_subset ⟨v, rfl⟩⟩
        refine ⟨eB.symm ⟨α, hmem⟩, ?_⟩
        change (eB (eB.symm ⟨α, hmem⟩)).1 = α
        rw [eB.apply_symm_apply]
      have hMemPrev : ∀ {c : Sub24ParCapIdx S1} {x y : ClosedD2},
          e_emb c < n → D'.disc.core x = (st c).disc.core y →
          ∃ jP : Fin hPrev_fin.toFinset.card, prevIdx jP = c := fun {c x y} hlt hEq => by
        have hmem : c ∈ hPrev_fin.toFinset := hPrev_fin.mem_toFinset.mpr
          ⟨hlt, D'.disc.core x, hD'_sub (D'.disc.range_core_subset ⟨x, rfl⟩),
            hEq ▸ (st c).disc.range_core_subset ⟨y, rfl⟩⟩
        refine ⟨eP.symm ⟨c, hmem⟩, ?_⟩
        change (eP (eP.symm ⟨c, hmem⟩)).1 = c
        rw [eP.apply_symm_apply]
      have hD'_prev_half : ∀ (jP : Fin hPrev_fin.toFinset.card) (x y : ClosedD2),
          D'.disc.core x = (st (prevIdx jP)).disc.core y →
            ‖x.1‖ < 1 / 2 ∧ ‖y.1‖ < 1 / 2 ∧
            IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (st (prevIdx jP)).disc) x.1 y.1 := by
        intro jP x y hEq
        obtain ⟨hx, _, htr⟩ := hD'_prev jP x y hEq
        refine ⟨hx, ?_, htr⟩
        by_contra hge_y; push Not at hge_y
        have hy_eq : (st (prevIdx jP)).disc.core y = (C0 (prevIdx jP)).disc.core y :=
          hcol (prevIdx jP) (y, ⟨0, mem_closedBall_self zero_le_one⟩) hge_y
        obtain ⟨w, hw⟩ := hD'_base (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        obtain ⟨q', hq'_lt, hq'_eq⟩ := hC0_inner_orig c₀ x w hx
        exact hC0_outer_disj_inner_orig (prevIdx jP) y _ c₀.2 q' hge_y hq'_lt
          ((hEq.trans hy_eq).symm.trans (hw.trans hq'_eq))
      refine ⟨st', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; by_cases h : c = c₀
        · subst h; rw [hst'_c0]; exact hD'_sub
        · rw [hst'_ne h]; exact hsub c
      · intro c p; by_cases h : c = c₀
        · subst h; rw [hst'_c0]; exact hD'_base p
        · rw [hst'_ne h]; exact hbase c p
      · intro c p hp; by_cases h : c = c₀
        · subst h; rw [hst'_c0]; exact hD'_col p hp
        · rw [hst'_ne h]; exact hcol c p hp
      · intro c hc
        have hne : c ≠ c₀ := fun h => by rw [h, hc₀_eq] at hc; omega
        rw [hst'_ne hne]; exact hge c (Nat.le_of_succ_le hc)
      · intro c hc; by_cases h : c = c₀
        · subst h; rw [hst'_c0]; exact hD'_finDP
        · rw [hst'_ne h]; exact hfinDP c (hlt_of_ne hc h)
      · intro c hc; by_cases h : c = c₀
        · subst h; rw [hst'_c0]; exact hD'_self
        · rw [hst'_ne h]; exact hself c (hlt_of_ne hc h)
      · intro c₁ c₂ h1 h2 hne
        by_cases hc1 : c₁ = c₀
        · subst hc1
          have hc2 : c₂ ≠ c₀ := hne.symm
          have h2lt : e_emb c₂ < n := hlt_of_ne h2 hc2
          rw [hst'_c0, hst'_ne hc2]
          by_cases hmem : c₂ ∈ hPrev_fin.toFinset
          · let jP := eP.symm ⟨c₂, hmem⟩
            have hjP : prevIdx jP = c₂ := by change (eP (eP.symm ⟨c₂, hmem⟩)).1 = c₂; rw [eP.apply_symm_apply]
            rw [← hjP]; exact ⟨hD'_prev_half jP, hD'_prevF jP⟩
          · have hEmpty : ∀ x y : ClosedD2, D'.disc.core x ≠ (st c₂).disc.core y := fun x y hEq => by
              obtain ⟨jP, hjP⟩ := hMemPrev h2lt hEq
              exact hmem (hjP ▸ (eP jP).2)
            refine ⟨fun x y hEq => False.elim (hEmpty x y hEq), Set.finite_empty.subset fun p hp => False.elim (hEmpty p.1 p.2 hp)⟩
        · by_cases hc2 : c₂ = c₀
          · subst hc2
            have h1lt : e_emb c₁ < n := hlt_of_ne h1 hc1
            rw [hst'_ne hc1, hst'_c0]
            by_cases hmem : c₁ ∈ hPrev_fin.toFinset
            · let jP := eP.symm ⟨c₁, hmem⟩
              have hjP : prevIdx jP = c₁ := by change (eP (eP.symm ⟨c₁, hmem⟩)).1 = c₁; rw [eP.apply_symm_apply]
              rw [← hjP]
              refine ⟨fun x y hEq => ?_, ?_⟩
              · obtain ⟨hy, hx, htr⟩ := hD'_prev_half jP y x hEq.symm
                exact ⟨hx, hy, hTrSymm htr⟩
              · exact ((hD'_prevF jP).image Prod.swap).subset fun p hp => ⟨(p.2, p.1), hp.symm, rfl⟩
            · have hEmpty : ∀ x y : ClosedD2, (st c₁).disc.core x ≠ D'.disc.core y := fun x y hEq => by
                obtain ⟨jP, hjP⟩ := hMemPrev h1lt hEq.symm
                exact hmem (hjP ▸ (eP jP).2)
              refine ⟨fun x y hEq => False.elim (hEmpty x y hEq), Set.finite_empty.subset fun p hp => False.elim (hEmpty p.1 p.2 hp)⟩
          · rw [hst'_ne hc1, hst'_ne hc2]
            exact hcross c₁ c₂ (hlt_of_ne h1 hc1) (hlt_of_ne h2 hc2) hne
      · intro c α u v hEq; by_cases h : c = c₀
        · subst h; rw [hst'_c0] at hEq ⊢
          obtain ⟨jB, hjB⟩ := hMemBase hEq
          rw [← hjB] at hEq ⊢
          exact ⟨(hD'_mb_in jB u v hEq).1, (hD'_mb_in jB u v hEq).2, hD'_mb_tr jB u v hEq⟩
        · rw [hst'_ne h] at hEq ⊢; exact hhit c α u v hEq
      · intro c α; by_cases h : c = c₀
        · subst h; rw [hst'_c0]
          by_cases hmem : α ∈ hBase_fin.toFinset
          · let jB := eB.symm ⟨α, hmem⟩
            have hjB : baseIdx jB = α := by change (eB (eB.symm ⟨α, hmem⟩)).1 = α; rw [eB.apply_symm_apply]
            rw [← hjB]; exact hD'_mb_pair jB
          · have hEmpty : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (M0 α).disc.core p.2} = ∅ := by
              ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hEq; obtain ⟨jB, hjB⟩ := hMemBase hEq; exact hmem (hjB ▸ (eB jB).2)
            exact ⟨{
              finite := hEmpty ▸ Set.finite_empty
              inv := fun p => False.elim (by rw [hEmpty] at p; exact p.2)
              involutive := fun p => False.elim (by rw [hEmpty] at p; exact p.2)
              no_fixed := fun p => False.elim (by rw [hEmpty] at p; exact p.2)
              sign_abs := fun p => False.elim (by rw [hEmpty] at p; exact p.2)
              opposite := fun p => False.elim (by rw [hEmpty] at p; exact p.2)
              hit := fun p => p.2
              fill := fun p => False.elim (by rw [hEmpty] at p; exact p.2)
            }⟩
        · rw [hst'_ne h]; exact hpair c α
      · intro c hc α u v hEq; by_cases h : c = c₀
        · subst h; rw [hst'_c0] at hEq ⊢
          obtain ⟨jB, hjB⟩ := hMemBase hEq
          refine ⟨?_, ?_, ?_⟩
          · intro u' hu'
            exact hD'_noSelfOnBase jB u v (hjB.symm ▸ hEq) u' hu'
          · intro v' hv'
            by_contra hvne
            have hmemZ : (M0 α).disc.core v ∈ Z_av :=
              Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨jB, (v, v'), ⟨Ne.symm hvne, hjB.symm ▸ hv'.symm⟩, hjB ▸ rfl⟩))
            exact Set.disjoint_left.mp hD'_disjZ ⟨u, rfl⟩ (hEq ▸ hmemZ)
          · intro β w hneβ hEqβ
            obtain ⟨jB₂, hjB₂⟩ := hMemBase (hEq.trans hEqβ)
            have hjne : jB₂ ≠ jB := fun h => hneβ (hjB.symm.trans ((congrArg baseIdx h).symm.trans hjB₂))
            have hmemZ : (M0 α).disc.core v ∈ Z_av :=
              Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨jB, Set.mem_iUnion.mpr ⟨⟨jB₂, hjne⟩,
                (v, w), by rw [hjB, hjB₂]; exact hEqβ, by rw [hjB]⟩⟩))
            exact Set.disjoint_left.mp hD'_disjZ ⟨u, rfl⟩ (hEq ▸ hmemZ)
        · rw [hst'_ne h] at hEq ⊢; exact hno1 c (hlt_of_ne hc h) α u v hEq
      · intro c₁ c₂ h1 h2 hne α u₁ u₂ v hEq1 hEq2
        by_cases hc1 : c₁ = c₀
        · subst hc1
          have hc2 : c₂ ≠ c₀ := hne.symm
          rw [hst'_c0] at hEq1; rw [hst'_ne hc2] at hEq2
          obtain ⟨jB, hjB⟩ := hMemBase hEq1
          obtain ⟨jP, hjP⟩ := hMemPrev (hlt_of_ne h2 hc2) (hEq1.trans hEq2.symm)
          have hmemZ : (M0 α).disc.core v ∈ Z_av :=
            Or.inr (Set.mem_iUnion.mpr ⟨jP, Set.mem_iUnion.mpr ⟨jB,
              (u₂, v), by rw [hjP, hjB]; exact hEq2, by rw [hjB]⟩⟩)
          exact Set.disjoint_left.mp hD'_disjZ ⟨u₁, rfl⟩ (hEq1 ▸ hmemZ)
        · by_cases hc2 : c₂ = c₀
          · subst hc2
            rw [hst'_ne hc1] at hEq1; rw [hst'_c0] at hEq2
            obtain ⟨jB, hjB⟩ := hMemBase hEq2
            obtain ⟨jP, hjP⟩ := hMemPrev (hlt_of_ne h1 hc1) (hEq2.trans hEq1.symm)
            have hmemZ : (M0 α).disc.core v ∈ Z_av :=
              Or.inr (Set.mem_iUnion.mpr ⟨jP, Set.mem_iUnion.mpr ⟨jB,
                (u₁, v), by rw [hjP, hjB]; exact hEq1, by rw [hjB]⟩⟩)
            exact Set.disjoint_left.mp hD'_disjZ ⟨u₂, rfl⟩ (hEq2 ▸ hmemZ)
          · rw [hst'_ne hc1] at hEq1; rw [hst'_ne hc2] at hEq2
            exact hno2 c₁ c₂ (hlt_of_ne h1 hc1) (hlt_of_ne h2 hc2) hne α u₁ u₂ v hEq1 hEq2
    · exact ⟨st, hsub, hbase, hcol, fun c hc => hge c (Nat.le_of_succ_le hc),
        fun c hc => hfinDP c (lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hex ⟨c, h⟩)),
        fun c hc => hself c (lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hex ⟨c, h⟩)),
        fun c₁ c₂ h1 h2 => hcross c₁ c₂ (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (fun h => hex ⟨c₁, h⟩))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => hex ⟨c₂, h⟩)),
        hhit, hpair,
        fun c hc => hno1 c (lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (fun h => hex ⟨c, h⟩)),
        fun c₁ c₂ h1 h2 => hno2 c₁ c₂ (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) (fun h => hex ⟨c₁, h⟩))
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) (fun h => hex ⟨c₂, h⟩))⟩
  -- Run the recursion and prove stabilization after step `e_emb c + 1`!
  let seq : ∀ n : ℕ, StepState n := Nat.rec st0 nextState
  have hStep_stab : ∀ (n : ℕ) (c : Sub24ParCapIdx S1), e_emb c < n → (seq (n + 1)).1 c = (seq n).1 c := by
    intro n c hlt
    change (nextState n (seq n)).1 c = (seq n).1 c
    rcases seq n with ⟨st, hsub, hbase, hcol, hge, hfinDP, hself, hcross, hhit, hpair, hno1, hno2⟩
    dsimp only [nextState]
    split_ifs with hex
    · have hne : c ≠ hex.choose := fun h => by rw [h, hex.choose_spec] at hlt; exact lt_irrefl _ hlt
      simp [hne]
    · rfl
  have hSeq_stab : ∀ (c : Sub24ParCapIdx S1) (m : ℕ), e_emb c < m → (seq m).1 c = (seq (e_emb c + 1)).1 c := by
    intro c m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hm)
    clear hm
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact (hStep_stab (e_emb c + 1 + k) c (by omega)).trans ih
  let C_par : ∀ c : Sub24ParCapIdx S1, SmoothCap4D (sub24_parCapBdry S1 hG_eq c) :=
    fun c => (seq (e_emb c + 1)).1 c
  have hCpar_sub_orig : ∀ c, Set.range (C_par c).disc.framing ⊆ Set.range (C0 c).disc.framing :=
    fun c => (seq (e_emb c + 1)).2.1 c
  have hCpar_open_sub : ∀ c,
      (C_par c).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ⊆
        (C0 c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    fun c => sub24_open_core_subset_of_framing_subset (hCpar_sub_orig c)
  have hClearC0 := fun c => sub24_parCap0_clearances outCaps S1 hClear hG_eq hB_A hB_B c
  refine ⟨{
    hG_eq := hG_eq
    hB_A := hB_A
    hB_B := hB_B
    C_par := C_par
    hCpar_sub_orig := hCpar_sub_orig
    hCpar_collar := fun c => (seq (e_emb c + 1)).2.2.2.1 c
    hCpar_small := fun c => (hClearC0 c).1.mono (hCpar_sub_orig c)
    hCpar_finDP := fun c => (seq (e_emb c + 1)).2.2.2.2.2.1 c (Nat.lt_succ_self _)
    hCpar_self_inner := fun c => (seq (e_emb c + 1)).2.2.2.2.2.2.1 c (Nat.lt_succ_self _)
    hCpar_cross_good := fun c₁ c₂ hne => by
      let N := max (e_emb c₁) (e_emb c₂) + 1
      have h1 : (seq N).1 c₁ = C_par c₁ := hSeq_stab c₁ N (by omega)
      have h2 : (seq N).1 c₂ = C_par c₂ := hSeq_stab c₂ N (by omega)
      have hcr := (seq N).2.2.2.2.2.2.2.1 c₁ c₂ (by omega) (by omega) hne
      rwa [h1, h2] at hcr
    hCpar_open_disj_stage1 := fun c m => (hClearC0 c).2.1 m |>.mono_left (hCpar_open_sub c)
    hCpar_clear_ext := fun c =>
      (hClearC0 c).2.2.1.mono_left ((C_par c).disc.range_core_subset.trans (hCpar_sub_orig c))
    hCpar_open_clear_bodyNeckSlab := fun c => (hClearC0 c).2.2.2.1.mono_left (hCpar_open_sub c)
    hCpar_open_clear_v0Stage4Obs := fun c => (hClearC0 c).2.2.2.2.1.mono_left (hCpar_open_sub c)
    hCpar_open_clear_crescent := fun c m => (hClearC0 c).2.2.2.2.2 m |>.mono_left (hCpar_open_sub c)
    hCpar_lf := hC0_lf.subset hCpar_sub_orig
    hM0_lf := hM0_lf
    hM0_hit_inner := fun α β u v hne hEq =>
      ⟨((hTransfer (Sum.inr α) (Sum.inr β)).1 u v (fun h => hne (by injection h with h1 h2; exact Prod.ext (Sum.inr.inj h1) h2)) hEq).1,
       ((hTransfer (Sum.inr α) (Sum.inr β)).1 u v (fun h => hne (by injection h with h1 h2; exact Prod.ext (Sum.inr.inj h1) h2)) hEq).2.1⟩
    hM0_hit_transv := fun α β u v hne hEq =>
      ((hTransfer (Sum.inr α) (Sum.inr β)).1 u v (fun h => hne (by injection h with h1 h2; exact Prod.ext (Sum.inr.inj h1) h2)) hEq).2.2
    hM0_pair_slab := fun α β => by
      obtain ⟨_, pM, hD⟩ := hTransfer (Sum.inr α) (Sum.inr β)
      simp only [Sum.elim_inr] at pM hD
      let SM := {p : ClosedD2 × ClosedD2 |
          ((Sum.inr α : SwarmV5.SwarmCombinedCapIdx S1), p.1) ≠ (Sum.inr β, p.2) ∧
          (M0 α).disc.core p.1 = (M0 β).disc.core p.2}
      let S0 := {p : ClosedD2 × ClosedD2 |
          (α, p.1) ≠ (β, p.2) ∧ (M0 α).disc.core p.1 = (M0 β).disc.core p.2}
      let toSM : S0 → SM := fun p =>
        ⟨p.1, ⟨fun h => p.2.1 (by injection h with h1 h2; exact Prod.ext (Sum.inr.inj h1) h2), p.2.2⟩⟩
      let ofSM : SM → S0 := fun q =>
        ⟨q.1, ⟨fun h => q.2.1 (by injection h with h1 h2; exact Prod.ext (congrArg Sum.inr h1) h2), q.2.2⟩⟩
      refine ⟨{
        finite := pM.finite.subset fun p hp => (toSM ⟨p, hp⟩).2
        inv := fun p => ofSM (pM.inv (toSM p))
        involutive := fun p => Subtype.ext (by
          change (pM.inv (pM.inv (toSM p))).1 = (toSM p).1
          exact congrArg Subtype.val (pM.involutive (toSM p)))
        no_fixed := fun p h => pM.no_fixed (toSM p) (Subtype.ext (by
          have hv : (ofSM (pM.inv (toSM p))).1 = p.1 := congrArg Subtype.val h
          exact hv))
        sign_abs := fun p => pM.sign_abs (toSM p)
        opposite := fun p => pM.opposite (toSM p)
        hit := fun p => p.2.2
        fill := fun p => pM.fill (toSM p)
      }, fun p => hD (toSM p)⟩
    hHit_inner := fun c α u v hEq =>
      ⟨((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.1 c α u v hEq).1,
       ((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.1 c α u v hEq).2.1⟩
    hHit_transv := fun c α u v hEq =>
      ((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.1 c α u v hEq).2.2
    hPair_par_base := fun c α => Classical.choice ((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.2.1 c α)
    hNoDP_Cpar_on_M0 := fun c α u v hEq =>
      ((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.2.2.1 c (Nat.lt_succ_self _) α u v hEq).1
    hNoDP_M0_on_Cpar := fun c α u v hEq =>
      ((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.2.2.1 c (Nat.lt_succ_self _) α u v hEq).2.1
    hNoCross_M0_on_Cpar := fun c α β u v w hne hEq =>
      ((seq (e_emb c + 1)).2.2.2.2.2.2.2.2.2.2.1 c (Nat.lt_succ_self _) α u v hEq).2.2 β w hne
    hNoCross_Cpar_on_M0 := fun c₁ c₂ α u₁ u₂ v hne hEq => by
      let N := max (e_emb c₁) (e_emb c₂) + 1
      have h1 : (seq N).1 c₁ = C_par c₁ := hSeq_stab c₁ N (by omega)
      have h2 : (seq N).1 c₂ = C_par c₂ := hSeq_stab c₂ N (by omega)
      have hno := (seq N).2.2.2.2.2.2.2.2.2.2.2 c₁ c₂ (by omega) (by omega) hne α u₁ u₂ v
      rw [h1, h2] at hno
      exact hno hEq
  }⟩

end Stage0CleanFamily

#print axioms sub24_stage0_clean_family_exists

end Poincare4DModern.Core

