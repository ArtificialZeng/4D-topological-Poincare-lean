import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C2_Stage1ExtHandoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B0: Top-Down Assembly (`k = 2` Pieces)
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D`)

MSG 19+20 Assembly-Theorem-First module for `Sub2.5` Piece 3 (`ChildB`: meridian-tubed top caps
`CB` sliding off `s2bShellPinched ... ∘ torusBasisBMap` along Stage-1 torus `(S1.t k_y).torusMap j_y`
and straightened Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ k_y` into a localized
`V0_02B`-style dual sphere `S_dual k_y` built from `sep.M_B1 k_y`):

1. **Concrete Shell & Meridian-Corridor Interface (`S31CSub25ConcreteShellBodySpec`)**:
   Records the concrete `s2bShellPinched` parameters, injective Stage-1 torus neighborhood, and
   4-leg meridian-tube corridor clearance of a Stage-2 body family `Body : Extra05ESub25BodyData G`
   (matching `S2B_04B2B.S2BGlobalShellPlan` and `S2B_04B2C2.S2BGlobalBodyData`).
2. **Named Remaining Piece `P₁` (`S31CSub25DualSpherePiece`)**:
   Builds the localized punctured dual sphere cap `D_sph : SmoothCap4D b_punc` around `x_hit k` on
   the straightened Stage-1 retained base `F_str := (S1.B.base k).F (S1.ρ k) ∘ Φ_str` with exact
   meridian attaching circle `u_base = x_hit + ρ_punc • w`, `v_base = (1 + ε_punc) • u`, global
   4D framing inside `(Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing`,
   global `b_A ∪ b_B` / `exactNeckAndSlab` / Stage-1 / `Z_body` clearance, finite double points,
   and inner transverse `SwarmFilledPairing` against every `sep.M_B1 m` at `extra05_r1CapRadius η_fill`.
3. **Named Remaining Piece `P₂` (`S31CSub25MeridianTubePiece`)**:
   Builds the embedded 4D framed meridian tube from `bB` (`s2bShellPinched ... ∘ torusBasisBMap`)
   along the 4-leg Stage-1 torus corridor, across `hseam_glue` onto `F_str` at `‖v_base‖ = 1 + ε_punc / 2`,
   to `x_hit k`, expands radially to `‖v_base‖ = 1 + ε_punc` matching `b_punc`, and glues smoothly
   onto `D_sph` via `glueSmooth4DAlongSeam` (putting `D_sph` inside `{‖u‖ < 1/2}`!).
4. **Top-Down Assembly Theorem (`s31c_sub25_childB_of_pieces`, `k = 2`)**:
   Plugs `P₁` + `P₂` directly into literal `Extra05ESub25ChildBData Body` (`05E_04B_Assembly_4D`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Explicit 4-Leg Meridian-Tube Model Corridor on a Stage-1 Torus -/

section MerTubeModelCorridor

/-- Torus point `(Θ, Φ)` along the meridian slide at angle `α` from `-e₀` and cross-angle `ψ` from `+e₀`:
- Case A (`isB = false`): `(rotAngle2D α torusAntiE0, rotAngle2D ψ torusBaseE0)`,
- Case B (`isB = true`):  `(rotAngle2D ψ torusBaseE0, rotAngle2D α torusAntiE0)`. -/
def s31cMerTubeTorusPt (isB : Bool) (α ψ : ℝ) : Euc 2 × Euc 2 :=
  if isB then (rotAngle2D ψ torusBaseE0, rotAngle2D α torusAntiE0)
  else (rotAngle2D α torusAntiE0, rotAngle2D ψ torusBaseE0)

/-- Exact seam angle `arccos (31 / 32)` where `‖rotAngle2D (-θ) torusBaseE0 - torusBaseE0‖² = 1 / 16`. -/
def s31cMerTubeSeamAngle : ℝ := Real.arccos (31 / 32 : ℝ)

/-- Seam angle measured from `-e₀`: `α_seam := π - s31cMerTubeSeamAngle`. -/
def s31cMerTubeSeamAlpha : ℝ := Real.pi - s31cMerTubeSeamAngle

lemma s31cMerTubeSeamAngle_bounds :
    0 < s31cMerTubeSeamAngle ∧ s31cMerTubeSeamAngle < Real.pi / 4 := by
  unfold s31cMerTubeSeamAngle
  constructor
  · exact Real.arccos_pos.mpr (by norm_num)
  · have hcos_lt : Real.cos (Real.pi / 4) < 31 / 32 := by
      rw [Real.cos_pi_div_four]
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    have hpi : Real.arccos (Real.cos (Real.pi / 4)) = Real.pi / 4 :=
      Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← hpi]
    exact Real.strictAntiOn_arccos ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      ⟨by norm_num, by norm_num⟩ hcos_lt

lemma s31cMerTubeSeamAlpha_rotAngle :
    rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 = rotAngle2D (-s31cMerTubeSeamAngle) torusBaseE0 := by
  unfold s31cMerTubeSeamAlpha
  rw [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0]
  ext i; fin_cases i
  · simp [Real.cos_pi_sub, Real.cos_neg]
  · simp [Real.sin_pi_sub, Real.sin_neg]

lemma s31cMerTubeSeamAlpha_dist_sq :
    ‖rotAngle2D s31cMerTubeSeamAlpha torusAntiE0 - torusBaseE0‖ ^ 2 = 1 / 16 := by
  rw [s31cMerTubeSeamAlpha_rotAngle, rotAngle2D_torusBaseE0]
  have hcos : Real.cos (-s31cMerTubeSeamAngle) = 31 / 32 := by
    rw [Real.cos_neg]; exact Real.cos_arccos (by norm_num) (by norm_num)
  have hsq : Real.cos (-s31cMerTubeSeamAngle) ^ 2 + Real.sin (-s31cMerTubeSeamAngle) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [hcos, hsq]

/-- Compact 4-leg model meridian-tube path in `Euc4` (`torusThickOpenDom` around `S1.t t`):
- **Leg 1** (`r = r_gap`, `α ∈ [τ, 7/64]`, `ψ` linearly from `φ` to `0`, all `‖v‖ = r_gap`):
  stays inside `s2bTorusAwayCompact isB` in the empty radial gap below shell `p`;
- **Leg 2** (`α = 7/64`, `ψ = 0`, `r ∈ [r_cross, r_gap]`, all `‖v‖ = r`):
  drops radially at `α = 7/64` (strictly past every shell's `|τ| ≤ 5/64`);
- **Leg 3** (`r = r_cross`, `α ∈ [7/64, π/2]`, `ψ = 0`, all `‖v‖ = r_cross`):
  crosses out of `|α| ≤ 1/8` (`basisB` / `basisA` opposite-cap collar) at `r_cross`;
- **Leg 4** (`α = π/2, ψ = 0, r ∈ [r_seam, r_cross]` then `r = r_seam, α ∈ [π/2, s31cMerTubeSeamAlpha], ψ = 0`):
  drops to `r_seam` and slides cleanly to the exact Stage-1 puncture seam `torusPuncturedBdry`! -/
def s31cMerTubeModelPath (isB : Bool) (τ φ r_gap r_cross r_seam : ℝ) : Set Euc4 :=
  {z : Euc4 | ∃ (α ψ r : ℝ) (u : Euc 2), ‖u‖ = 1 ∧
    z = torusThickMap (s31cMerTubeTorusPt isB α ψ).1 (s31cMerTubeTorusPt isB α ψ).2 (r • u) ∧
    ( (α ∈ Set.Icc τ (7 / 64 : ℝ) ∧ ψ ∈ Set.Icc (min φ 0) (max φ 0) ∧ r = r_gap) ∨
      (α = 7 / 64 ∧ ψ = 0 ∧ r ∈ Set.Icc r_cross r_gap) ∨
      (α ∈ Set.Icc (7 / 64 : ℝ) (Real.pi / 2) ∧ ψ = 0 ∧ r = r_cross) ∨
      (α = Real.pi / 2 ∧ ψ = 0 ∧ r ∈ Set.Icc r_seam r_cross) ∨
      (α ∈ Set.Icc (Real.pi / 2) s31cMerTubeSeamAlpha ∧ ψ = 0 ∧ r = r_seam) )}

/-- Open shell-exit collar (`0 < t ≤ δ_exit`) pushing `torusBasisBMap` strictly outward in `v_shell`
(`‖v_shell‖ = 1 + t > 1`) off shell `p` itself. -/
def s31cShellExitOpenSet (isB : Bool) (τ φ s ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (δ_exit : ℝ) : Set Euc4 :=
  s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn ''
    {z : Euc4 | ∃ (u y : Euc 2) (t : ℝ), ‖u‖ = 1 ∧ ‖y‖ ≤ 1 ∧ 0 < t ∧ t ≤ δ_exit ∧
      z = torusThickMap (rotAngle2D ((1 / 8 : ℝ) * y 0) torusAntiE0) u
        ((1 + t) • rotAngle2D ((1 / 8 : ℝ) * y 1) torusAntiE0)}

end MerTubeModelCorridor

/-! ## Section 2: Concrete Body Shell Specification & Named Pieces `P₁`, `P₂` (Free Radii — Zero `isDefEq` Blowup) -/

section ChildBInterfaces

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Concrete `s2bShellPinched` shell-boundary + meridian-corridor specification on a Stage-2 body
family `Body : Extra05ESub25BodyData G`, matching `S2BGlobalShellPlan` and `S2BGlobalBodyData`. -/
structure S31CSub25ConcreteShellBodySpec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G) where
  /-- Global Stage-2 body carrier union `Z_body := ⋃ y, (Body.branch y).bodyEnv` is closed. -/
  hBody_union_cl : IsClosed (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)
  /-- Global Stage-2 body carrier union avoids every Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ k`. -/
  hBody_disj_retBase : ∀ k : Qv.Q.S.κ,
    Disjoint (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)
      (S1.B.swarmRetainedBase S1.ρ k)
  /-- Global Stage-2 body carrier union avoids every `Set.range (sep.M_B1 m).disc.core ∪ exactNeckAndSlab Qv m`. -/
  hBody_clear_exact : ∀ m : Qv.Q.S.κ,
    Disjoint (⋃ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch y).bodyEnv)
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  /-- Injective open chart neighborhoods `V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1` around Stage-1 tori. -/
  V_inj : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set Euc4
  hVinj_open : ∀ t, IsOpen (V_inj t)
  hMod_Vinj : ∀ t, modelPuncturedTorus4D ⊆ V_inj t
  hVinj_dom : ∀ t, V_inj t ⊆ (S1.t t.1).torusOpenDom t.2.1
  hVinj_inj : ∀ t, Set.InjOn ((S1.t t.1).torusMap t.2.1) (V_inj t)
  /-- Per-puncture concrete `s2bShellPinched` parameters and 4-leg meridian corridor clearance. -/
  τ_star : ∀ x, Fin (Body.branch x).genus → ℝ
  φ_star : ∀ x, Fin (Body.branch x).genus → ℝ
  s_star : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_s : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_t0 : ∀ x, Fin (Body.branch x).genus → ℝ
  ε_t1 : ∀ x, Fin (Body.branch x).genus → ℝ
  sgn : ∀ x, Fin (Body.branch x).genus → Bool
  hp_params : ∀ x j, S2BShellParams (τ_star x j) (φ_star x j) (s_star x j) (ε_s x j) (ε_t0 x j) (ε_t1 x j)
  hτ_pos : ∀ x j, 0 < τ_star x j
  hbB_shell : ∀ x j (q : attachingRegion),
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    ((Body.branch x).bB j).map q =
      (S1.t t.1).torusMap t.2.1
        (s2bShellPinched y.2.1.isRight (τ_star x j) (φ_star x j) (s_star x j)
          (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (torusBasisBMap q))
  /-- Open shell-exit & 4-leg meridian-corridor radii clearing all Stage-2 bodies inside control-diameter `U_mer`. -/
  δ_exit : ∀ x, Fin (Body.branch x).genus → ℝ
  r_gap : ∀ x, Fin (Body.branch x).genus → ℝ
  r_cross : ∀ x, Fin (Body.branch x).genus → ℝ
  r_seam : ∀ x, Fin (Body.branch x).genus → ℝ
  hRadii : ∀ x j,
    0 < δ_exit x j ∧ δ_exit x j ≤ 1 / 16 ∧
    1 < r_seam x j ∧ r_seam x j ≤ r_cross x j ∧ r_cross x j ≤ r_gap x j ∧
    r_gap x j < 1 + ε_s x j - ε_t0 x j ∧
    1 + ε_s x j - (1 + δ_exit x j) * ε_t0 x j < r_gap x j
  hExit_sub_Vinj : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    s31cShellExitOpenSet y.2.1.isRight (τ_star x j) (φ_star x j) (s_star x j)
      (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (δ_exit x j) ⊆ V_inj t
  hPath_sub_Vinj : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    s31cMerTubeModelPath y.2.1.isRight (τ_star x j) (φ_star x j)
      (r_gap x j) (r_cross x j) (r_seam x j) ⊆ V_inj t
  hExit_disj_body : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    Disjoint
      ((S1.t t.1).torusMap t.2.1 ''
        s31cShellExitOpenSet y.2.1.isRight (τ_star x j) (φ_star x j) (s_star x j)
          (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (δ_exit x j))
      (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)
  hPath_disj_body : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    Disjoint
      ((S1.t t.1).torusMap t.2.1 ''
        s31cMerTubeModelPath y.2.1.isRight (τ_star x j) (φ_star x j)
          (r_gap x j) (r_cross x j) (r_seam x j))
      (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)
  hPath_disj_obs : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    let Z_obs_t : Set M :=
      stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
    Disjoint
      ((S1.t t.1).torusMap t.2.1 ''
        (s31cShellExitOpenSet y.2.1.isRight (τ_star x j) (φ_star x j) (s_star x j)
          (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (δ_exit x j) ∪
         s31cMerTubeModelPath y.2.1.isRight (τ_star x j) (φ_star x j)
          (r_gap x j) (r_cross x j) (r_seam x j)))
      Z_obs_t
  /-- Control-diameter open neighborhood `U_mer x j` containing `(S1.T t.1)` and the shell/corridor path. -/
  U_mer : ∀ x, Fin (Body.branch x).genus → Set M
  hUmer_open : ∀ x j, IsOpen (U_mer x j)
  hUmer_small : ∀ x j, HasControlDiameter r η (U_mer x j)
  hUmer_stage1 : ∀ x j,
    let t := s2bParBranchTorusIdx ((Body.branch x).target j)
    (S1.T t.1).stage.toThickened.thickening ⊆ U_mer x j
  hUmer_exit_path : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    (S1.t t.1).torusMap t.2.1 ''
      (s31cShellExitOpenSet y.2.1.isRight (τ_star x j) (φ_star x j) (s_star x j)
        (ε_s x j) (ε_t0 x j) (ε_t1 x j) (sgn x j) (δ_exit x j) ∪
       s31cMerTubeModelPath y.2.1.isRight (τ_star x j) (φ_star x j)
        (r_gap x j) (r_cross x j) (r_seam x j)) ⊆ U_mer x j

/-- **Output of Piece 1 (`S31CSub25PuncturedDualSphere`)**:
Localized punctured dual sphere cap `D_sph : SmoothCap4D b_punc` for label `k : Qv.Q.S.κ`,
attached along the exact meridian circle `u_base = x_hit + ρ_punc • w`, `v_base = (1 + ε_punc) • u`
in the straightened Stage-1 retained-base chart `F_str := (S1.B.base k).F (S1.ρ k) ∘ Φ_str`,
completely disjoint from `S1.B.swarmRetainedBase S1.ρ k`, all Stage-1 tori, all `Z_body`,
all `.localFill`, all outer collars, all `exactNeckAndSlab`, and all `b_A ∪ b_B`, with finite
double points and controlled `SwarmFilledPairing`s against every `sep.M_B1 m` at radius `η_cap`. -/
structure S31CSub25PuncturedDualSphere
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ) where
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  Φ_str : SmoothEucDiffeo 4
  hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hΦ_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
    Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ρ_punc : ℝ
  ε_punc : ℝ
  hρ_pos : 0 < ρ_punc
  hρ_lt_box : 2 * ρ_punc < r_str_box
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  /-- Straightened chart `F_str := (S1.B.base k).F (S1.ρ k) ∘ Φ_str` is regular & injective on `A_ret × B(0, 1 + 2*ε_punc)`. -/
  hFstr_open_dom : ∃ U_ret : Set Euc4, IsOpen U_ret ∧
    euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret ∧
    (∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)) ∧
    Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hb_punc_eq : ∀ q : attachingRegion,
    b_punc.map q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)
      (euc2ProdToEuc4 (x_hit.1 + ρ_punc • q.1.2.1, (1 + ε_punc) • q.1.1.1))
  D_sph : SmoothCap4D b_punc
  /-- `D_sph` open interior is disjoint from the inner meridian-arrival shell `1 < ‖v‖ ≤ 1 + ε_punc` around `A_ret`. -/
  hOpen_disj_innerShell : Disjoint
    (D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})))
  hFin : D_sph.disc.doublePoints.Finite
  hFraming_sub : Set.range D_sph.disc.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_stage1 : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_body : Disjoint (Set.range D_sph.disc.framing) Z_body
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range D_sph.disc.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  hHit_inner : ∀ m (u v : ClosedD2),
    D_sph.disc.core u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hHit_transv : ∀ m (u v : ClosedD2),
    D_sph.disc.core u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1
  hPair : ∀ m : Qv.Q.S.κ,
    Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
      D_sph.disc.core (sep.M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 | D_sph.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))

/-- **Output of Piece 2 (`S31CSub25SingleChildBCap`)**:
Single meridian-tubed top cap `CB : SmoothCap4D ((Body.branch x).bB j)` together with its
control-diameter meridian-tube envelope `merTube`. -/
structure S31CSub25SingleChildBCap
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) where
  CB : SmoothCap4D ((Body.branch x).bB j)
  hFin : CB.disc.doublePoints.Finite
  hOpen_disj_stage1 : ∀ l,
    Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (S1.T l).stage.toThickened.thickening
  hOpen_disj_body : ∀ y,
    Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Body.branch y).bodyEnv
  hOpen_disj_ext :
    Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
  hInner_clear_capBdy : ∀ m,
    Disjoint (CB.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hClear_neckSlab : ∀ m,
    Disjoint (Set.range CB.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  merTube : Set M
  S_dual : Set M
  hMer_small : HasControlDiameter r η merTube
  hSdual_sub :
    let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    S_dual ⊆ (Qv.Q.cornerChart k_y).chart.imgBall ∪ Set.range (sep.M_B1 k_y).disc.framing
  hMerS : (merTube ∩ S_dual).Nonempty
  hSub_merS : Set.range CB.disc.framing ⊆ merTube ∪ S_dual
  hHit_inner : ∀ m (u v : ClosedD2),
    CB.disc.core u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2
  hHit_transv : ∀ m (u v : ClosedD2),
    CB.disc.core u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D CB.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1
  hPair : ∀ m,
    Nonempty (SwarmV5.SwarmFilledPairing r η_cap (v0Stage4Obs Qv)
      CB.disc.core (sep.M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 | CB.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D CB.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))

/-- **Named Remaining Piece `P₁` (`S31CSub25DualSpherePiece`)**:
Constructs `S31CSub25PuncturedDualSphere` for every `k : Qv.Q.S.κ` and every closed `Z_body`
avoiding `⋃ m, swarmRound2ExactDualCore Qv m (sep.M_B1 m)` and `S1.B.swarmRetainedBase S1.ρ k`,
given Stage-1's `S2BOwnBaseProbe`. -/
def S31CSub25DualSpherePiece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (Z_body : Set M),
        IsClosed Z_body →
        (∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) →
        (∀ k : Qv.Q.S.κ, Disjoint Z_body (S1.B.swarmRetainedBase S1.ρ k)) →
        ∀ k : Qv.Q.S.κ, Nonempty (S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)

/-- **Named Remaining Piece `P₂` (`S31CSub25MeridianTubePiece`)**:
Given a concrete `S31CSub25ConcreteShellBodySpec Body`, a puncture `(x, j)` targeting `k_y`, and a
punctured localized dual sphere `Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k_y`,
builds the embedded 4D framed meridian tube along the 4-leg torus path + seam + straightened base
arc into `Sph.b_punc` and glues it smoothly onto `Sph.D_sph` to yield `S31CSub25SingleChildBCap Body x j`. -/
def S31CSub25MeridianTubePiece : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (extra05E_sub25_initCap sep) P.orient
        (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
      (Body : Extra05ESub25BodyData G),
      S31CSub25ConcreteShellBodySpec Body →
      ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (j : Fin (Body.branch x).genus),
        let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
        S31CSub25PuncturedDualSphere Qv hLift S1 sep
          (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv) k_y →
        Nonempty (S31CSub25SingleChildBCap Body x j)

end ChildBInterfaces

/-! ## Section 3: Top-Down `ChildB` Assembly Theorem (`k = 2`) -/

section ChildBTopDownAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every corner chart `imgBall` meets `Set.range (sep.M_B1 k).disc.framing` on the outer collar `‖u‖ = 1`
and satisfies `HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)`. -/
lemma s31c_sub25_cball_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) :
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Qv.Q.cornerChart k).chart.imgBall ∧
    ((Qv.Q.cornerChart k).chart.imgBall ∩ Set.range (sep.M_B1 k).disc.framing).Nonempty := by
  refine ⟨hasControlDiameter_mono_radius (extra05E_piece_twoRoundEta_le η_fill)
    (Qv.Q.cornerChart k).imgBall_small, ?_⟩
  let p0h : StandardHandle :=
    (⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  have hCol := sep.validMB1.hCollar k p0h (by change (1 / 2 : ℝ) ≤ ‖torusBaseE0‖; rw [norm_torusBaseE0]; norm_num)
  refine ⟨(sep.M_B1 k).disc.framing p0h, ?_, ⟨p0h, rfl⟩⟩
  rw [hCol]
  exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
    ⟨swarmModelMeridianB.framing p0h,
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p0h, rfl⟩)), rfl⟩

/-- **Top-Down `Sub2.5` `ChildB` Assembly Theorem (`s31c_sub25_childB_of_pieces`, `k = 2`)**:
Combines `P₁ : S31CSub25DualSpherePiece` and `P₂ : S31CSub25MeridianTubePiece` to produce literal
`Extra05ESub25ChildBData Body` (`05E_04B_Assembly_4D`) for ANY concrete Stage-2 body family
`Body` carrying `S31CSub25ConcreteShellBodySpec Body` under `V0Stage1ClearV3`! -/
theorem s31c_sub25_childB_of_pieces
    (hP1 : S31CSub25DualSpherePiece)
    (hP2 : S31CSub25MeridianTubePiece)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  classical
  let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  have hSph_ex : ∀ k : Qv.Q.S.κ, Nonempty (S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k) :=
    hP1 η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own sep Z_body
      Spec.hBody_union_cl Spec.hBody_clear_exact Spec.hBody_disj_retBase
  let Sph : ∀ k : Qv.Q.S.κ, S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k :=
    fun k => Classical.choice (hSph_ex k)
  have hCap_ex : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      Nonempty (S31CSub25SingleChildBCap Body x j) := fun x j =>
    hP2 η_fill Qv hLift hFull outCaps S1 sep G Body Spec x j
      (Sph (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
  let Cap : ∀ x (j : Fin (Body.branch x).genus), S31CSub25SingleChildBCap Body x j :=
    fun x j => Classical.choice (hCap_ex x j)
  exact ⟨{
    CB := fun x j => (Cap x j).CB
    hFin := fun x j => (Cap x j).hFin
    hOpen_disj_stage1 := fun x j => (Cap x j).hOpen_disj_stage1
    hOpen_disj_body := fun x j => (Cap x j).hOpen_disj_body
    hOpen_disj_ext := fun x j => (Cap x j).hOpen_disj_ext
    hInner_clear_capBdy := fun x j => (Cap x j).hInner_clear_capBdy
    hClear_neckSlab := fun x j => (Cap x j).hClear_neckSlab
    m_dual := fun x j => (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    merTube := fun x j => (Cap x j).merTube
    S_dual := fun x j => (Cap x j).S_dual
    C_ball := fun x j => (Qv.Q.cornerChart (s2bParBranchTorusIdx ((Body.branch x).target j)).1).chart.imgBall
    hMer_small := fun x j => (Cap x j).hMer_small
    hCball_small := fun x j => (s31c_sub25_cball_props Qv sep _).1
    hCM := fun x j => (s31c_sub25_cball_props Qv sep _).2
    hSdual_sub := fun x j => (Cap x j).hSdual_sub
    hMerS := fun x j => (Cap x j).hMerS
    hSub_merS := fun x j => (Cap x j).hSub_merS
    hHit_inner := fun x j => (Cap x j).hHit_inner
    hHit_transv := fun x j => (Cap x j).hHit_transv
    hPair := fun x j => (Cap x j).hPair
  }⟩

end ChildBTopDownAssembly

#print axioms s31cMerTubeSeamAngle_bounds
#print axioms s31cMerTubeSeamAlpha_rotAngle
#print axioms s31cMerTubeSeamAlpha_dist_sq
#print axioms s31c_sub25_cball_props
#print axioms s31c_sub25_childB_of_pieces

end Poincare4DModern.Core
