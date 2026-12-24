import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelCopy4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGeom2B_02A_SpliceProfile
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — Module 04A: BKKPR Fig. 16.12 Boundary-Torus 1-Handle Model
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_04A_ShellTorusAndLTaper4D`)

Constructs the explicit `C^∞` 4D Euclidean models `extra05E_shellTorusMapA` and
`extra05E_shellTorusMapB` for the BKKPR Prop. 16.2 / Fig. 16.12 boundary-torus 1-handles wrapping
around a Stage-1 parallel punctured Clifford torus `swarmParTorusMap sgnV1 α ρ`:

- **Case A (`extra05E_shellTorusMapA`)** (when the partner cap `C_y` is an `A`-cap on `S1.t`):
  In `swarmModelStage` coordinates `(Θ, Φ, V)` (`swarmPsiShift ∘ a4CliffordTwist ∘ torusThickMap`):
  - `Θ = rotAngle2D (τ_p + ε_t * w' 1) (-e₀)` (`τ_p ∈ [1/64, 1/32]`),
  - `Φ = -θ` (`θ ∈ S¹`),
  - `V = normalStripMap α ρ (swarmParFlipV1 sgnV1 ((1 + ε_s + ε_t * w' 0) • rotAngle2D s_* φ))`.
- **Case B (`extra05E_shellTorusMapB`)** (when the partner cap `C_y` is a `B`-cap on `S1.t`):
  Swaps `Θ ↔ Φ` and negates `v_in`:
  - `Θ = -θ`,
  - `Φ = rotAngle2D (τ_p + ε_t * w' 1) (-e₀)`,
  - `V = normalStripMap α ρ (swarmParFlipV1 sgnV1 (-(1 + ε_s + ε_t * w' 0) • rotAngle2D s_* φ))`.

Proves unconditionally:
1. `ContDiffOn ℝ ∞`, bijective `fderiv` on `swarmParTorusOpenDom`, global `InjOn` on
   `swarmFullThickTorus4D`, exact `hT_flip` for `SwarmV5.exists_glued_neck_torus_chart_4d`,
   and containment inside `Metric.ball 0 2`.
2. Strict algebraic separation `‖fst‖ > ‖snd‖` and `‖fst‖ > 63 / 64` everywhere on
   `swarmFullThickTorus4D` — 100% disjoint from `v0ModelArchedCrescent`, `v0ModelExactNeck`,
   and `v0ModelOuterSlab`.
3. Exact disjointness from `swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D` (`‖v‖ > 1` vs
   `‖v‖ ≤ 1` via `normalStripMap_injOn`), and pairwise disjointness across ANY two shells (A/A,
   B/B, OR A/B!) whenever `|ε_{s1} - ε_{s2}| > ε_{t1} + ε_{t2}` (and for same-side shells whenever
   `|τ₁ - τ₂| > ε_{t1} + ε_{t2}`).
4. Exact puncture-center hit solving (`extra05E_exists_shellHitA`, `extra05E_exists_shellHitB`)
   landing `torusChordMap 0` directly onto the outer collar of `spOutA_ext ε_A` (Case A) or
   `swarmModelMeridianB` (Case B) at `r_hit • rotAngle2D τ_p (-e₀)` with `ε_s` arbitrarily small!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Elementary Helper Lemmas on `rotAngle2D`, `normalStripMap`, and `torusThickMap` -/

section ShellModelHelpers

private lemma extra05E_rotAngle2D_neg (t : ℝ) (u : Euc 2) :
    rotAngle2D t (-u) = -rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma extra05E_rotAngle2D_smul (t c : ℝ) (u : Euc 2) :
    rotAngle2D t (c • u) = c • rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma extra05E_contDiff_rotAngle2D_anti :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := by
  have hEq : (fun t : ℝ => rotAngle2D t torusAntiE0) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => -Real.cos t | ⟨1, _⟩ => -Real.sin t) := by
    funext t; rw [rotAngle2D_torusAntiE0]; ext i; fin_cases i <;> simp
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact Real.contDiff_cos.neg
  · exact Real.contDiff_sin.neg

private lemma extra05E_contDiff_rotAngle2D_const (s : ℝ) :
    ContDiff ℝ ∞ (fun u : Euc 2 => rotAngle2D s u) := by
  have hEq : (fun u : Euc 2 => rotAngle2D s u) = fun u =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => Real.cos s * u 0 - Real.sin s * u 1
        | ⟨1, _⟩ => Real.sin s * u 0 + Real.cos s * u 1) := by
    funext u; ext i; fin_cases i <;> simp [rotAngle2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma extra05E_contDiff_swarmParFlipV1 (sgnV1 : Bool) :
    ContDiff ℝ ∞ (swarmParFlipV1 sgnV1) := by
  have hEq : swarmParFlipV1 sgnV1 = fun v : Euc 2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with
        | ⟨0, _⟩ => v 0
        | ⟨1, _⟩ => if sgnV1 then -v 1 else v 1) := by
    funext v; ext i; fin_cases i
    · simp [swarmParFlipV1_apply0]
    · simp [swarmParFlipV1_apply1]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · cases sgnV1
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma extra05E_swarmParFlipV1_bijective_fderiv (sgnV1 : Bool) (v : Euc 2) :
    Function.Bijective (fderiv ℝ (swarmParFlipV1 sgnV1) v) := by
  have hd : ∀ u, DifferentiableAt ℝ (swarmParFlipV1 sgnV1) u := fun u =>
    (extra05E_contDiff_swarmParFlipV1 sgnV1).differentiable (by simp) u
  have hcomp : (fderiv ℝ (swarmParFlipV1 sgnV1) (swarmParFlipV1 sgnV1 v)).comp
      (fderiv ℝ (swarmParFlipV1 sgnV1) v) = ContinuousLinearMap.id ℝ (Euc 2) := by
    rw [← fderiv_comp v (hd _) (hd v)]
    have hfun : swarmParFlipV1 sgnV1 ∘ swarmParFlipV1 sgnV1 = id :=
      funext (swarmParFlipV1_involutive sgnV1)
    rw [hfun, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swarmParFlipV1 sgnV1) v) := fun x y h => by
    have hx := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x) hcomp
    have hy := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L y) hcomp
    calc x = fderiv ℝ (swarmParFlipV1 sgnV1) (swarmParFlipV1 sgnV1 v)
            (fderiv ℝ (swarmParFlipV1 sgnV1) v x) := by simpa using hx.symm
      _ = fderiv ℝ (swarmParFlipV1 sgnV1) (swarmParFlipV1 sgnV1 v)
            (fderiv ℝ (swarmParFlipV1 sgnV1) v y) := by rw [h]
      _ = y := by simpa using hy
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- `swarmPuncDiskDiffeo2D` fixes `r • rotAngle2D t torusAntiE0` for EVERY `r > 0` and `|t| ≤ 3/16`! -/
lemma extra05E_swarmPuncDiskDiffeo2D_smul_near_anti {r t : ℝ} (hr : 0 < r) (ht : |t| ≤ 3 / 16) :
    swarmPuncDiskDiffeo2D.toEquiv (r • rotAngle2D t torusAntiE0) = r • rotAngle2D t torusAntiE0 := by
  have hpi := Real.two_le_pi
  have hcos_pos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  have hnorm : ‖r • rotAngle2D t torusAntiE0‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hu0 : (r • rotAngle2D t torusAntiE0) 0 = -(r * Real.cos t) := by
    rw [PiLp.smul_apply, rotAngle2D_torusAntiE0]; simp
  have hpinch : swarmPinchAtE0Disk2D (r • rotAngle2D t torusAntiE0) = r • rotAngle2D t torusAntiE0 :=
    swarmPinchAtE0Disk2D_eq_id_of_nonpos (by rw [hu0]; nlinarith)
  have hstep1 : swarmStepDisk2D (r • rotAngle2D t torusAntiE0) = r • rotAngle2D t torusAntiE0 := by
    unfold swarmStepDisk2D
    have hne : r • rotAngle2D t torusAntiE0 ≠ 0 := by
      intro h0; have := congrArg norm h0; rw [hnorm, norm_zero] at this; linarith
    simp only [hne, ↓reduceIte, hu0, hnorm]
    have hdiv : -(r * Real.cos t) / r = Real.cos (Real.pi + t) := by
      rw [add_comm, Real.cos_add_pi]; field_simp [hr.ne']
    have hc : Real.cos (Real.pi + t) ≤ -(975 / 1000 : ℝ) :=
      cos_le_neg_of_near_pi (by simpa [add_sub_cancel_left] using ht)
    rw [hdiv, swarmStepBump_zero_of_le hc, mul_zero, rotAngle2D_zero]
  change (swarmStepDiskDiffeo2D.iterate swarmStepCount).toEquiv
    (swarmPinchAtE0Disk2D (r • rotAngle2D t torusAntiE0)) = _
  rw [hpinch, SmoothEucDiffeo.iterate_apply]
  have hiter : ∀ k : ℕ, swarmStepDiskDiffeo2D.toEquiv^[k] (r • rotAngle2D t torusAntiE0) =
      r • rotAngle2D t torusAntiE0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hstep1
  exact hiter swarmStepCount

/-- Parameter admissibility bundle for our Fig. 16.12 boundary-torus 1-handle shell. -/
structure Extra05EShellParams (α ρ τ_p s_star ε_s ε_t : ℝ) : Prop where
  hα0 : 0 < α
  hα : α ≤ 1 / 200
  hρ0 : 0 < ρ
  hρ : ρ ≤ α / 8
  hτ_lo : 1 / 64 ≤ τ_p
  hτ_hi : τ_p ≤ 1 / 32
  hs_abs : |s_star| ≤ 1 / 64
  hεt0 : 0 < ε_t
  hεt_le : ε_t ≤ ε_s / 4
  hεs0 : 0 < ε_s
  hεs_le_α : ε_s ≤ α / 16
  hεs_le_64 : ε_s ≤ 1 / 64

lemma Extra05EShellParams.hα16 {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) : |α| ≤ 1 / 16 := by
  rw [abs_of_pos hp.hα0]; linarith [hp.hα]

lemma Extra05EShellParams.hρ32 {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) : ρ ≤ 1 / 32 := by
  linarith [hp.hρ, hp.hα]

lemma Extra05EShellParams.rad_bounds {α ρ τ_p s_star ε_s ε_t w0 : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (hw0 : |w0| < 5 / 4) :
    1 < 1 + ε_s + ε_t * w0 ∧ 1 + ε_s + ε_t * w0 < 1 + 2 * ε_s ∧
    1 + ε_s + ε_t * w0 < 17 / 16 := by
  have hw := abs_lt.mp hw0
  refine ⟨by nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0],
          by nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0],
          by nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0, hp.hεs_le_64]⟩

lemma Extra05EShellParams.ang_bounds {α ρ τ_p s_star ε_s ε_t w1 : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (hw1 : |w1| < 5 / 4) :
    |τ_p + ε_t * w1| < 1 / 16 ∧ 0 < τ_p + ε_t * w1 := by
  have hw := abs_lt.mp hw1
  have h1 : 0 < τ_p + ε_t * w1 := by nlinarith [hp.hτ_lo, hp.hεt0, hp.hεt_le, hp.hεs_le_64]
  have h2 : τ_p + ε_t * w1 < 1 / 16 := by nlinarith [hp.hτ_hi, hp.hεt0, hp.hεt_le, hp.hεs_le_64]
  exact ⟨by rw [abs_of_pos h1]; exact h2, h1⟩

private def extra05E_torusThickInv (z : Euc4) : Euc 2 × Euc 2 × Euc 2 :=
  (torusThickInvTheta z, torusThickInvPhi z, torusThickInvV z)

private lemma extra05E_torusThickInv_unit {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le), inv_mul_cancel₀ hn2.ne']

/-- Pure `normalStripMap` + `swarmParFlipV1` 4D map on `torusThickOpenDom` (preserving `θ, φ`). -/
def extra05E_normalStrip4D (sgnV1 : Bool) (α ρ : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
    (normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV z)))

private lemma extra05E_normalStrip4D_on_thick (sgnV1 : Bool) (α ρ : ℝ)
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    extra05E_normalStrip4D sgnV1 α ρ (torusThickMap θ φ v) =
      torusThickMap θ φ (normalStripMap α ρ (swarmParFlipV1 sgnV1 v)) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  unfold extra05E_normalStrip4D; rw [h1, h2, h3]

private lemma contDiffOn_extra05E_normalStrip4D (sgnV1 : Bool) (α ρ : ℝ) :
    ContDiffOn ℝ ∞ (extra05E_normalStrip4D sgnV1 α ρ) torusThickOpenDom := by
  unfold extra05E_normalStrip4D
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hv' : ContDiffOn ℝ ∞ (fun z => normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV z)))
      torusThickOpenDom :=
    ((contDiff_normalStripMap α ρ).comp (extra05E_contDiff_swarmParFlipV1 sgnV1)).comp_contDiffOn hv
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV z))) 0)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv'))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV z))) 1)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv'))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθ).prodMk (hc2.smul hφ))

private lemma extra05E_normalStripMap_coords_lt2 {α ρ : ℝ}
    (_hα : |α| ≤ 1 / 16) (_hρ0 : 0 < ρ) (_hρ : ρ ≤ 1 / 32)
    {v : Euc 2} (hv0 : |v 0| < 5 / 4) (_hv1 : |v 1| < 5 / 4) :
    |(normalStripMap α ρ v) 0| < 2 ∧ |(normalStripMap α ρ v) 1| < 2 := by
  have hsd := stripDeriv_bounds (v 1)
  have hsd_hi : stripDeriv (v 1) < 3 / 2 := by
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    linarith [hsd.2]
  have hcos : |Real.cos (α + ρ * stripAngle (v 1))| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin (α + ρ * stripAngle (v 1))| ≤ 1 := Real.abs_sin_le_one _
  constructor
  · simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    rw [abs_mul, abs_mul, abs_of_pos (by linarith [hsd.1] : 0 < stripDeriv (v 1))]
    have h1 : |v 0| * |Real.cos (α + ρ * stripAngle (v 1))| ≤ |v 0| := by
      nlinarith [abs_nonneg (v 0)]
    have h2 : |v 0| * |Real.cos (α + ρ * stripAngle (v 1))| * stripDeriv (v 1) ≤ |v 0| * (3 / 2) := by
      have hnn : 0 ≤ |v 0| * |Real.cos (α + ρ * stripAngle (v 1))| :=
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
      nlinarith [hsd.1]
    linarith
  · simp only [normalStripMap, WithLp.ofLp_toLp, Matrix.cons_val_one]
    exact hsin.trans_lt (by norm_num)

private lemma extra05E_normalStrip4D_mem_dom (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hv0 : |(torusThickInvV z) 0| < 5 / 4) (hv1 : |(torusThickInvV z) 1| < 5 / 4) :
    extra05E_normalStrip4D sgnV1 α ρ z ∈ torusThickOpenDom := by
  obtain ⟨hθ, hφ⟩ := extra05E_torusThickInv_unit hz
  have hf0 : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 0| < 5 / 4 := by rwa [swarmParFlipV1_apply0]
  have hf1 : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv1]
  obtain ⟨hc0, hc1⟩ := extra05E_normalStripMap_coords_lt2 hα hρ0 hρ hf0 hf1
  exact (torusThickInv_leftInverse_open hθ hφ hc0 hc1).2.2.2

private lemma extra05E_normalStrip4D_bijective_fderiv (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ torusThickOpenDom)
    (hv0 : |(torusThickInvV z) 0| < 5 / 4) (hv1 : |(torusThickInvV z) 1| < 5 / 4) :
    Function.Bijective (fderiv ℝ (extra05E_normalStrip4D sgnV1 α ρ) z) := by
  have hmem := extra05E_normalStrip4D_mem_dom sgnV1 hα hρ0 hρ hz hv0 hv1
  have hopen : IsOpen (torusThickOpenDom ∩ {y : Euc4 | |(torusThickInvV y) 0| < 5 / 4 ∧ |(torusThickInvV y) 1| < 5 / 4}) :=
    isOpen_swarmParTorusOpenDom
  have hz_mem : z ∈ torusThickOpenDom ∩ {y : Euc4 | |(torusThickInvV y) 0| < 5 / 4 ∧ |(torusThickInvV y) 1| < 5 / 4} :=
    ⟨hz, hv0, hv1⟩
  have hF_diff : DifferentiableAt ℝ (extra05E_normalStrip4D sgnV1 α ρ) z :=
    ((contDiffOn_extra05E_normalStrip4D sgnV1 α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hinv_diff_z : DifferentiableAt ℝ extra05E_torusThickInv z :=
    (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have hinv_diff_Fz : DifferentiableAt ℝ extra05E_torusThickInv (extra05E_normalStrip4D sgnV1 α ρ z) :=
    (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hmem)).differentiableAt (by simp)
  let G : Euc 2 × Euc 2 × Euc 2 → Euc 2 × Euc 2 × Euc 2 :=
    fun p => (p.1, p.2.1, normalStripMap α ρ (swarmParFlipV1 sgnV1 p.2.2))
  have hG_diff : DifferentiableAt ℝ G (extra05E_torusThickInv z) :=
    (differentiableAt_fst.prodMk
      ((differentiableAt_fst.comp _ differentiableAt_snd).prodMk
        (((contDiff_normalStripMap α ρ).comp (extra05E_contDiff_swarmParFlipV1 sgnV1)).differentiable
          (by simp) _ |>.comp _ (differentiableAt_snd.comp _ differentiableAt_snd))))
  have hev : (extra05E_torusThickInv ∘ extra05E_normalStrip4D sgnV1 α ρ) =ᶠ[𝓝 z] (G ∘ extra05E_torusThickInv) := by
    filter_upwards [hopen.mem_nhds hz_mem] with y hy
    obtain ⟨hθy, hφy⟩ := extra05E_torusThickInv_unit hy.1
    have hf0 : |(swarmParFlipV1 sgnV1 (torusThickInvV y)) 0| < 5 / 4 := by
      rw [swarmParFlipV1_apply0]; exact hy.2.1
    have hf1 : |(swarmParFlipV1 sgnV1 (torusThickInvV y)) 1| < 5 / 4 := by
      rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hy.2.2]
    obtain ⟨hc0, hc1⟩ := extra05E_normalStripMap_coords_lt2 hα hρ0 hρ hf0 hf1
    obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open hθy hφy hc0 hc1
    change extra05E_torusThickInv (torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) _) = _
    exact Prod.ext k1 (Prod.ext k2 k3)
  have hfd_eq : (fderiv ℝ extra05E_torusThickInv (extra05E_normalStrip4D sgnV1 α ρ z)).comp
      (fderiv ℝ (extra05E_normalStrip4D sgnV1 α ρ) z) =
      (fderiv ℝ G (extra05E_torusThickInv z)).comp (fderiv ℝ extra05E_torusThickInv z) := by
    rw [← fderiv_comp z hinv_diff_Fz hF_diff, hev.fderiv_eq, fderiv_comp z hG_diff hinv_diff_z]
  -- Prove injectivity of `fderiv (extra05E_normalStrip4D) z` via `hfd_eq`:
  have hinj : Function.Injective (fderiv ℝ (extra05E_normalStrip4D sgnV1 α ρ) z) := by
    intro w₁ w₂ hEq
    have hker : fderiv ℝ (extra05E_normalStrip4D sgnV1 α ρ) z (w₁ - w₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    have hG0 : fderiv ℝ G (extra05E_torusThickInv z) (fderiv ℝ extra05E_torusThickInv z (w₁ - w₂)) = 0 := by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] (Euc 2 × Euc 2 × Euc 2) => L (w₁ - w₂)) hfd_eq
      simp only [ContinuousLinearMap.comp_apply, hker, map_zero] at h1
      exact h1.symm
    set d := fderiv ℝ extra05E_torusThickInv z (w₁ - w₂)
    -- Compute the three components of `fderiv G (extra05E_torusThickInv z) d`:
    have hd1 : d.1 = 0 := by
      have h := congrArg Prod.fst hG0
      let pr : Euc 2 × Euc 2 × Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2 × Euc 2)
      have hp : HasFDerivAt (fun p : Euc 2 × Euc 2 × Euc 2 => (G p).1) pr (extra05E_torusThickInv z) :=
        pr.hasFDerivAt
      have hp2 : HasFDerivAt (fun p : Euc 2 × Euc 2 × Euc 2 => (G p).1)
          (pr.comp (fderiv ℝ G (extra05E_torusThickInv z))) (extra05E_torusThickInv z) :=
        (pr.hasFDerivAt (x := G (extra05E_torusThickInv z))).comp (extra05E_torusThickInv z) hG_diff.hasFDerivAt
      have heqL := hp.unique hp2
      have := congrArg (fun L => L d) heqL
      simpa [pr, h] using this
    have hd21 : d.2.1 = 0 := by
      have h := congrArg (fun p => p.2.1) hG0
      let pr : Euc 2 × Euc 2 × Euc 2 →L[ℝ] Euc 2 :=
        (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))
      have hp : HasFDerivAt (fun p : Euc 2 × Euc 2 × Euc 2 => (G p).2.1) pr (extra05E_torusThickInv z) :=
        pr.hasFDerivAt
      have hp2 : HasFDerivAt (fun p : Euc 2 × Euc 2 × Euc 2 => (G p).2.1)
          (pr.comp (fderiv ℝ G (extra05E_torusThickInv z))) (extra05E_torusThickInv z) :=
        (pr.hasFDerivAt (x := G (extra05E_torusThickInv z))).comp (extra05E_torusThickInv z) hG_diff.hasFDerivAt
      have := congrArg (fun L => L d) (hp.unique hp2)
      simpa [pr, h] using this
    have hd22 : d.2.2 = 0 := by
      have h := congrArg (fun p => p.2.2) hG0
      let pr : Euc 2 × Euc 2 × Euc 2 →L[ℝ] Euc 2 :=
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2 × Euc 2))
      let ψ : Euc 2 → Euc 2 := normalStripMap α ρ ∘ swarmParFlipV1 sgnV1
      have hψ_diff : DifferentiableAt ℝ ψ (torusThickInvV z) :=
        ((contDiff_normalStripMap α ρ).comp (extra05E_contDiff_swarmParFlipV1 sgnV1)).differentiable (by simp) _
      have hp : HasFDerivAt (fun p : Euc 2 × Euc 2 × Euc 2 => (G p).2.2)
          ((fderiv ℝ ψ (torusThickInvV z)).comp pr) (extra05E_torusThickInv z) := by
        change HasFDerivAt (ψ ∘ pr) ((fderiv ℝ ψ (pr (extra05E_torusThickInv z))).comp pr)
          (extra05E_torusThickInv z)
        exact hψ_diff.hasFDerivAt.comp (extra05E_torusThickInv z) (pr.hasFDerivAt (x := extra05E_torusThickInv z))
      have hp2 : HasFDerivAt (fun p : Euc 2 × Euc 2 × Euc 2 => (G p).2.2)
          (pr.comp (fderiv ℝ G (extra05E_torusThickInv z))) (extra05E_torusThickInv z) :=
        (pr.hasFDerivAt (x := G (extra05E_torusThickInv z))).comp (extra05E_torusThickInv z) hG_diff.hasFDerivAt
      have hψ0 : fderiv ℝ ψ (torusThickInvV z) d.2.2 = 0 := by
        have := congrArg (fun L => L d) (hp.unique hp2)
        simpa [pr, h] using this
      have hfv1 : |(swarmParFlipV1 sgnV1 (torusThickInvV z)) 1| < 3 / 2 := by
        rw [swarmParFlipV1_apply1]; split_ifs <;> simp <;> linarith
      have hbij_ψ : Function.Bijective (fderiv ℝ ψ (torusThickInvV z)) := by
        have hcomp : fderiv ℝ ψ (torusThickInvV z) =
            (fderiv ℝ (normalStripMap α ρ) (swarmParFlipV1 sgnV1 (torusThickInvV z))).comp
              (fderiv ℝ (swarmParFlipV1 sgnV1) (torusThickInvV z)) :=
          fderiv_comp _ ((contDiff_normalStripMap α ρ).differentiable (by simp) _)
            ((extra05E_contDiff_swarmParFlipV1 sgnV1).differentiable (by simp) _)
        rw [hcomp]
        exact (normalStripMap_bijective_fderiv hα hρ0 hρ hfv1).comp
          (extra05E_swarmParFlipV1_bijective_fderiv sgnV1 _)
      exact hbij_ψ.1 (hψ0.trans (map_zero _).symm)
    have hd0 : d = 0 := Prod.ext hd1 (Prod.ext hd21 hd22)
    -- `torusThickMap ∘ extra05E_torusThickInv = id` near `z`, so `fderiv extra05E_torusThickInv z` is injective!
    let back : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun p => torusThickMap p.1 p.2.1 p.2.2
    have hback_cd : ContDiff ℝ ∞ back := by
      unfold back torusThickMap
      have h1 : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 × Euc 2 =>
          (1 + (1 / 4 : ℝ) * p.2.2 0) • p.1) :=
        (contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)))).smul contDiff_fst
      have h2 : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 × Euc 2 =>
          (1 + (1 / 4 : ℝ) * p.2.2 1) • p.2.1) :=
        (contDiff_const.add (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)))).smul
          (contDiff_fst.comp contDiff_snd)
      exact contDiff_euc2ProdToEuc4.comp (h1.prodMk h2)
    have hev_id : (back ∘ extra05E_torusThickInv) =ᶠ[𝓝 z] id :=
      Filter.Eventually.mono (isOpen_torusThickOpenDom.mem_nhds hz) fun y hy =>
        torusThickMap_rightInverse hy
    have hfd_id : (fderiv ℝ back (extra05E_torusThickInv z)).comp (fderiv ℝ extra05E_torusThickInv z) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hback_cd.differentiable (by simp) _) hinv_diff_z, hev_id.fderiv_eq, fderiv_id]
    have hsub0 : w₁ - w₂ = 0 := by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L (w₁ - w₂)) hfd_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      rw [← h1]; change fderiv ℝ back (extra05E_torusThickInv z) d = 0; rw [hd0, map_zero]
    exact sub_eq_zero.mp hsub0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end ShellModelHelpers

/-! ## Section 2: Explicit Shell Torus Maps `extra05E_shellTorusMapA` & `extra05E_shellTorusMapB` -/

section ShellTorusMaps

/-- Inner coordinate rearrangement for Case A (`C_y` is an A-cap on `S1.t`), BEFORE `normalStrip4D`. -/
def extra05E_shellMidA (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let w := tgReflY2D (!sgn) (torusThickInvV z)
  torusThickMap
    (rotAngle2D (τ_p + ε_t * w 1) torusAntiE0)
    (-θ)
    ((1 + ε_s + ε_t * w 0) • rotAngle2D s_star φ)

/-- Smooth local left-inverse of `extra05E_shellMidA` on `{z ∈ torusThickOpenDom | θ 0 < 0, v ≠ 0}`. -/
def extra05E_shellMidAInv (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ_T := torusThickInvTheta z
  let φ_T := torusThickInvPhi z
  let v_in := torusThickInvV z
  let θ := -φ_T
  let φ := rotAngle2D (-s_star) (‖v_in‖⁻¹ • v_in)
  let w' : Euc 2 := WithLp.toLp 2 ![(‖v_in‖ - (1 + ε_s)) / ε_t, (Real.arcsin (-θ_T 1) - τ_p) / ε_t]
  torusThickMap θ φ (tgReflY2D (!sgn) w')

/-- Inner coordinate rearrangement for Case B (`C_y` is a B-cap on `S1.t`), BEFORE `normalStrip4D`. -/
def extra05E_shellMidB (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let w := tgReflY2D (!sgn) (torusThickInvV z)
  torusThickMap
    (-θ)
    (rotAngle2D (τ_p + ε_t * w 1) torusAntiE0)
    (-(1 + ε_s + ε_t * w 0) • rotAngle2D s_star φ)

/-- Smooth local left-inverse of `extra05E_shellMidB` on `{z ∈ torusThickOpenDom | φ 0 < 0, v ≠ 0}`. -/
def extra05E_shellMidBInv (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ_T := torusThickInvTheta z
  let φ_T := torusThickInvPhi z
  let v_in := torusThickInvV z
  let θ := -θ_T
  let φ := rotAngle2D (-s_star) (‖v_in‖⁻¹ • (-v_in))
  let w' : Euc 2 := WithLp.toLp 2 ![(‖v_in‖ - (1 + ε_s)) / ε_t, (Real.arcsin (-φ_T 1) - τ_p) / ε_t]
  torusThickMap θ φ (tgReflY2D (!sgn) w')

/-- **Case A BKKPR Fig. 16.12 Boundary-Torus 1-Handle Model (`extra05E_shellTorusMapA`)**:
wraps around `swarmParTorusMap sgnV1 α ρ` at `Θ ≈ rotAngle2D τ_p (-e₀)`, `‖v‖ = 1 + ε_s + ε_t * w' 0 > 1`. -/
def extra05E_shellTorusMapA (sgnV1 : Bool) (α ρ τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  swarmPsiShift (a4CliffordTwist (extra05E_normalStrip4D sgnV1 α ρ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn z)))

/-- **Case B BKKPR Fig. 16.12 Boundary-Torus 1-Handle Model (`extra05E_shellTorusMapB`)**:
wraps around `swarmParTorusMap sgnV1 α ρ` at `Φ ≈ rotAngle2D τ_p (-e₀)`, `‖v‖ = 1 + ε_s + ε_t * w' 0 > 1`. -/
def extra05E_shellTorusMapB (sgnV1 : Bool) (α ρ τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  swarmPsiShift (a4CliffordTwist (extra05E_normalStrip4D sgnV1 α ρ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn z)))

lemma extra05E_shellMidA_on_thick (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    extra05E_shellMidA τ_p s_star ε_s ε_t sgn (torusThickMap θ φ w) =
      torusThickMap
        (rotAngle2D (τ_p + ε_t * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (-θ)
        ((1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  unfold extra05E_shellMidA; rw [h1, h2, h3]

lemma extra05E_shellMidB_on_thick (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    extra05E_shellMidB τ_p s_star ε_s ε_t sgn (torusThickMap θ φ w) =
      torusThickMap
        (-θ)
        (rotAngle2D (τ_p + ε_t * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (-(1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  unfold extra05E_shellMidB; rw [h1, h2, h3]

lemma extra05E_shellTorusMapA_on_thick (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 5 / 4) (hw1 : |w 1| < 5 / 4) :
    extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn (torusThickMap θ φ w) =
      swarmPsiShift (a4CliffordTwist (torusThickMap
        (rotAngle2D (τ_p + ε_t * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (-θ)
        (normalStripMap α ρ (swarmParFlipV1 sgnV1
          ((1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ))))) := by
  unfold extra05E_shellTorusMapA
  rw [extra05E_shellMidA_on_thick τ_p s_star ε_s ε_t sgn hθ hφ (hw0.trans (by norm_num)) (hw1.trans (by norm_num))]
  have hw0' : |(tgReflY2D (!sgn) w) 0| < 5 / 4 := by
    have : (tgReflY2D (!sgn) w) 0 = w 0 := by cases sgn <;> simp [tgReflY2D]
    rwa [this]
  have hrad := hp.rad_bounds hw0'
  set v_tmp : Euc 2 := (1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ
  have hv_norm : ‖v_tmp‖ = 1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0 := by
    dsimp [v_tmp]; rw [norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφ, mul_one]
  have hv0 : |v_tmp 0| < 2 := by
    have h := PiLp.norm_apply_le v_tmp (0 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  have hv1 : |v_tmp 1| < 2 := by
    have h := PiLp.norm_apply_le v_tmp (1 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  rw [extra05E_normalStrip4D_on_thick sgnV1 α ρ
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_neg, hθ]) hv0 hv1]

lemma extra05E_shellTorusMapB_on_thick (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 5 / 4) (hw1 : |w 1| < 5 / 4) :
    extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn (torusThickMap θ φ w) =
      swarmPsiShift (a4CliffordTwist (torusThickMap
        (-θ)
        (rotAngle2D (τ_p + ε_t * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (normalStripMap α ρ (swarmParFlipV1 sgnV1
          (-(1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ))))) := by
  unfold extra05E_shellTorusMapB
  rw [extra05E_shellMidB_on_thick τ_p s_star ε_s ε_t sgn hθ hφ (hw0.trans (by norm_num)) (hw1.trans (by norm_num))]
  have hw0' : |(tgReflY2D (!sgn) w) 0| < 5 / 4 := by
    have : (tgReflY2D (!sgn) w) 0 = w 0 := by cases sgn <;> simp [tgReflY2D]
    rwa [this]
  have hrad := hp.rad_bounds hw0'
  set v_tmp : Euc 2 := -(1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ
  have hv_norm : ‖v_tmp‖ = 1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0 := by
    dsimp [v_tmp]; rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφ, mul_one]
  have hv0 : |v_tmp 0| < 2 := by
    have h := PiLp.norm_apply_le v_tmp (0 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  have hv1 : |v_tmp 1| < 2 := by
    have h := PiLp.norm_apply_le v_tmp (1 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  rw [extra05E_normalStrip4D_on_thick sgnV1 α ρ
    (by rw [norm_neg, hθ]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv0 hv1]

/-- Exact `hT_flip` symmetry for `SwarmV5.exists_glued_neck_torus_chart_4d` (Case A). -/
lemma extra05E_shellTorusMapA_flip (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (s : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t false (torusThickMap θ φ (tgReflY2D (!s) w)) =
      extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t s (torusThickMap θ φ w) := by
  have hw0 : |w 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  have hwf0 : |(tgReflY2D (!s) w) 0| < 5 / 4 := by
    have : (tgReflY2D (!s) w) 0 = w 0 := by cases s <;> simp [tgReflY2D]
    rwa [this]
  have hwf1 : |(tgReflY2D (!s) w) 1| < 5 / 4 := by
    have : |(tgReflY2D (!s) w) 1| = |w 1| := by cases s <;> simp [tgReflY2D]
    rwa [this]
  rw [extra05E_shellTorusMapA_on_thick sgnV1 hp false hθ hφ hwf0 hwf1,
      extra05E_shellTorusMapA_on_thick sgnV1 hp s hθ hφ hw0 hw1]
  have hid : tgReflY2D (!false) (tgReflY2D (!s) w) = tgReflY2D (!s) w := by
    ext i; fin_cases i <;> simp [tgReflY2D]
  rw [hid]

/-- Exact `hT_flip` symmetry for `SwarmV5.exists_glued_neck_torus_chart_4d` (Case B). -/
lemma extra05E_shellTorusMapB_flip (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (s : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t false (torusThickMap θ φ (tgReflY2D (!s) w)) =
      extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t s (torusThickMap θ φ w) := by
  have hw0 : |w 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  have hwf0 : |(tgReflY2D (!s) w) 0| < 5 / 4 := by
    have : (tgReflY2D (!s) w) 0 = w 0 := by cases s <;> simp [tgReflY2D]
    rwa [this]
  have hwf1 : |(tgReflY2D (!s) w) 1| < 5 / 4 := by
    have : |(tgReflY2D (!s) w) 1| = |w 1| := by cases s <;> simp [tgReflY2D]
    rwa [this]
  rw [extra05E_shellTorusMapB_on_thick sgnV1 hp false hθ hφ hwf0 hwf1,
      extra05E_shellTorusMapB_on_thick sgnV1 hp s hθ hφ hw0 hw1]
  have hid : tgReflY2D (!false) (tgReflY2D (!s) w) = tgReflY2D (!s) w := by
    ext i; fin_cases i <;> simp [tgReflY2D]
  rw [hid]

private lemma extra05E_shellMidA_dom_and_leftInv {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    let y := extra05E_shellMidA τ_p s_star ε_s ε_t sgn z
    y ∈ torusThickOpenDom ∧ |(torusThickInvV y) 0| < 5 / 4 ∧ |(torusThickInvV y) 1| < 5 / 4 ∧
    (torusThickInvTheta y) 0 < 0 ∧ |(torusThickInvTheta y) 1| < 1 / 2 ∧
    0 < ‖torusThickInvV y‖ ∧
    extra05E_shellMidAInv τ_p s_star ε_s ε_t sgn y = z := by
  obtain ⟨hθ, hφ⟩ := extra05E_torusThickInv_unit hz.1
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  have hw0 : |w 0| < 5 / 4 := by
    have : w 0 = (torusThickInvV z) 0 := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.1
  have hw1 : |w 1| < 5 / 4 := by
    have : |w 1| = |(torusThickInvV z) 1| := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.2
  have hrad := hp.rad_bounds hw0
  have hang := hp.ang_bounds hw1
  set r := 1 + ε_s + ε_t * w 0
  set v_in := r • rotAngle2D s_star (torusThickInvPhi z)
  set θ_T := rotAngle2D (τ_p + ε_t * w 1) torusAntiE0
  set φ_T := -torusThickInvTheta z
  have hr_pos : 0 < r := by linarith [hrad.1]
  have hθT : ‖θ_T‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφT : ‖φ_T‖ = 1 := by rw [norm_neg, hθ]
  have hv_norm : ‖v_in‖ = r := by
    dsimp [v_in]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ, mul_one]
  have hv0 : |v_in 0| < 5 / 4 := by
    have h := PiLp.norm_apply_le v_in (0 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  have hv1 : |v_in 1| < 5 / 4 := by
    have h := PiLp.norm_apply_le v_in (1 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hθT hφT (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
  have hcos_pos : 0 < Real.cos (τ_p + ε_t * w 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_lt.mp hang.1).1],
      by linarith [Real.two_le_pi, (abs_lt.mp hang.1).2]⟩
  have hsin_lt : |Real.sin (τ_p + ε_t * w 1)| < 1 / 2 :=
    (Real.abs_sin_le_abs).trans_lt (hang.1.trans (by norm_num))
  have hθT0 : θ_T 0 < 0 := by dsimp [θ_T]; rw [rotAngle2D_torusAntiE0]; simp; linarith
  have hθT1 : |θ_T 1| < 1 / 2 := by
    dsimp [θ_T]; rw [rotAngle2D_torusAntiE0]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg] using hsin_lt
  have hy_eq : extra05E_shellMidA τ_p s_star ε_s ε_t sgn z = torusThickMap θ_T φ_T v_in := rfl
  dsimp only
  rw [hy_eq]
  refine ⟨kdom, by rwa [k3], by rwa [k3], by rwa [k1], by rwa [k1], by rw [k3, hv_norm]; exact hr_pos, ?_⟩
  unfold extra05E_shellMidAInv
  dsimp only
  rw [k1, k2, k3, hv_norm]
  have hneg : -φ_T = torusThickInvTheta z := neg_neg _
  have hφ_rec : rotAngle2D (-s_star) (r⁻¹ • v_in) = torusThickInvPhi z := by
    dsimp [v_in]
    rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
  have harcsin : Real.arcsin (-θ_T 1) = τ_p + ε_t * w 1 := by
    dsimp [θ_T]; rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hang.1).1])
      (by linarith [Real.two_le_pi, (abs_lt.mp hang.1).2])
  have hw_rec : (WithLp.toLp 2 ![(r - (1 + ε_s)) / ε_t, (Real.arcsin (-θ_T 1) - τ_p) / ε_t] : Euc 2) = w := by
    rw [harcsin]; ext i; fin_cases i
    · dsimp [r]; simp; field_simp [hp.hεt0.ne']
    · simp; field_simp [hp.hεt0.ne']
  rw [hneg, hφ_rec, hw_rec]
  have hinv_refl : tgReflY2D (!sgn) w = torusThickInvV z := by
    dsimp [w]; ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  rw [hinv_refl]
  exact torusThickMap_rightInverse hz.1

private lemma extra05E_shellMidB_dom_and_leftInv {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    let y := extra05E_shellMidB τ_p s_star ε_s ε_t sgn z
    y ∈ torusThickOpenDom ∧ |(torusThickInvV y) 0| < 5 / 4 ∧ |(torusThickInvV y) 1| < 5 / 4 ∧
    (torusThickInvPhi y) 0 < 0 ∧ |(torusThickInvPhi y) 1| < 1 / 2 ∧
    0 < ‖torusThickInvV y‖ ∧
    extra05E_shellMidBInv τ_p s_star ε_s ε_t sgn y = z := by
  obtain ⟨hθ, hφ⟩ := extra05E_torusThickInv_unit hz.1
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  have hw0 : |w 0| < 5 / 4 := by
    have : w 0 = (torusThickInvV z) 0 := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.1
  have hw1 : |w 1| < 5 / 4 := by
    have : |w 1| = |(torusThickInvV z) 1| := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.2
  have hrad := hp.rad_bounds hw0
  have hang := hp.ang_bounds hw1
  set r := 1 + ε_s + ε_t * w 0
  set v_in := -(r • rotAngle2D s_star (torusThickInvPhi z))
  set θ_T := -torusThickInvTheta z
  set φ_T := rotAngle2D (τ_p + ε_t * w 1) torusAntiE0
  have hr_pos : 0 < r := by linarith [hrad.1]
  have hθT : ‖θ_T‖ = 1 := by rw [norm_neg, hθ]
  have hφT : ‖φ_T‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖v_in‖ = r := by
    dsimp [v_in]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ, mul_one]
  have hv0 : |v_in 0| < 5 / 4 := by
    have h := PiLp.norm_apply_le v_in (0 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  have hv1 : |v_in 1| < 5 / 4 := by
    have h := PiLp.norm_apply_le v_in (1 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hθT hφT (hv0.trans (by norm_num)) (hv1.trans (by norm_num))
  have hcos_pos : 0 < Real.cos (τ_p + ε_t * w 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_lt.mp hang.1).1],
      by linarith [Real.two_le_pi, (abs_lt.mp hang.1).2]⟩
  have hsin_lt : |Real.sin (τ_p + ε_t * w 1)| < 1 / 2 :=
    (Real.abs_sin_le_abs).trans_lt (hang.1.trans (by norm_num))
  have hφT0 : φ_T 0 < 0 := by dsimp [φ_T]; rw [rotAngle2D_torusAntiE0]; simp; linarith
  have hφT1 : |φ_T 1| < 1 / 2 := by
    dsimp [φ_T]; rw [rotAngle2D_torusAntiE0]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg] using hsin_lt
  have hy_eq : extra05E_shellMidB τ_p s_star ε_s ε_t sgn z = torusThickMap θ_T φ_T v_in := by
    unfold extra05E_shellMidB; dsimp [θ_T, φ_T, v_in, r, w]; rw [neg_smul]
  dsimp only
  rw [hy_eq]
  refine ⟨kdom, by rwa [k3], by rwa [k3], by rwa [k2], by rwa [k2], by rw [k3, hv_norm]; exact hr_pos, ?_⟩
  unfold extra05E_shellMidBInv
  dsimp only
  rw [k1, k2, k3, hv_norm]
  have hneg : -θ_T = torusThickInvTheta z := neg_neg _
  have hφ_rec : rotAngle2D (-s_star) (r⁻¹ • (-v_in)) = torusThickInvPhi z := by
    dsimp [v_in]
    rw [neg_neg, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
  have harcsin : Real.arcsin (-φ_T 1) = τ_p + ε_t * w 1 := by
    dsimp [φ_T]; rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hang.1).1])
      (by linarith [Real.two_le_pi, (abs_lt.mp hang.1).2])
  have hw_rec : (WithLp.toLp 2 ![(r - (1 + ε_s)) / ε_t, (Real.arcsin (-φ_T 1) - τ_p) / ε_t] : Euc 2) = w := by
    rw [harcsin]; ext i; fin_cases i
    · dsimp [r]; simp; field_simp [hp.hεt0.ne']
    · simp; field_simp [hp.hεt0.ne']
  rw [hneg, hφ_rec, hw_rec]
  have hinv_refl : tgReflY2D (!sgn) w = torusThickInvV z := by
    dsimp [w]; ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  rw [hinv_refl]
  exact torusThickMap_rightInverse hz.1

private lemma contDiffOn_extra05E_shellMidA (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) torusThickOpenDom := by
  unfold extra05E_shellMidA
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hw : ContDiffOn ℝ ∞ (fun z => tgReflY2D (!sgn) (torusThickInvV z)) torusThickOpenDom :=
    (tgReflY2D (!sgn)).contDiff.comp_contDiffOn hv
  have hθT : ContDiffOn ℝ ∞ (fun z => rotAngle2D (τ_p + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 1) torusAntiE0)
      torusThickOpenDom :=
    extra05E_contDiff_rotAngle2D_anti.comp_contDiffOn
      (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hw)))
  have hφT : ContDiffOn ℝ ∞ (fun z => -torusThickInvTheta z) torusThickOpenDom := hθ.neg
  have hvT : ContDiffOn ℝ ∞ (fun z => (1 + ε_s + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 0) •
      rotAngle2D s_star (torusThickInvPhi z)) torusThickOpenDom :=
    (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw))).smul
      ((extra05E_contDiff_rotAngle2D_const s_star).comp_contDiffOn hφ)
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * ((1 + ε_s + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 0) •
      rotAngle2D s_star (torusThickInvPhi z)) 0) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvT))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * ((1 + ε_s + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 0) •
      rotAngle2D s_star (torusThickInvPhi z)) 1) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvT))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθT).prodMk (hc2.smul hφT))

private lemma contDiffOn_extra05E_shellMidB (τ_p s_star ε_s ε_t : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) torusThickOpenDom := by
  unfold extra05E_shellMidB
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hw : ContDiffOn ℝ ∞ (fun z => tgReflY2D (!sgn) (torusThickInvV z)) torusThickOpenDom :=
    (tgReflY2D (!sgn)).contDiff.comp_contDiffOn hv
  have hθT : ContDiffOn ℝ ∞ (fun z => -torusThickInvTheta z) torusThickOpenDom := hθ.neg
  have hφT : ContDiffOn ℝ ∞ (fun z => rotAngle2D (τ_p + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 1) torusAntiE0)
      torusThickOpenDom :=
    extra05E_contDiff_rotAngle2D_anti.comp_contDiffOn
      (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hw)))
  have hvT : ContDiffOn ℝ ∞ (fun z => -(1 + ε_s + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 0) •
      rotAngle2D s_star (torusThickInvPhi z)) torusThickOpenDom :=
    ((contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw))).neg).smul
      ((extra05E_contDiff_rotAngle2D_const s_star).comp_contDiffOn hφ)
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (-(1 + ε_s + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 0) •
      rotAngle2D s_star (torusThickInvPhi z)) 0) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hvT))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (-(1 + ε_s + ε_t * (tgReflY2D (!sgn) (torusThickInvV z)) 0) •
      rotAngle2D s_star (torusThickInvPhi z)) 1) torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hvT))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθT).prodMk (hc2.smul hφT))

private lemma extra05E_shellMidA_bijective_fderiv {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z) := by
  obtain ⟨hy_dom, _, _, _, hθ1, hv_pos, _⟩ := extra05E_shellMidA_dom_and_leftInv hp sgn hz
  set y := extra05E_shellMidA τ_p s_star ε_s ε_t sgn z
  have hf : DifferentiableAt ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z :=
    ((contDiffOn_extra05E_shellMidA τ_p s_star ε_s ε_t sgn).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (extra05E_shellMidAInv τ_p s_star ε_s ε_t sgn) y := by
    have hinv_at : ContDiffAt ℝ ∞ extra05E_torusThickInv y := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy_dom)
    have hθ_at : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiffAt_fst.comp y hinv_at
    have hφ_at : ContDiffAt ℝ ∞ torusThickInvPhi y := (contDiffAt_fst.comp _ contDiffAt_snd).comp y hinv_at
    have hv_at : ContDiffAt ℝ ∞ torusThickInvV y := (contDiffAt_snd.comp _ contDiffAt_snd).comp y hinv_at
    have hv_ne : torusThickInvV y ≠ 0 := norm_pos_iff.mp hv_pos
    have hnorm_at : ContDiffAt ℝ ∞ (fun u => ‖torusThickInvV u‖) y := (contDiffAt_norm ℝ hv_ne).comp y hv_at
    have hφrec : ContDiffAt ℝ ∞ (fun u => rotAngle2D (-s_star) (‖torusThickInvV u‖⁻¹ • torusThickInvV u)) y :=
      (extra05E_contDiff_rotAngle2D_const (-s_star)).contDiffAt.comp y ((hnorm_at.inv hv_pos.ne').smul hv_at)
    have harcsin_at : ContDiffAt ℝ ∞ (fun u => Real.arcsin (-(torusThickInvTheta u) 1)) y := by
      have harg : (-(torusThickInvTheta y) 1) ≠ -1 ∧ (-(torusThickInvTheta y) 1) ≠ 1 := by
        have := abs_lt.mp hθ1; constructor <;> linarith
      have h1 : ContDiffAt ℝ ∞ Real.arcsin (-(torusThickInvTheta y) 1) :=
        Real.contDiffAt_arcsin (n := ∞) harg.1 harg.2
      have h2 : ContDiffAt ℝ ∞ (fun u => -(torusThickInvTheta u) 1) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hθ_at).neg
      exact ContDiffAt.comp (g := Real.arcsin) y h1 h2
    have hw_at : ContDiffAt ℝ ∞ (fun u => tgReflY2D (!sgn)
        (WithLp.toLp 2 ![(‖torusThickInvV u‖ - (1 + ε_s)) / ε_t,
          (Real.arcsin (-(torusThickInvTheta u) 1) - τ_p) / ε_t])) y := by
      refine (tgReflY2D (!sgn)).contDiff.contDiffAt.comp y
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_))
      fin_cases i
      · exact (hnorm_at.sub contDiffAt_const).div_const ε_t
      · exact (harcsin_at.sub contDiffAt_const).div_const ε_t
    have hc1 : ContDiffAt ℝ ∞ (fun u => (1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn)
        (WithLp.toLp 2 ![(‖torusThickInvV u‖ - (1 + ε_s)) / ε_t,
          (Real.arcsin (-(torusThickInvTheta u) 1) - τ_p) / ε_t])) 0) • (-torusThickInvPhi u)) y :=
      (contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hw_at))).smul hφ_at.neg
    have hc2 : ContDiffAt ℝ ∞ (fun u => (1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn)
        (WithLp.toLp 2 ![(‖torusThickInvV u‖ - (1 + ε_s)) / ε_t,
          (Real.arcsin (-(torusThickInvTheta u) 1) - τ_p) / ε_t])) 1) •
        rotAngle2D (-s_star) (‖torusThickInvV u‖⁻¹ • torusThickInvV u)) y :=
      (contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hw_at))).smul hφrec
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp y (hc1.prodMk hc2)).differentiableAt (by simp)
  have hev : (extra05E_shellMidAInv τ_p s_star ε_s ε_t sgn ∘ extra05E_shellMidA τ_p s_star ε_s ε_t sgn) =ᶠ[𝓝 z] id :=
    Filter.Eventually.mono (isOpen_swarmParTorusOpenDom.mem_nhds hz) fun u hu =>
      (extra05E_shellMidA_dom_and_leftInv hp sgn hu).2.2.2.2.2.2
  have hcomp : (fderiv ℝ (extra05E_shellMidAInv τ_p s_star ε_s ε_t sgn) y).comp
      (fderiv ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hg hf, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z) := fun a b h => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    calc a = fderiv ℝ (extra05E_shellMidAInv τ_p s_star ε_s ε_t sgn) y
            (fderiv ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z a) := by simpa using ha.symm
      _ = fderiv ℝ (extra05E_shellMidAInv τ_p s_star ε_s ε_t sgn) y
            (fderiv ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z b) := by rw [h]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma extra05E_shellMidB_bijective_fderiv {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z) := by
  obtain ⟨hy_dom, _, _, _, hφ1, hv_pos, _⟩ := extra05E_shellMidB_dom_and_leftInv hp sgn hz
  set y := extra05E_shellMidB τ_p s_star ε_s ε_t sgn z
  have hf : DifferentiableAt ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z :=
    ((contDiffOn_extra05E_shellMidB τ_p s_star ε_s ε_t sgn).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (extra05E_shellMidBInv τ_p s_star ε_s ε_t sgn) y := by
    have hinv_at : ContDiffAt ℝ ∞ extra05E_torusThickInv y := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy_dom)
    have hθ_at : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiffAt_fst.comp y hinv_at
    have hφ_at : ContDiffAt ℝ ∞ torusThickInvPhi y := (contDiffAt_fst.comp _ contDiffAt_snd).comp y hinv_at
    have hv_at : ContDiffAt ℝ ∞ torusThickInvV y := (contDiffAt_snd.comp _ contDiffAt_snd).comp y hinv_at
    have hv_ne : torusThickInvV y ≠ 0 := norm_pos_iff.mp hv_pos
    have hnorm_at : ContDiffAt ℝ ∞ (fun u => ‖torusThickInvV u‖) y := (contDiffAt_norm ℝ hv_ne).comp y hv_at
    have hφrec : ContDiffAt ℝ ∞ (fun u => rotAngle2D (-s_star) (‖torusThickInvV u‖⁻¹ • (-torusThickInvV u))) y :=
      (extra05E_contDiff_rotAngle2D_const (-s_star)).contDiffAt.comp y ((hnorm_at.inv hv_pos.ne').smul hv_at.neg)
    have harcsin_at : ContDiffAt ℝ ∞ (fun u => Real.arcsin (-(torusThickInvPhi u) 1)) y := by
      have harg : (-(torusThickInvPhi y) 1) ≠ -1 ∧ (-(torusThickInvPhi y) 1) ≠ 1 := by
        have := abs_lt.mp hφ1; constructor <;> linarith
      have h1 : ContDiffAt ℝ ∞ Real.arcsin (-(torusThickInvPhi y) 1) :=
        Real.contDiffAt_arcsin (n := ∞) harg.1 harg.2
      have h2 : ContDiffAt ℝ ∞ (fun u => -(torusThickInvPhi u) 1) y :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hφ_at).neg
      exact ContDiffAt.comp (g := Real.arcsin) y h1 h2
    have hw_at : ContDiffAt ℝ ∞ (fun u => tgReflY2D (!sgn)
        (WithLp.toLp 2 ![(‖torusThickInvV u‖ - (1 + ε_s)) / ε_t,
          (Real.arcsin (-(torusThickInvPhi u) 1) - τ_p) / ε_t])) y := by
      refine (tgReflY2D (!sgn)).contDiff.contDiffAt.comp y
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_))
      fin_cases i
      · exact (hnorm_at.sub contDiffAt_const).div_const ε_t
      · exact (harcsin_at.sub contDiffAt_const).div_const ε_t
    have hc1 : ContDiffAt ℝ ∞ (fun u => (1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn)
        (WithLp.toLp 2 ![(‖torusThickInvV u‖ - (1 + ε_s)) / ε_t,
          (Real.arcsin (-(torusThickInvPhi u) 1) - τ_p) / ε_t])) 0) • (-torusThickInvTheta u)) y :=
      (contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hw_at))).smul hθ_at.neg
    have hc2 : ContDiffAt ℝ ∞ (fun u => (1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn)
        (WithLp.toLp 2 ![(‖torusThickInvV u‖ - (1 + ε_s)) / ε_t,
          (Real.arcsin (-(torusThickInvPhi u) 1) - τ_p) / ε_t])) 1) •
        rotAngle2D (-s_star) (‖torusThickInvV u‖⁻¹ • (-torusThickInvV u))) y :=
      (contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hw_at))).smul hφrec
    exact (contDiff_euc2ProdToEuc4.contDiffAt.comp y (hc1.prodMk hc2)).differentiableAt (by simp)
  have hev : (extra05E_shellMidBInv τ_p s_star ε_s ε_t sgn ∘ extra05E_shellMidB τ_p s_star ε_s ε_t sgn) =ᶠ[𝓝 z] id :=
    Filter.Eventually.mono (isOpen_swarmParTorusOpenDom.mem_nhds hz) fun u hu =>
      (extra05E_shellMidB_dom_and_leftInv hp sgn hu).2.2.2.2.2.2
  have hcomp : (fderiv ℝ (extra05E_shellMidBInv τ_p s_star ε_s ε_t sgn) y).comp
      (fderiv ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hg hf, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z) := fun a b h => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    calc a = fderiv ℝ (extra05E_shellMidBInv τ_p s_star ε_s ε_t sgn) y
            (fderiv ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z a) := by simpa using ha.symm
      _ = fderiv ℝ (extra05E_shellMidBInv τ_p s_star ε_s ε_t sgn) y
            (fderiv ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z b) := by rw [h]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Smoothness of `extra05E_shellTorusMapA` on `swarmParTorusOpenDom`. -/
lemma contDiffOn_extra05E_shellTorusMapA (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    ContDiffOn ℝ ∞ (extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn) swarmParTorusOpenDom := by
  have hmid : ContDiffOn ℝ ∞ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) swarmParTorusOpenDom :=
    (contDiffOn_extra05E_shellMidA τ_p s_star ε_s ε_t sgn).mono inter_subset_left
  have hstrip : ContDiffOn ℝ ∞ (fun z => extra05E_normalStrip4D sgnV1 α ρ
      (extra05E_shellMidA τ_p s_star ε_s ε_t sgn z)) swarmParTorusOpenDom :=
    (contDiffOn_extra05E_normalStrip4D sgnV1 α ρ).comp hmid fun z hz =>
      (extra05E_shellMidA_dom_and_leftInv hp sgn hz).1
  have hmem_a4 : ∀ z ∈ swarmParTorusOpenDom,
      extra05E_normalStrip4D sgnV1 α ρ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn z) ∈ a4TorusAnnulusDom :=
    fun z hz => by
      obtain ⟨h1, h2, h3, _⟩ := extra05E_shellMidA_dom_and_leftInv hp sgn hz
      exact extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 h1 h2 h3
  have htw : ContDiffOn ℝ ∞ (fun z => a4CliffordTwist (extra05E_normalStrip4D sgnV1 α ρ
      (extra05E_shellMidA τ_p s_star ε_s ε_t sgn z))) swarmParTorusOpenDom :=
    a4CliffordTwist_smooth.comp hstrip hmem_a4
  exact swarmPsiShift_smooth.comp htw fun z hz => a4CliffordTwist_mem_dom (hmem_a4 z hz)

/-- Smoothness of `extra05E_shellTorusMapB` on `swarmParTorusOpenDom`. -/
lemma contDiffOn_extra05E_shellTorusMapB (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    ContDiffOn ℝ ∞ (extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn) swarmParTorusOpenDom := by
  have hmid : ContDiffOn ℝ ∞ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) swarmParTorusOpenDom :=
    (contDiffOn_extra05E_shellMidB τ_p s_star ε_s ε_t sgn).mono inter_subset_left
  have hstrip : ContDiffOn ℝ ∞ (fun z => extra05E_normalStrip4D sgnV1 α ρ
      (extra05E_shellMidB τ_p s_star ε_s ε_t sgn z)) swarmParTorusOpenDom :=
    (contDiffOn_extra05E_normalStrip4D sgnV1 α ρ).comp hmid fun z hz =>
      (extra05E_shellMidB_dom_and_leftInv hp sgn hz).1
  have hmem_a4 : ∀ z ∈ swarmParTorusOpenDom,
      extra05E_normalStrip4D sgnV1 α ρ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn z) ∈ a4TorusAnnulusDom :=
    fun z hz => by
      obtain ⟨h1, h2, h3, _⟩ := extra05E_shellMidB_dom_and_leftInv hp sgn hz
      exact extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 h1 h2 h3
  have htw : ContDiffOn ℝ ∞ (fun z => a4CliffordTwist (extra05E_normalStrip4D sgnV1 α ρ
      (extra05E_shellMidB τ_p s_star ε_s ε_t sgn z))) swarmParTorusOpenDom :=
    a4CliffordTwist_smooth.comp hstrip hmem_a4
  exact swarmPsiShift_smooth.comp htw fun z hz => a4CliffordTwist_mem_dom (hmem_a4 z hz)

/-- Everywhere regular (`Function.Bijective fderiv`) of `extra05E_shellTorusMapA` on `swarmParTorusOpenDom`. -/
lemma extra05E_shellTorusMapA_bijective_fderiv (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn) z) := by
  obtain ⟨hmid_dom, hv0, hv1, _⟩ := extra05E_shellMidA_dom_and_leftInv hp sgn hz
  set y₁ := extra05E_shellMidA τ_p s_star ε_s ε_t sgn z
  set y₂ := extra05E_normalStrip4D sgnV1 α ρ y₁
  set y₃ := a4CliffordTwist y₂
  have hstrip_mem : y₂ ∈ a4TorusAnnulusDom :=
    extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hmid_dom hv0 hv1
  have htw_mem : y₃ ∈ a4TorusAnnulusDom := a4CliffordTwist_mem_dom hstrip_mem
  have hd_mid : DifferentiableAt ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z :=
    ((contDiffOn_extra05E_shellMidA τ_p s_star ε_s ε_t sgn).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hd_st : DifferentiableAt ℝ (extra05E_normalStrip4D sgnV1 α ρ) y₁ :=
    ((contDiffOn_extra05E_normalStrip4D sgnV1 α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hmid_dom)).differentiableAt (by simp)
  have hd_tw : DifferentiableAt ℝ a4CliffordTwist y₂ :=
    (a4CliffordTwist_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds hstrip_mem)).differentiableAt (by simp)
  have hd_psi : DifferentiableAt ℝ swarmPsiShift y₃ :=
    (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds htw_mem)).differentiableAt (by simp)
  have h1 : fderiv ℝ (extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn) z =
      (fderiv ℝ swarmPsiShift y₃).comp ((fderiv ℝ a4CliffordTwist y₂).comp
        ((fderiv ℝ (extra05E_normalStrip4D sgnV1 α ρ) y₁).comp (fderiv ℝ (extra05E_shellMidA τ_p s_star ε_s ε_t sgn) z))) := by
    have c1 := fderiv_comp z hd_st hd_mid
    have c2 := fderiv_comp z hd_tw (hd_st.comp z hd_mid)
    have c3 := fderiv_comp z hd_psi (hd_tw.comp z (hd_st.comp z hd_mid))
    change fderiv ℝ (swarmPsiShift ∘ (a4CliffordTwist ∘ (extra05E_normalStrip4D sgnV1 α ρ ∘ extra05E_shellMidA τ_p s_star ε_s ε_t sgn))) z = _
    rw [c3, c2, c1]; rfl
  rw [h1]
  exact (swarmPsiShift_bijective_fderiv htw_mem).comp
    ((a4CliffordTwist_bijective_fderiv hstrip_mem).comp
      ((extra05E_normalStrip4D_bijective_fderiv sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hmid_dom hv0 hv1).comp
        (extra05E_shellMidA_bijective_fderiv hp sgn hz)))

/-- Everywhere regular (`Function.Bijective fderiv`) of `extra05E_shellTorusMapB` on `swarmParTorusOpenDom`. -/
lemma extra05E_shellTorusMapB_bijective_fderiv (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn) z) := by
  obtain ⟨hmid_dom, hv0, hv1, _⟩ := extra05E_shellMidB_dom_and_leftInv hp sgn hz
  set y₁ := extra05E_shellMidB τ_p s_star ε_s ε_t sgn z
  set y₂ := extra05E_normalStrip4D sgnV1 α ρ y₁
  set y₃ := a4CliffordTwist y₂
  have hstrip_mem : y₂ ∈ a4TorusAnnulusDom :=
    extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hmid_dom hv0 hv1
  have htw_mem : y₃ ∈ a4TorusAnnulusDom := a4CliffordTwist_mem_dom hstrip_mem
  have hd_mid : DifferentiableAt ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z :=
    ((contDiffOn_extra05E_shellMidB τ_p s_star ε_s ε_t sgn).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hd_st : DifferentiableAt ℝ (extra05E_normalStrip4D sgnV1 α ρ) y₁ :=
    ((contDiffOn_extra05E_normalStrip4D sgnV1 α ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hmid_dom)).differentiableAt (by simp)
  have hd_tw : DifferentiableAt ℝ a4CliffordTwist y₂ :=
    (a4CliffordTwist_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds hstrip_mem)).differentiableAt (by simp)
  have hd_psi : DifferentiableAt ℝ swarmPsiShift y₃ :=
    (swarmPsiShift_smooth.contDiffAt (isOpen_a4TorusAnnulusDom.mem_nhds htw_mem)).differentiableAt (by simp)
  have h1 : fderiv ℝ (extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn) z =
      (fderiv ℝ swarmPsiShift y₃).comp ((fderiv ℝ a4CliffordTwist y₂).comp
        ((fderiv ℝ (extra05E_normalStrip4D sgnV1 α ρ) y₁).comp (fderiv ℝ (extra05E_shellMidB τ_p s_star ε_s ε_t sgn) z))) := by
    have c1 := fderiv_comp z hd_st hd_mid
    have c2 := fderiv_comp z hd_tw (hd_st.comp z hd_mid)
    have c3 := fderiv_comp z hd_psi (hd_tw.comp z (hd_st.comp z hd_mid))
    change fderiv ℝ (swarmPsiShift ∘ (a4CliffordTwist ∘ (extra05E_normalStrip4D sgnV1 α ρ ∘ extra05E_shellMidB τ_p s_star ε_s ε_t sgn))) z = _
    rw [c3, c2, c1]; rfl
  rw [h1]
  exact (swarmPsiShift_bijective_fderiv htw_mem).comp
    ((a4CliffordTwist_bijective_fderiv hstrip_mem).comp
      ((extra05E_normalStrip4D_bijective_fderiv sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hmid_dom hv0 hv1).comp
        (extra05E_shellMidB_bijective_fderiv hp sgn hz)))

/-- Global injectivity of `extra05E_shellTorusMapA` on `swarmFullThickTorus4D`. -/
lemma extra05E_shellTorusMapA_injOn_full (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    Set.InjOn (extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn) swarmFullThickTorus4D := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hd1 := swarmFullThickTorus4D_subset_openDom hz₁
  have hd2 := swarmFullThickTorus4D_subset_openDom hz₂
  obtain ⟨hm1, hv10, hv11, _, _, _, hinv1⟩ := extra05E_shellMidA_dom_and_leftInv hp sgn hd1
  obtain ⟨hm2, hv20, hv21, _, _, _, hinv2⟩ := extra05E_shellMidA_dom_and_leftInv hp sgn hd2
  have ha1 := extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hm1 hv10 hv11
  have ha2 := extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hm2 hv20 hv21
  have hst := a4CliffordTwist_injOn ha1 ha2
    (swarmPsiShift_injOn (a4CliffordTwist_mem_dom ha1) (a4CliffordTwist_mem_dom ha2) hEq)
  set y₁ := extra05E_shellMidA τ_p s_star ε_s ε_t sgn z₁
  set y₂ := extra05E_shellMidA τ_p s_star ε_s ε_t sgn z₂
  obtain ⟨hθ1, hφ1⟩ := extra05E_torusThickInv_unit hm1
  obtain ⟨hθ2, hφ2⟩ := extra05E_torusThickInv_unit hm2
  have hf10 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₁)) 0| < 5 / 4 := by rwa [swarmParFlipV1_apply0]
  have hf11 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₁)) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv11]
  have hf20 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₂)) 0| < 5 / 4 := by rwa [swarmParFlipV1_apply0]
  have hf21 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₂)) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv21]
  obtain ⟨c10, c11⟩ := extra05E_normalStripMap_coords_lt2 hp.hα16 hp.hρ0 hp.hρ32 hf10 hf11
  obtain ⟨c20, c21⟩ := extra05E_normalStripMap_coords_lt2 hp.hα16 hp.hρ0 hp.hρ32 hf20 hf21
  obtain ⟨a1, b1, v1, _⟩ := torusThickInv_leftInverse_open hθ1 hφ1 c10 c11
  obtain ⟨a2, b2, v2, _⟩ := torusThickInv_leftInverse_open hθ2 hφ2 c20 c21
  have hθ_eq : torusThickInvTheta y₁ = torusThickInvTheta y₂ := by
    rw [← a1, ← a2]; exact congrArg torusThickInvTheta hst
  have hφ_eq : torusThickInvPhi y₁ = torusThickInvPhi y₂ := by
    rw [← b1, ← b2]; exact congrArg torusThickInvPhi hst
  have hns_eq : normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV y₁)) =
      normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV y₂)) := by
    rw [← v1, ← v2]; exact congrArg torusThickInvV hst
  have hfl_eq := normalStripMap_injOn hp.hα16 hp.hρ0 hp.hρ32
    (hf11.le.trans (by norm_num)) (hf21.le.trans (by norm_num)) hns_eq
  have hv_eq : torusThickInvV y₁ = torusThickInvV y₂ := by
    have := congrArg (swarmParFlipV1 sgnV1) hfl_eq
    rwa [swarmParFlipV1_involutive, swarmParFlipV1_involutive] at this
  have hy_eq : y₁ = y₂ := by
    rw [← torusThickMap_rightInverse hm1, ← torusThickMap_rightInverse hm2, hθ_eq, hφ_eq, hv_eq]
  rw [← hinv1, ← hinv2, hy_eq]

/-- Global injectivity of `extra05E_shellTorusMapB` on `swarmFullThickTorus4D`. -/
lemma extra05E_shellTorusMapB_injOn_full (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    Set.InjOn (extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn) swarmFullThickTorus4D := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hd1 := swarmFullThickTorus4D_subset_openDom hz₁
  have hd2 := swarmFullThickTorus4D_subset_openDom hz₂
  obtain ⟨hm1, hv10, hv11, _, _, _, hinv1⟩ := extra05E_shellMidB_dom_and_leftInv hp sgn hd1
  obtain ⟨hm2, hv20, hv21, _, _, _, hinv2⟩ := extra05E_shellMidB_dom_and_leftInv hp sgn hd2
  have ha1 := extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hm1 hv10 hv11
  have ha2 := extra05E_normalStrip4D_mem_dom sgnV1 hp.hα16 hp.hρ0 hp.hρ32 hm2 hv20 hv21
  have hst := a4CliffordTwist_injOn ha1 ha2
    (swarmPsiShift_injOn (a4CliffordTwist_mem_dom ha1) (a4CliffordTwist_mem_dom ha2) hEq)
  set y₁ := extra05E_shellMidB τ_p s_star ε_s ε_t sgn z₁
  set y₂ := extra05E_shellMidB τ_p s_star ε_s ε_t sgn z₂
  obtain ⟨hθ1, hφ1⟩ := extra05E_torusThickInv_unit hm1
  obtain ⟨hθ2, hφ2⟩ := extra05E_torusThickInv_unit hm2
  have hf10 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₁)) 0| < 5 / 4 := by rwa [swarmParFlipV1_apply0]
  have hf11 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₁)) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv11]
  have hf20 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₂)) 0| < 5 / 4 := by rwa [swarmParFlipV1_apply0]
  have hf21 : |(swarmParFlipV1 sgnV1 (torusThickInvV y₂)) 1| < 5 / 4 := by
    rw [swarmParFlipV1_apply1]; split_ifs <;> simp [hv21]
  obtain ⟨c10, c11⟩ := extra05E_normalStripMap_coords_lt2 hp.hα16 hp.hρ0 hp.hρ32 hf10 hf11
  obtain ⟨c20, c21⟩ := extra05E_normalStripMap_coords_lt2 hp.hα16 hp.hρ0 hp.hρ32 hf20 hf21
  obtain ⟨a1, b1, v1, _⟩ := torusThickInv_leftInverse_open hθ1 hφ1 c10 c11
  obtain ⟨a2, b2, v2, _⟩ := torusThickInv_leftInverse_open hθ2 hφ2 c20 c21
  have hθ_eq : torusThickInvTheta y₁ = torusThickInvTheta y₂ := by
    rw [← a1, ← a2]; exact congrArg torusThickInvTheta hst
  have hφ_eq : torusThickInvPhi y₁ = torusThickInvPhi y₂ := by
    rw [← b1, ← b2]; exact congrArg torusThickInvPhi hst
  have hns_eq : normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV y₁)) =
      normalStripMap α ρ (swarmParFlipV1 sgnV1 (torusThickInvV y₂)) := by
    rw [← v1, ← v2]; exact congrArg torusThickInvV hst
  have hfl_eq := normalStripMap_injOn hp.hα16 hp.hρ0 hp.hρ32
    (hf11.le.trans (by norm_num)) (hf21.le.trans (by norm_num)) hns_eq
  have hv_eq : torusThickInvV y₁ = torusThickInvV y₂ := by
    have := congrArg (swarmParFlipV1 sgnV1) hfl_eq
    rwa [swarmParFlipV1_involutive, swarmParFlipV1_involutive] at this
  have hy_eq : y₁ = y₂ := by
    rw [← torusThickMap_rightInverse hm1, ← torusThickMap_rightInverse hm2, hθ_eq, hφ_eq, hv_eq]
  rw [← hinv1, ← hinv2, hy_eq]

/-! ### Algebraic Separation: `‖fst‖ > ‖snd‖`, `‖fst‖ > 63/64`, `ball 0 2`, and Shell/Torus Disjointness -/

private lemma extra05E_shell_norm_bounds {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    {θ φ v_in : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1)
    (hv_hi : ‖v_in‖ ≤ 1 + α / 8) :
    let z := swarmPsiShift (a4CliffordTwist (torusThickMap θ φ (normalStripMap α ρ v_in)))
    ‖euc4SndCLM z‖ < ‖euc4FstCLM z‖ ∧ (63 / 64 : ℝ) < ‖euc4FstCLM z‖ ∧
    z ∈ Metric.ball (0 : Euc4) 2 := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hv0_le : |v_in 0| ≤ 1 + α / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in 0).trans hv_hi
  have hv1_le : |v_in 1| ≤ 1 + α / 8 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in 1).trans hv_hi
  have hv0_lt : |v_in 0| < 5 / 4 := hv0_le.trans_lt (by linarith)
  have hv1_lt : |v_in 1| < 5 / 4 := hv1_le.trans_lt (by linarith)
  obtain ⟨c0, c1⟩ := extra05E_normalStripMap_coords_lt2 hα16 hρ0 hρ32 hv0_lt hv1_lt
  set V := normalStripMap α ρ v_in
  have hc0_pos : 0 < 1 + (1 / 4 : ℝ) * V 0 := by linarith [(abs_lt.mp c0).1]
  have hc1_pos : 0 < 1 + (1 / 4 : ℝ) * V 1 := by linarith [(abs_lt.mp c1).1]
  -- Exact norms of `a4CliffordTwist (torusThickMap θ φ V)`:
  have htm_fst : ‖euc4FstCLM (torusThickMap θ φ V)‖ = 1 + (1 / 4 : ℝ) * V 0 := by
    simp only [torusThickMap, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hθ, mul_one, Real.norm_of_nonneg hc0_pos.le]
  have htm_snd : ‖euc4SndCLM (torusThickMap θ φ V)‖ = 1 + (1 / 4 : ℝ) * V 1 := by
    simp only [torusThickMap, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, hφ, mul_one, Real.norm_of_nonneg hc1_pos.le]
  have hR1 : a4CliffordTwistR1 (torusThickMap θ φ V) = 1 + (V 0 + V 1) / 64 := by
    unfold a4CliffordTwistR1; rw [htm_fst, htm_snd]; ring
  have hR2 : a4CliffordTwistR2 (torusThickMap θ φ V) = 1 + (V 0 - V 1) / 64 := by
    unfold a4CliffordTwistR2; rw [htm_fst, htm_snd]; ring
  have hR1_pos : 0 < 1 + (V 0 + V 1) / 64 := by linarith [(abs_lt.mp c0).1, (abs_lt.mp c1).1]
  have hR2_pos : 0 < 1 + (V 0 - V 1) / 64 := by linarith [(abs_lt.mp c0).1, (abs_lt.mp c1).2]
  have htm_fst_pos : 0 < ‖(euc4ToEuc2Prod (torusThickMap θ φ V)).1‖ := by
    change 0 < ‖euc4FstCLM (torusThickMap θ φ V)‖; rw [htm_fst]; exact hc0_pos
  have htm_snd_pos : 0 < ‖(euc4ToEuc2Prod (torusThickMap θ φ V)).2‖ := by
    change 0 < ‖euc4SndCLM (torusThickMap θ φ V)‖; rw [htm_snd]; exact hc1_pos
  have hnorm1 : ‖euc4FstCLM (swarmPsiShift (a4CliffordTwist (torusThickMap θ φ V)))‖ = 1 + (V 0 + V 1) / 64 := by
    change ‖swarmAngleShift2D (euc4FstCLM (a4CliffordTwist (torusThickMap θ φ V)))‖ = _
    rw [norm_swarmAngleShift2D]
    simp only [a4CliffordTwist, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, neg_smul, norm_neg, norm_smul, hR1, Real.norm_eq_abs,
      abs_div, abs_of_pos hR1_pos, abs_norm]
    field_simp [htm_fst_pos.ne']
  have hnorm2 : ‖euc4SndCLM (swarmPsiShift (a4CliffordTwist (torusThickMap θ φ V)))‖ = 1 + (V 0 - V 1) / 64 := by
    change ‖swarmAngleShift2D (euc4SndCLM (a4CliffordTwist (torusThickMap θ φ V)))‖ = _
    rw [norm_swarmAngleShift2D]
    simp only [a4CliffordTwist, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, neg_smul, norm_neg, norm_smul, hR2, Real.norm_eq_abs,
      abs_div, abs_of_pos hR2_pos, abs_norm]
    field_simp [htm_snd_pos.ne']
  -- Lower bound on `V 1 = sin(α + ρ * stripAngle(v_in 1))`:
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hsa : |stripAngle (v_in 1)| ≤ Real.sqrt 2 * |v_in 1| := abs_stripAngle_le _
  have harg_lo : α / 2 < α + ρ * stripAngle (v_in 1) := by
    have h1 : |ρ * stripAngle (v_in 1)| ≤ ρ * (Real.sqrt 2 * |v_in 1|) := by
      rw [abs_mul, abs_of_pos hρ0]; exact mul_le_mul_of_nonneg_left hsa hρ0.le
    have h2 : Real.sqrt 2 * |v_in 1| < 2 := by nlinarith [Real.sqrt_nonneg 2, abs_nonneg (v_in 1)]
    have h3 := (abs_le.mp h1).1
    nlinarith
  have harg_hi : α + ρ * stripAngle (v_in 1) < 1 / 4 :=
    (abs_lt.mp (normalStripMap_angle_bound hα16 hρ0 hρ32 (hv1_lt.le.trans (by norm_num)))).2
  have hV1_gt : α / 3 < V 1 := by
    have hV1_eq : V 1 = Real.sin (α + ρ * stripAngle (v_in 1)) := rfl
    rw [hV1_eq]
    have hθa_pos : 0 < α + ρ * stripAngle (v_in 1) := by linarith only [hα0, harg_lo]
    have hs := Real.sin_gt_sub_cube hθa_pos
    have hsq : (α + ρ * stripAngle (v_in 1)) ^ 2 < 1 / 16 := by nlinarith only [hθa_pos, harg_hi]
    have hcube : (α + ρ * stripAngle (v_in 1)) ^ 3 / 6 < (α + ρ * stripAngle (v_in 1)) / 6 := by
      nlinarith only [hθa_pos, hsq]
    linarith only [hα0, harg_lo, hs, hcube]
  have hV1_pos : 0 < V 1 := by linarith
  -- Lower bound `-(1 + α / 3) < V 0` (gives `V 0 + V 1 > -1`, hence `‖fst‖ > 63 / 64`!):
  have hV0_gt : -(1 + α / 3) < V 0 := by
    have hvsq : (v_in 0) ^ 2 + (v_in 1) ^ 2 ≤ (1 + α / 8) ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq v_in; rw [Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      have hle : ‖v_in‖ ^ 2 ≤ (1 + α / 8) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg v_in) hv_hi 2
      linarith
    have hsd_b := stripDeriv_bounds (v_in 1)
    have hsd_sq : (stripDeriv (v_in 1)) ^ 2 ≤ 2 := by
      calc (stripDeriv (v_in 1)) ^ 2 ≤ (Real.sqrt 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith [hsd_b.1]) hsd_b.2 2
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hδ_nn : (0 : ℝ) ≤ (1 + α / 8) ^ 2 - 1 := by nlinarith only [hα0]
    have hδ_hi : ((1 + α / 8) ^ 2 - 1) * 2 ≤ (3 / 5 : ℝ) * α := by nlinarith only [hα0, hα]
    have hV0sq : (v_in 0 * stripDeriv (v_in 1)) ^ 2 ≤ 1 + (3 / 5 : ℝ) * α := by
      rw [mul_pow]
      by_cases h1 : |v_in 1| ≤ 1
      · have hmul := stripDeriv_one_sub_sq_mul_sq_le_one h1
        have hstep : (v_in 0) ^ 2 ≤ (1 - (v_in 1) ^ 2) + ((1 + α / 8) ^ 2 - 1) := by linarith only [hvsq]
        have h1' : (v_in 0) ^ 2 * (stripDeriv (v_in 1)) ^ 2 ≤
            (1 - (v_in 1) ^ 2) * (stripDeriv (v_in 1)) ^ 2 +
              ((1 + α / 8) ^ 2 - 1) * (stripDeriv (v_in 1)) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hstep (sq_nonneg (stripDeriv (v_in 1)))
          linarith only [this]
        have h2' : ((1 + α / 8) ^ 2 - 1) * (stripDeriv (v_in 1)) ^ 2 ≤ ((1 + α / 8) ^ 2 - 1) * 2 :=
          mul_le_mul_of_nonneg_left hsd_sq hδ_nn
        linarith only [hmul, h1', h2', hδ_hi]
      · have h1' : 1 ≤ (v_in 1) ^ 2 := by
          rw [← sq_abs]
          have : (1 : ℝ) ≤ |v_in 1| := (not_le.mp h1).le
          exact one_le_pow₀ this
        have hv0_sq : (v_in 0) ^ 2 ≤ (1 + α / 8) ^ 2 - 1 := by linarith only [hvsq, h1']
        have hprod : (v_in 0) ^ 2 * (stripDeriv (v_in 1)) ^ 2 ≤ ((1 + α / 8) ^ 2 - 1) * 2 :=
          mul_le_mul hv0_sq hsd_sq (sq_nonneg _) hδ_nn
        linarith only [hprod, hδ_hi]
    have hV0_abs_sq : (V 0) ^ 2 ≤ 1 + (3 / 5 : ℝ) * α := by
      have hV0_def : V 0 = v_in 0 * Real.cos (α + ρ * stripAngle (v_in 1)) * stripDeriv (v_in 1) := rfl
      rw [hV0_def]
      have heq : (v_in 0 * Real.cos (α + ρ * stripAngle (v_in 1)) * stripDeriv (v_in 1)) ^ 2 =
          (Real.cos (α + ρ * stripAngle (v_in 1))) ^ 2 * (v_in 0 * stripDeriv (v_in 1)) ^ 2 := by ring
      rw [heq]
      have hc2 : (Real.cos (α + ρ * stripAngle (v_in 1))) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
      have hmul := mul_le_mul_of_nonneg_right hc2 (sq_nonneg (v_in 0 * stripDeriv (v_in 1)))
      linarith only [hmul, hV0sq]
    have hlt : (V 0) ^ 2 < (1 + α / 3) ^ 2 := by
      have : 1 + (3 / 5 : ℝ) * α < (1 + α / 3) ^ 2 := by nlinarith only [hα0]
      linarith only [hV0_abs_sq, this]
    have habs : |V 0| < 1 + α / 3 := by
      rw [← abs_of_pos (by linarith only [hα0] : 0 < 1 + α / 3)]
      exact sq_lt_sq.mp hlt
    exact (abs_lt.mp habs).1
  -- Containment in `ball 0 2`:
  have hball : swarmPsiShift (a4CliffordTwist (torusThickMap θ φ V)) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    set z := swarmPsiShift (a4CliffordTwist (torusThickMap θ φ V))
    have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]
      ring
    have h1_lt : ‖euc4FstCLM z‖ < 5 / 4 := by rw [hnorm1]; linarith only [(abs_lt.mp c0).2, (abs_lt.mp c1).2]
    have h2_lt : ‖euc4SndCLM z‖ < 5 / 4 := by rw [hnorm2]; linarith only [(abs_lt.mp c0).2, (abs_lt.mp c1).1]
    nlinarith only [hsq, h1_lt, h2_lt, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  refine ⟨by rw [hnorm1, hnorm2]; linarith only [hV1_pos], by rw [hnorm1]; linarith only [hV1_gt, hV0_gt], hball⟩

/-- **Algebraic Separation & `ball 0 2` Containment (Case A)**:
Every point of `extra05E_shellTorusMapA '' swarmFullThickTorus4D` satisfies `‖snd‖ < ‖fst‖`,
`63/64 < ‖fst‖`, and `z ∈ Metric.ball 0 2` (100% disjoint from `v0ModelArchedCrescent`,
`v0ModelExactNeck`, and `v0ModelOuterSlab`)! -/
lemma extra05E_shellTorusMapA_bounds (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    let w := extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn z
    ‖euc4SndCLM w‖ < ‖euc4FstCLM w‖ ∧ (63 / 64 : ℝ) < ‖euc4FstCLM w‖ ∧
    w ∈ Metric.ball (0 : Euc4) 2 := by
  rcases hz with ⟨θ, φ, w, hθ, hφ, hw, rfl⟩
  have hw0 : |w 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  rw [extra05E_shellTorusMapA_on_thick sgnV1 hp sgn hθ hφ hw0 hw1]
  have hw0' : |(tgReflY2D (!sgn) w) 0| ≤ 1 := by
    have : (tgReflY2D (!sgn) w) 0 = w 0 := by cases sgn <;> simp [tgReflY2D]
    rw [this]; exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hr_pos : 0 < 1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0 := by
    have := abs_le.mp hw0'; nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0]
  have hv_le : ‖swarmParFlipV1 sgnV1 ((1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ)‖ ≤ 1 + α / 8 := by
    rw [norm_swarmParFlipV1, norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ, mul_one]
    have := abs_le.mp hw0'; nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0, hp.hεs_le_α]
  exact extra05E_shell_norm_bounds hp.hα0 hp.hα hp.hρ0 hp.hρ
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_neg, hθ]) hv_le

/-- **Algebraic Separation & `ball 0 2` Containment (Case B)**. -/
lemma extra05E_shellTorusMapB_bounds (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    let w := extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn z
    ‖euc4SndCLM w‖ < ‖euc4FstCLM w‖ ∧ (63 / 64 : ℝ) < ‖euc4FstCLM w‖ ∧
    w ∈ Metric.ball (0 : Euc4) 2 := by
  rcases hz with ⟨θ, φ, w, hθ, hφ, hw, rfl⟩
  have hw0 : |w 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  rw [extra05E_shellTorusMapB_on_thick sgnV1 hp sgn hθ hφ hw0 hw1]
  have hw0' : |(tgReflY2D (!sgn) w) 0| ≤ 1 := by
    have : (tgReflY2D (!sgn) w) 0 = w 0 := by cases sgn <;> simp [tgReflY2D]
    rw [this]; exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hr_pos : 0 < 1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0 := by
    have := abs_le.mp hw0'; nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0]
  have hv_le : ‖swarmParFlipV1 sgnV1 (-(1 + ε_s + ε_t * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ)‖ ≤ 1 + α / 8 := by
    rw [norm_swarmParFlipV1, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le,
      norm_rotAngle2D, hφ, mul_one]
    have := abs_le.mp hw0'; nlinarith [hp.hεt0, hp.hεt_le, hp.hεs0, hp.hεs_le_α]
  exact extra05E_shell_norm_bounds hp.hα0 hp.hα hp.hρ0 hp.hρ
    (by rw [norm_neg, hθ]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv_le

/-- Disjointness from `v0ModelArchedCrescent` (Case A & Case B). -/
lemma extra05E_shellTorusMapA_disj_crescent (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    Disjoint (extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn '' swarmFullThickTorus4D)
      v0ModelArchedCrescent := by
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hcr
  have h1 := (extra05E_shellTorusMapA_bounds sgnV1 hp sgn hz).1
  have h2 := (v0ModelArchedCrescent_bounds hcr).2.1
  linarith

lemma extra05E_shellTorusMapB_disj_crescent (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    Disjoint (extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn '' swarmFullThickTorus4D)
      v0ModelArchedCrescent := by
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hcr
  have h1 := (extra05E_shellTorusMapB_bounds sgnV1 hp sgn hz).1
  have h2 := (v0ModelArchedCrescent_bounds hcr).2.1
  linarith

/-- Helper extracting `v_in` norm equality from equality of two `swarmPsiShift ∘ a4CliffordTwist ∘ torusThickMap`
values with `normalStripMap α ρ`. -/
private lemma extra05E_eq_normalStrip_v_of_psi_eq {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc 2}
    (hθ₁ : ‖θ₁‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hv10 : |v₁ 0| < 5 / 4) (hv11 : |v₁ 1| < 5 / 4)
    (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hv20 : |v₂ 0| < 5 / 4) (hv21 : |v₂ 1| < 5 / 4)
    (hEq : swarmPsiShift (a4CliffordTwist (torusThickMap θ₁ φ₁ (normalStripMap α ρ v₁))) =
           swarmPsiShift (a4CliffordTwist (torusThickMap θ₂ φ₂ (normalStripMap α ρ v₂)))) :
    θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
  obtain ⟨c10, c11⟩ := extra05E_normalStripMap_coords_lt2 hα hρ0 hρ hv10 hv11
  obtain ⟨c20, c21⟩ := extra05E_normalStripMap_coords_lt2 hα hρ0 hρ hv20 hv21
  obtain ⟨a1, b1, k1, d1⟩ := torusThickInv_leftInverse_open hθ₁ hφ₁ c10 c11
  obtain ⟨a2, b2, k2, d2⟩ := torusThickInv_leftInverse_open hθ₂ hφ₂ c20 c21
  have htw := swarmPsiShift_injOn (a4CliffordTwist_mem_dom d1) (a4CliffordTwist_mem_dom d2) hEq
  have htm := a4CliffordTwist_injOn d1 d2 htw
  have hθ_eq : θ₁ = θ₂ := by rw [← a1, ← a2, htm]
  have hφ_eq : φ₁ = φ₂ := by rw [← b1, ← b2, htm]
  have hns_eq : normalStripMap α ρ v₁ = normalStripMap α ρ v₂ := by rw [← k1, ← k2, htm]
  exact ⟨hθ_eq, hφ_eq, normalStripMap_injOn hα hρ0 hρ (hv11.le.trans (by norm_num))
    (hv21.le.trans (by norm_num)) hns_eq⟩

/-- **100% Disjointness from Own Stage-1 Parallel Torus `swarmParTorusMap sgnV1 α ρ`** (Case A & B). -/
lemma extra05E_shellTorusMapA_disj_parTorus (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    Disjoint (extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t sgn '' swarmFullThickTorus4D)
      (swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, ⟨θ₁, φ₁, w₁, hθ₁, hφ₁, hw₁, rfl⟩, rfl⟩ ⟨z₂, ⟨θ₂, φ₂, w₂, hθ₂, hφ₂, hw₂, rfl⟩, hEq⟩
  have hw10 : |w₁ 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₁ 0).trans hw₁).trans_lt (by norm_num)
  have hw11 : |w₁ 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₁ 1).trans hw₁).trans_lt (by norm_num)
  rw [extra05E_shellTorusMapA_on_thick sgnV1 hp sgn hθ₁ hφ₁ hw10 hw11] at hEq
  unfold swarmParTorusMap at hEq
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ₂ hφ₂ hw₂] at hEq
  set w1' := tgReflY2D (!sgn) w₁
  have hw10' : |w1' 0| < 5 / 4 := by
    have : w1' 0 = w₁ 0 := by cases sgn <;> simp [w1', tgReflY2D]
    rwa [this]
  have hrad := hp.rad_bounds hw10'
  set v₁ := swarmParFlipV1 sgnV1 ((1 + ε_s + ε_t * w1' 0) • rotAngle2D s_star φ₁)
  set v₂ := swarmParFlipV1 sgnV1 w₂
  have hv1_norm : ‖v₁‖ = 1 + ε_s + ε_t * w1' 0 := by
    dsimp [v₁]; rw [norm_swarmParFlipV1, norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]),
      norm_rotAngle2D, hφ₁, mul_one]
  have hv2_le : ‖v₂‖ ≤ 1 := by dsimp [v₂]; rw [norm_swarmParFlipV1]; exact hw₂
  have hv10 : |v₁ 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans_eq hv1_norm).trans_lt (by linarith [hrad.2.2])
  have hv11 : |v₁ 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans_eq hv1_norm).trans_lt (by linarith [hrad.2.2])
  have hv20 : |v₂ 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 0).trans hv2_le).trans_lt (by norm_num)
  have hv21 : |v₂ 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 1).trans hv2_le).trans_lt (by norm_num)
  have hveq := (extra05E_eq_normalStrip_v_of_psi_eq hp.hα16 hp.hρ0 hp.hρ32
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_neg, hθ₁]) hv10 hv11
    (by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ₂])
    (by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ₂]) hv20 hv21 hEq.symm).2.2
  rw [hveq] at hv1_norm
  linarith [hrad.1]

lemma extra05E_shellTorusMapB_disj_parTorus (sgnV1 : Bool) {α ρ τ_p s_star ε_s ε_t : ℝ}
    (hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t) (sgn : Bool) :
    Disjoint (extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t sgn '' swarmFullThickTorus4D)
      (swarmParTorusMap sgnV1 α ρ '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, ⟨θ₁, φ₁, w₁, hθ₁, hφ₁, hw₁, rfl⟩, rfl⟩ ⟨z₂, ⟨θ₂, φ₂, w₂, hθ₂, hφ₂, hw₂, rfl⟩, hEq⟩
  have hw10 : |w₁ 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₁ 0).trans hw₁).trans_lt (by norm_num)
  have hw11 : |w₁ 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₁ 1).trans hw₁).trans_lt (by norm_num)
  rw [extra05E_shellTorusMapB_on_thick sgnV1 hp sgn hθ₁ hφ₁ hw10 hw11] at hEq
  unfold swarmParTorusMap at hEq
  rw [swarmParStrip4D_on_thick sgnV1 α ρ hθ₂ hφ₂ hw₂] at hEq
  set w1' := tgReflY2D (!sgn) w₁
  have hw10' : |w1' 0| < 5 / 4 := by
    have : w1' 0 = w₁ 0 := by cases sgn <;> simp [w1', tgReflY2D]
    rwa [this]
  have hrad := hp.rad_bounds hw10'
  set v₁ := swarmParFlipV1 sgnV1 (-(1 + ε_s + ε_t * w1' 0) • rotAngle2D s_star φ₁)
  set v₂ := swarmParFlipV1 sgnV1 w₂
  have hv1_norm : ‖v₁‖ = 1 + ε_s + ε_t * w1' 0 := by
    dsimp [v₁]; rw [norm_swarmParFlipV1, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφ₁, mul_one]
  have hv2_le : ‖v₂‖ ≤ 1 := by dsimp [v₂]; rw [norm_swarmParFlipV1]; exact hw₂
  have hv10 : |v₁ 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans_eq hv1_norm).trans_lt (by linarith [hrad.2.2])
  have hv11 : |v₁ 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans_eq hv1_norm).trans_lt (by linarith [hrad.2.2])
  have hv20 : |v₂ 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 0).trans hv2_le).trans_lt (by norm_num)
  have hv21 : |v₂ 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 1).trans hv2_le).trans_lt (by norm_num)
  have hveq := (extra05E_eq_normalStrip_v_of_psi_eq hp.hα16 hp.hρ0 hp.hρ32
    (by rw [norm_neg, hθ₁]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv10 hv11
    (by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ₂])
    (by rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ₂]) hv20 hv21 hEq.symm).2.2
  rw [hveq] at hv1_norm
  linarith [hrad.1]

/-- **Universal Shell-vs-Shell Disjointness by Shell Radius `ε_s`** (covers A/A, A/B, B/A, AND B/B!):
Whenever `|ε_{s1} - ε_{s2}| > ε_{t1} + ε_{t2}`, ANY two shells around the same torus `(α, ρ)` are
100% disjoint regardless of whether they are Case A or Case B! -/
lemma extra05E_shellTorusMap_disj_of_eps_sep (sgnV1 : Bool) {α ρ : ℝ}
    {τ₁ s₁ εs₁ εt₁ τ₂ s₂ εs₂ εt₂ : ℝ}
    (hp₁ : Extra05EShellParams α ρ τ₁ s₁ εs₁ εt₁)
    (hp₂ : Extra05EShellParams α ρ τ₂ s₂ εs₂ εt₂)
    (hsep : εt₁ + εt₂ < |εs₁ - εs₂|) (isB₁ isB₂ sgn₁ sgn₂ : Bool) :
    Disjoint
      ((if isB₁ then extra05E_shellTorusMapB sgnV1 α ρ τ₁ s₁ εs₁ εt₁ sgn₁
        else extra05E_shellTorusMapA sgnV1 α ρ τ₁ s₁ εs₁ εt₁ sgn₁) '' swarmFullThickTorus4D)
      ((if isB₂ then extra05E_shellTorusMapB sgnV1 α ρ τ₂ s₂ εs₂ εt₂ sgn₂
        else extra05E_shellTorusMapA sgnV1 α ρ τ₂ s₂ εs₂ εt₂ sgn₂) '' swarmFullThickTorus4D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, ⟨θ₁, φ₁, w₁, hθ₁, hφ₁, hw₁, rfl⟩, rfl⟩ ⟨z₂, ⟨θ₂, φ₂, w₂, hθ₂, hφ₂, hw₂, rfl⟩, hEq⟩
  have hw10 : |w₁ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₁ 0).trans hw₁
  have hw11 : |w₁ 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₁ 1).trans hw₁
  have hw20 : |w₂ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₂ 0).trans hw₂
  have hw21 : |w₂ 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₂ 1).trans hw₂
  have hget : ∀ (isB sgn : Bool) {τ s εs εt : ℝ} (hp : Extra05EShellParams α ρ τ s εs εt)
      {θ φ w : Euc 2}, ‖θ‖ = 1 → ‖φ‖ = 1 → |w 0| ≤ 1 → |w 1| ≤ 1 →
      ∃ θ_T φ_T v_T : Euc 2, ‖θ_T‖ = 1 ∧ ‖φ_T‖ = 1 ∧ |v_T 0| < 5 / 4 ∧ |v_T 1| < 5 / 4 ∧
        |‖v_T‖ - (1 + εs)| ≤ εt ∧
        (if isB then extra05E_shellTorusMapB sgnV1 α ρ τ s εs εt sgn
         else extra05E_shellTorusMapA sgnV1 α ρ τ s εs εt sgn) (torusThickMap θ φ w) =
          swarmPsiShift (a4CliffordTwist (torusThickMap θ_T φ_T (normalStripMap α ρ v_T))) := by
    intro isB sgn τ s εs εt hp θ φ w hθ hφ hw0 hw1
    have hw0' : |(tgReflY2D (!sgn) w) 0| ≤ 1 := by
      have : (tgReflY2D (!sgn) w) 0 = w 0 := by cases sgn <;> simp [tgReflY2D]
      rwa [this]
    have hrad := hp.rad_bounds (hw0'.trans_lt (by norm_num))
    cases isB
    · set vA : Euc 2 := swarmParFlipV1 sgnV1 ((1 + εs + εt * (tgReflY2D (!sgn) w) 0) • rotAngle2D s φ)
      have hn : ‖vA‖ = 1 + εs + εt * (tgReflY2D (!sgn) w) 0 := by
        dsimp [vA]; rw [norm_swarmParFlipV1, norm_smul, Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφ, mul_one]
      refine ⟨rotAngle2D (τ + εt * (tgReflY2D (!sgn) w) 1) torusAntiE0, -θ, vA,
        by rw [norm_rotAngle2D, norm_torusAntiE0], by rw [norm_neg, hθ], ?_, ?_, ?_, ?_⟩
      · have h := PiLp.norm_apply_le vA (0 : Fin 2); rw [Real.norm_eq_abs, hn] at h; linarith [hrad.2.2]
      · have h := PiLp.norm_apply_le vA (1 : Fin 2); rw [Real.norm_eq_abs, hn] at h; linarith [hrad.2.2]
      · rw [hn]
        have : 1 + εs + εt * (tgReflY2D (!sgn) w) 0 - (1 + εs) = εt * (tgReflY2D (!sgn) w) 0 := by ring
        rw [this, abs_mul, abs_of_pos hp.hεt0]; nlinarith [hp.hεt0]
      · exact extra05E_shellTorusMapA_on_thick sgnV1 hp sgn hθ hφ
          (hw0.trans_lt (by norm_num)) (hw1.trans_lt (by norm_num))
    · set vB : Euc 2 := swarmParFlipV1 sgnV1 (-(1 + εs + εt * (tgReflY2D (!sgn) w) 0) • rotAngle2D s φ)
      have hn : ‖vB‖ = 1 + εs + εt * (tgReflY2D (!sgn) w) 0 := by
        dsimp [vB]; rw [norm_swarmParFlipV1, neg_smul, norm_neg, norm_smul,
          Real.norm_of_nonneg (by linarith [hrad.1]), norm_rotAngle2D, hφ, mul_one]
      refine ⟨-θ, rotAngle2D (τ + εt * (tgReflY2D (!sgn) w) 1) torusAntiE0, vB,
        by rw [norm_neg, hθ], by rw [norm_rotAngle2D, norm_torusAntiE0], ?_, ?_, ?_, ?_⟩
      · have h := PiLp.norm_apply_le vB (0 : Fin 2); rw [Real.norm_eq_abs, hn] at h; linarith [hrad.2.2]
      · have h := PiLp.norm_apply_le vB (1 : Fin 2); rw [Real.norm_eq_abs, hn] at h; linarith [hrad.2.2]
      · rw [hn]
        have : 1 + εs + εt * (tgReflY2D (!sgn) w) 0 - (1 + εs) = εt * (tgReflY2D (!sgn) w) 0 := by ring
        rw [this, abs_mul, abs_of_pos hp.hεt0]; nlinarith [hp.hεt0]
      · exact extra05E_shellTorusMapB_on_thick sgnV1 hp sgn hθ hφ
          (hw0.trans_lt (by norm_num)) (hw1.trans_lt (by norm_num))
  obtain ⟨θT₁, φT₁, vT₁, hθT₁, hφT₁, hv10, hv11, hbd₁, heq₁⟩ := hget isB₁ sgn₁ hp₁ hθ₁ hφ₁ hw10 hw11
  obtain ⟨θT₂, φT₂, vT₂, hθT₂, hφT₂, hv20, hv21, hbd₂, heq₂⟩ := hget isB₂ sgn₂ hp₂ hθ₂ hφ₂ hw20 hw21
  rw [heq₁, heq₂] at hEq
  have hveq := (extra05E_eq_normalStrip_v_of_psi_eq hp₁.hα16 hp₁.hρ0 hp₁.hρ32
    hθT₁ hφT₁ hv10 hv11 hθT₂ hφT₂ hv20 hv21 hEq.symm).2.2
  rw [hveq] at hbd₁
  have h1 := abs_le.mp hbd₁
  have h2 := abs_le.mp hbd₂
  rcases le_or_gt εs₁ εs₂ with hle | hgt
  · rw [abs_of_nonpos (by linarith)] at hsep; linarith
  · rw [abs_of_pos (by linarith)] at hsep; linarith

end ShellTorusMaps

/-! ## Section 3: Closed-Form `normalStripMap` Inversion & Exact Puncture-Hit Solving on `C_y` -/

section ExactPunctureHit

/-- Closed-form right-inverse of `normalStripMap α ρ` on `{V : Euc 2 | |(arcsin (V 1) - α) / ρ| ≤ 1/2}`! -/
def extra05E_normalStripInv (α ρ : ℝ) (V : Euc 2) : Euc 2 :=
  let β := Real.arcsin (V 1)
  let t := (β - α) / ρ
  WithLp.toLp 2 ![V 0 * Real.cos t / Real.cos β, Real.sin t]

lemma extra05E_normalStripMap_inv_right {α ρ : ℝ} (hρ0 : 0 < ρ) {V : Euc 2}
    (hV1 : |V 1| ≤ 1 / 2) (ht : |(Real.arcsin (V 1) - α) / ρ| ≤ 1 / 2) :
    normalStripMap α ρ (extra05E_normalStripInv α ρ V) = V := by
  set β := Real.arcsin (V 1)
  set t := (β - α) / ρ
  have hV1_Icc : V 1 ∈ Set.Icc (-1 : ℝ) 1 := by
    have := abs_le.mp hV1; constructor <;> linarith
  have hsin_β : Real.sin β = V 1 := Real.sin_arcsin hV1_Icc.1 hV1_Icc.2
  have hβ_lt : |β| < Real.pi / 2 := by
    have h1 : β < Real.pi / 2 := by
      rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin hV1_Icc.1 (by linarith [hV1_Icc.2, (abs_le.mp hV1).2]) le_rfl
    have h2 : -(Real.pi / 2) < β := by
      rw [← Real.arcsin_neg_one]; exact Real.arcsin_lt_arcsin le_rfl (by linarith [hV1_Icc.1, (abs_le.mp hV1).1]) hV1_Icc.2
    exact abs_lt.mpr ⟨h2, h1⟩
  have hcos_β_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo (abs_lt.mp hβ_lt)
  have ht_Icc : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := abs_le.mp ht; have hpi := Real.two_le_pi; constructor <;> linarith
  have hcos_t_pos : 0 < Real.cos t :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_le.mp ht).1],
      by linarith [Real.two_le_pi, (abs_le.mp ht).2]⟩
  have hsin_t_le : |Real.sin t| ≤ 1 / 2 := (Real.abs_sin_le_abs).trans ht
  have hsa : stripAngle (Real.sin t) = t := by
    rw [stripAngle_eq_arcsin hsin_t_le, Real.arcsin_sin ht_Icc.1 ht_Icc.2]
  have hsd : stripDeriv (Real.sin t) = (Real.cos t)⁻¹ := by
    rw [stripDeriv_eq_arcsin_deriv hsin_t_le]
    have h1 : 1 - (Real.sin t) ^ 2 = (Real.cos t) ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
    rw [h1, Real.sqrt_sq hcos_t_pos.le]
  have harg : α + ρ * t = β := by dsimp [t]; field_simp [hρ0.ne']; ring
  ext i; fin_cases i
  · simp only [normalStripMap, extra05E_normalStripInv, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (V 0 * Real.cos t / Real.cos β) * Real.cos (α + ρ * stripAngle (Real.sin t)) *
      stripDeriv (Real.sin t) = V 0
    rw [hsa, harg, hsd]
    field_simp [hcos_β_pos.ne', hcos_t_pos.ne']
  · simp only [normalStripMap, extra05E_normalStripInv, WithLp.ofLp_toLp,
      Matrix.cons_val_one]
    change Real.sin (α + ρ * stripAngle (Real.sin t)) = V 1
    rw [hsa, harg, hsin_β]

/-- Exact norm-gt-1 lemma: if `‖V‖ > 1` then its preimage `extra05E_normalStripInv α ρ V` has `‖v‖ > 1`! -/
lemma extra05E_normalStripInv_norm_gt_one {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) {V : Euc 2}
    (hV1 : |V 1| ≤ 1 / 2) (ht : |(Real.arcsin (V 1) - α) / ρ| ≤ 1 / 2) (hVn : 1 < ‖V‖) :
    1 < ‖extra05E_normalStripInv α ρ V‖ := by
  by_contra hle
  have h1 := normalStripMap_maps_closedD2 hα hρ0 hρ (not_lt.mp hle)
  rw [extra05E_normalStripMap_inv_right hρ0 hV1 ht] at h1
  linarith

/-- Continuity of `extra05E_normalStripInv α ρ` on `{V : Euc 2 | |V 1| < 1 / 2}`. -/
private lemma continuousOn_extra05E_normalStripInv (α ρ : ℝ) :
    ContinuousOn (extra05E_normalStripInv α ρ) {V : Euc 2 | |V 1| < 1 / 2} := by
  unfold extra05E_normalStripInv
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
  have hV0 : ContinuousOn (fun V : Euc 2 => V 0) {V : Euc 2 | |V 1| < 1 / 2} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn
  have hV1 : ContinuousOn (fun V : Euc 2 => V 1) {V : Euc 2 | |V 1| < 1 / 2} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn
  have hβ : ContinuousOn (fun V : Euc 2 => Real.arcsin (V 1)) {V : Euc 2 | |V 1| < 1 / 2} :=
    Real.continuous_arcsin.comp_continuousOn hV1
  have ht : ContinuousOn (fun V : Euc 2 => (Real.arcsin (V 1) - α) / ρ) {V : Euc 2 | |V 1| < 1 / 2} :=
    (hβ.sub continuousOn_const).div_const ρ
  fin_cases i
  · refine (hV0.mul (Real.continuous_cos.comp_continuousOn ht)).div
      (Real.continuous_cos.comp_continuousOn hβ) fun V hV => ?_
    have hV1_lt : |V 1| < 1 / 2 := hV
    have hV1_Icc : V 1 ∈ Set.Icc (-1 : ℝ) 1 := by have := abs_lt.mp hV1_lt; constructor <;> linarith
    have h1 : Real.arcsin (V 1) < Real.pi / 2 := by
      rw [← Real.arcsin_one]; exact Real.arcsin_lt_arcsin hV1_Icc.1 (by linarith [(abs_lt.mp hV1_lt).2]) le_rfl
    have h2 : -(Real.pi / 2) < Real.arcsin (V 1) := by
      rw [← Real.arcsin_neg_one]; exact Real.arcsin_lt_arcsin le_rfl (by linarith [(abs_lt.mp hV1_lt).1]) hV1_Icc.2
    exact (Real.cos_pos_of_mem_Ioo ⟨h2, h1⟩).ne'
  · exact Real.continuous_sin.comp_continuousOn ht

/-- Exact identity matching `spOutA_ext ε_A` on `[31/32, 1]` with `swarmPsiShift ∘ a4CliffordTwist ∘ torusThickMap`! -/
lemma extra05E_spOutA_eq_clifford_on_outer {ε_A r α τ_p : ℝ}
    (hε0 : 0 < ε_A) (hε1 : ε_A ≤ 1 / 128)
    (hr_lo : 31 / 32 ≤ r) (hr_hi : r ≤ 1) (_hα : |α| ≤ 1 / 16) :
    let u : Euc 2 := r • rotAngle2D τ_p torusAntiE0
    let w : Euc 2 := WithLp.toLp 2 ![0, 8 * α]
    let lam_r : ℝ := 32 * Real.sqrt 2 * spOutA_rhoEff ε_A r
    let V : Euc 2 := WithLp.toLp 2 ![lam_r * Real.cos α, lam_r * Real.sin α]
    spOutA_ext ε_A (euc2ProdToEuc4 (u, w)) =
      swarmPsiShift (a4CliffordTwist (torusThickMap (rotAngle2D τ_p torusAntiE0) torusAntiE0 V)) := by
  intro u w lam_r V
  have hr_pos : 0 < r := by linarith
  have hu_norm : ‖u‖ = r := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hρb := spOutA_rhoEff_bounds hε0 hr_hi
  have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := spOutA_sqrt2_bounds.1
  have hsq2_hi : Real.sqrt 2 < 2 := spOutA_sqrt2_bounds.2
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlam_ge : 1 ≤ lam_r := by dsimp [lam_r]; nlinarith [hρb.1]
  have hlam_le : lam_r ≤ 3 / 2 := by dsimp [lam_r]; nlinarith [hρb.2, hε1]
  have hV0_lt : |V 0| < 2 := by
    change |lam_r * Real.cos α| < 2; rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [Real.abs_cos_le_one α]
  have hV1_lt : |V 1| < 2 := by
    change |lam_r * Real.sin α| < 2; rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith [Real.abs_sin_le_one α]
  -- Compute `spOutA_R1` and `spOutA_R2` at `r ≥ 31/32`:
  have hV0_eq : V 0 = lam_r * Real.cos α := rfl
  have hV1_eq : V 1 = lam_r * Real.sin α := rfl
  have hR1_eq : spOutA_R1 ε_A r α = 1 + (V 0 + V 1) / 64 := by
    unfold spOutA_R1
    rw [spOutA_tau1_one (by linarith), spOutA_s2_eq_one (by linarith), spOutA_theta_eq_pi4 hr_lo]
    rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, hV0_eq, hV1_eq]
    dsimp [lam_r]; ring_nf
  have hR2_eq : spOutA_R2 ε_A r α = 1 + (V 0 - V 1) / 64 := by
    unfold spOutA_R2
    rw [spOutA_theta_eq_pi4 hr_lo, Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four, hV0_eq, hV1_eq]
    dsimp [lam_r]; ring_nf
  have hR1Hat_eq : spOutA_R1Hat ε_A r α = spOutA_R1 ε_A r α / r := by
    unfold spOutA_R1Hat; simp only [show ¬ (r ≤ 1 / 2) by linarith, ↓reduceIte]
  -- Compute LHS `spOutA_ext`:
  have hneg_u : 1 / 2 ≤ ‖-u‖ ^ 2 := by rw [norm_neg, hu_norm]; nlinarith
  have hshift_u : swarmDiskShift2D (-u) = r • swarmAngleShift2D (-rotAngle2D τ_p torusAntiE0) := by
    rw [swarmDiskShift2D_eq_angleShift hneg_u]
    dsimp [u]; rw [← smul_neg, swarmAngleShift2D_smul_pos hr_pos]
  have hbase_shift : rotAngle2D (swarmShiftAngle 0) torusBaseE0 = swarmAngleShift2D torusBaseE0 := by
    rw [← swarmAngleShift2D_rotBase 0, rotAngle2D_zero]
  have hLHS : spOutA_ext ε_A (euc2ProdToEuc4 (u, w)) =
      euc2ProdToEuc4
        ((1 + (V 0 + V 1) / 64) • swarmAngleShift2D (-rotAngle2D τ_p torusAntiE0),
         (1 + (V 0 - V 1) / 64) • swarmAngleShift2D torusBaseE0) := by
    unfold spOutA_ext
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, hu_norm, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_div, show 8 * α / 8 = α by ring, hR1Hat_eq, hR1_eq, hR2_eq, hshift_u]
    apply congrArg euc2ProdToEuc4
    apply Prod.ext
    · rw [smul_smul, div_mul_cancel₀ _ hr_pos.ne']
    · rw [hbase_shift]
  -- Compute RHS `swarmPsiShift (a4CliffordTwist (torusThickMap ...))`:
  have hc1_pos : 0 < 1 + (1 / 4 : ℝ) * V 0 := by linarith [(abs_lt.mp hV0_lt).1]
  have hc2_pos : 0 < 1 + (1 / 4 : ℝ) * V 1 := by linarith [(abs_lt.mp hV1_lt).1]
  have htm_fst : ‖euc4FstCLM (torusThickMap (rotAngle2D τ_p torusAntiE0) torusAntiE0 V)‖ = 1 + (1 / 4 : ℝ) * V 0 := by
    simp only [torusThickMap, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusAntiE0, mul_one,
      Real.norm_of_nonneg hc1_pos.le]
  have htm_snd : ‖euc4SndCLM (torusThickMap (rotAngle2D τ_p torusAntiE0) torusAntiE0 V)‖ = 1 + (1 / 4 : ℝ) * V 1 := by
    simp only [torusThickMap, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusAntiE0, mul_one,
      Real.norm_of_nonneg hc2_pos.le]
  have hR1_pos : 0 < 1 + (V 0 + V 1) / 64 := by linarith [(abs_lt.mp hV0_lt).1, (abs_lt.mp hV1_lt).1]
  have hR2_pos : 0 < 1 + (V 0 - V 1) / 64 := by linarith [(abs_lt.mp hV0_lt).1, (abs_lt.mp hV1_lt).2]
  have hneg_anti : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  rw [hLHS]
  unfold swarmPsiShift a4CliffordTwist a4CliffordTwistR1 a4CliffordTwistR2
  rw [htm_fst, htm_snd]
  have hfst_simp : -((1 + 1 / 16 * (1 + 1 / 4 * V 0 - 1 + (1 + 1 / 4 * V 1 - 1))) / (1 + 1 / 4 * V 0)) •
      euc4FstCLM (torusThickMap (rotAngle2D τ_p torusAntiE0) torusAntiE0 V) =
      (1 + (V 0 + V 1) / 64) • (-rotAngle2D τ_p torusAntiE0) := by
    simp only [torusThickMap, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_neg]
    rw [← neg_smul]; congr 1; rw [neg_mul, div_mul_cancel₀ _ hc1_pos.ne']; ring
  have hsnd_simp : -((1 + 1 / 16 * (1 + 1 / 4 * V 0 - 1 - (1 + 1 / 4 * V 1 - 1))) / (1 + 1 / 4 * V 1)) •
      euc4SndCLM (torusThickMap (rotAngle2D τ_p torusAntiE0) torusAntiE0 V) =
      (1 + (V 0 - V 1) / 64) • torusBaseE0 := by
    simp only [torusThickMap, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [← hneg_anti, smul_neg, ← neg_smul]; congr 1; rw [neg_mul, div_mul_cancel₀ _ hc2_pos.ne']; ring
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4] at hfst_simp hsnd_simp ⊢
  rw [hfst_simp, hsnd_simp, swarmAngleShift2D_smul_pos hR1_pos, swarmAngleShift2D_smul_pos hR2_pos]

/-- Exact identity matching `swarmMeridianBExt` on `[31/32, 1]` with `swarmPsiShift ∘ a4CliffordTwist ∘ torusThickMap`! -/
lemma extra05E_meridianB_eq_clifford_on_outer {r α τ_p : ℝ}
    (hr_lo : 31 / 32 ≤ r) (hr_hi : r ≤ 1) (hα : |α| ≤ 1 / 16) :
    let u : Euc 2 := r • rotAngle2D τ_p torusAntiE0
    let w : Euc 2 := WithLp.toLp 2 ![0, -(8 * α)]
    let Δ_B : ℝ := 32 * (1 - r) * (1 - (Real.cos α + Real.sin α) / 64)
    let V : Euc 2 := WithLp.toLp 2 ![-Real.cos α - Δ_B, Real.sin α + Δ_B]
    swarmMeridianBExt (euc2ProdToEuc4 (u, w)) =
      swarmPsiShift (a4CliffordTwist (torusThickMap torusAntiE0 (rotAngle2D τ_p torusAntiE0) V)) := by
  intro u w Δ_B V
  have hr_pos : 0 < r := by linarith
  have hu_norm : ‖u‖ = r := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  have hcos_lo : (1 / 2 : ℝ) ≤ Real.cos α := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := α)
    have h2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    linarith
  have hsin : |Real.sin α| ≤ 1 / 16 := (Real.abs_sin_le_abs).trans hα
  have hΔ_nn : 0 ≤ Δ_B := by dsimp [Δ_B]; nlinarith [(abs_le.mp hsin).2]
  have hΔ_lt : Δ_B < 1 := by
    dsimp [Δ_B]
    have hfac : 1 - (Real.cos α + Real.sin α) / 64 < 1 := by linarith [(abs_le.mp hsin).1]
    have h32 : 32 * (1 - r) ≤ 1 := by linarith
    have h32_nn : 0 ≤ 32 * (1 - r) := by linarith
    have hfac_nn : 0 < 1 - (Real.cos α + Real.sin α) / 64 := by linarith [(abs_le.mp hsin).2]
    nlinarith
  have hV0_lt : |V 0| < 2 := by
    change |-Real.cos α - Δ_B| < 2
    rw [abs_lt]; constructor <;> linarith
  have hV1_lt : |V 1| < 2 := by
    change |Real.sin α + Δ_B| < 2
    rw [abs_lt]; constructor <;> linarith [(abs_le.mp hsin).1, (abs_le.mp hsin).2]
  have hneg_u : 1 / 2 ≤ ‖-u‖ ^ 2 := by rw [norm_neg, hu_norm]; nlinarith
  have hshift_u : swarmDiskShift2D (-u) = r • swarmAngleShift2D (-rotAngle2D τ_p torusAntiE0) := by
    rw [swarmDiskShift2D_eq_angleShift hneg_u]
    dsimp [u]; rw [← smul_neg, swarmAngleShift2D_smul_pos hr_pos]
  have hV0_eq : V 0 = -Real.cos α - Δ_B := rfl
  have hV1_eq : V 1 = Real.sin α + Δ_B := rfl
  have hR1_eq : 1 - (Real.cos (-α) + Real.sin (-α)) / 64 = 1 + (V 0 + V 1) / 64 := by
    rw [Real.cos_neg, Real.sin_neg, hV0_eq, hV1_eq]; ring
  have hR2_eq : (1 - (Real.cos (-α) - Real.sin (-α)) / 64) * r = 1 + (V 0 - V 1) / 64 := by
    rw [Real.cos_neg, Real.sin_neg, hV0_eq, hV1_eq]; dsimp [Δ_B]; ring
  have hbase_shift : rotAngle2D (swarmShiftAngle 0) torusBaseE0 = swarmAngleShift2D torusBaseE0 := by
    rw [← swarmAngleShift2D_rotBase 0, rotAngle2D_zero]
  have hLHS : swarmMeridianBExt (euc2ProdToEuc4 (u, w)) =
      euc2ProdToEuc4
        ((1 + (V 0 + V 1) / 64) • swarmAngleShift2D torusBaseE0,
         (1 + (V 0 - V 1) / 64) • swarmAngleShift2D (-rotAngle2D τ_p torusAntiE0)) := by
    unfold swarmMeridianBExt
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, w, Matrix.cons_val_zero, Matrix.cons_val_one, zero_div,
      show -(8 * α) / 8 = -α by ring, hR1_eq, hshift_u]
    apply congrArg euc2ProdToEuc4
    apply Prod.ext
    · rw [hbase_shift]
    · rw [smul_smul, hR2_eq]
  have hc1_pos : 0 < 1 + (1 / 4 : ℝ) * V 0 := by linarith [(abs_lt.mp hV0_lt).1]
  have hc2_pos : 0 < 1 + (1 / 4 : ℝ) * V 1 := by linarith [(abs_lt.mp hV1_lt).1]
  have htm_fst : ‖euc4FstCLM (torusThickMap torusAntiE0 (rotAngle2D τ_p torusAntiE0) V)‖ = 1 + (1 / 4 : ℝ) * V 0 := by
    simp only [torusThickMap, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_torusAntiE0, mul_one,
      Real.norm_of_nonneg hc1_pos.le]
  have htm_snd : ‖euc4SndCLM (torusThickMap torusAntiE0 (rotAngle2D τ_p torusAntiE0) V)‖ = 1 + (1 / 4 : ℝ) * V 1 := by
    simp only [torusThickMap, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, norm_rotAngle2D, norm_torusAntiE0, mul_one,
      Real.norm_of_nonneg hc2_pos.le]
  have hR1_pos : 0 < 1 + (V 0 + V 1) / 64 := by linarith [(abs_lt.mp hV0_lt).1, (abs_lt.mp hV1_lt).1]
  have hR2_pos : 0 < 1 + (V 0 - V 1) / 64 := by linarith [(abs_lt.mp hV0_lt).1, (abs_lt.mp hV1_lt).2]
  have hneg_anti : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  rw [hLHS]
  unfold swarmPsiShift a4CliffordTwist a4CliffordTwistR1 a4CliffordTwistR2
  rw [htm_fst, htm_snd]
  have hfst_simp : -((1 + 1 / 16 * (1 + 1 / 4 * V 0 - 1 + (1 + 1 / 4 * V 1 - 1))) / (1 + 1 / 4 * V 0)) •
      euc4FstCLM (torusThickMap torusAntiE0 (rotAngle2D τ_p torusAntiE0) V) =
      (1 + (V 0 + V 1) / 64) • torusBaseE0 := by
    simp only [torusThickMap, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [← hneg_anti, smul_neg, ← neg_smul]; congr 1; rw [neg_mul, div_mul_cancel₀ _ hc1_pos.ne']; ring
  have hsnd_simp : -((1 + 1 / 16 * (1 + 1 / 4 * V 0 - 1 - (1 + 1 / 4 * V 1 - 1))) / (1 + 1 / 4 * V 1)) •
      euc4SndCLM (torusThickMap torusAntiE0 (rotAngle2D τ_p torusAntiE0) V) =
      (1 + (V 0 - V 1) / 64) • (-rotAngle2D τ_p torusAntiE0) := by
    simp only [torusThickMap, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, smul_neg]
    rw [← neg_smul]; congr 1; rw [neg_mul, div_mul_cancel₀ _ hc2_pos.ne']; ring
  simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    euc4ToEuc2Prod_euc2ProdToEuc4] at hfst_simp hsnd_simp ⊢
  rw [hfst_simp, hsnd_simp, swarmAngleShift2D_smul_pos hR1_pos, swarmAngleShift2D_smul_pos hR2_pos]

/-- **Exact Puncture-Hit Existence for Case A (`extra05E_exists_shellHitA`)**:
For ANY target upper shell radius `ε_hi > 0` and lower radius `r_lo ∈ [31/32, 1)`, produces
`r_hit ∈ (r_lo, 1)`, `ε_s ∈ (0, ε_hi)`, and `s_star` (`|s_star| ≤ 1/64`) such that for EVERY
`0 < ε_t ≤ ε_s / 4`, `extra05E_shellTorusMapA ... false (torusChordMap 0)` hits
`spOutA_ext ε_A (euc2ProdToEuc4 (r_hit • rotAngle2D τ_p (-e₀), (0, 8*α)))` ON THE EXACT NOSE! -/
theorem extra05E_exists_shellHitA (sgnV1 : Bool) {α ρ ε_A τ_p r_lo ε_hi : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hεA0 : 0 < ε_A) (hεA1 : ε_A ≤ 1 / 128)
    (hτ_lo : 1 / 64 ≤ τ_p) (hτ_hi : τ_p ≤ 1 / 32)
    (hrlo : 31 / 32 ≤ r_lo) (hrlo1 : r_lo < 1) (hεhi : 0 < ε_hi) :
    ∃ (r_hit ε_s s_star : ℝ),
      r_lo < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_hi ∧ ε_s ≤ α / 16 ∧ ε_s ≤ 1 / 64 ∧
      |s_star| ≤ 1 / 64 ∧
      ∀ ε_t : ℝ, 0 < ε_t → ε_t ≤ ε_s / 4 →
        extra05E_shellTorusMapA sgnV1 α ρ τ_p s_star ε_s ε_t false (torusChordMap 0) =
          spOutA_ext ε_A (euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, WithLp.toLp 2 ![0, 8 * α])) := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  let lamf : ℝ → ℝ := fun r => 32 * Real.sqrt 2 * spOutA_rhoEff ε_A r
  let Vf : ℝ → Euc 2 := fun r => WithLp.toLp 2 ![lamf r * Real.cos α, lamf r * Real.sin α]
  let vf : ℝ → Euc 2 := fun r => swarmParFlipV1 sgnV1 (extra05E_normalStripInv α ρ (Vf r))
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlam1 : lamf 1 = 1 := by dsimp [lamf]; rw [spOutA_rhoEff_at_one]; nlinarith
  have hV1_at1 : Vf 1 = WithLp.toLp 2 ![Real.cos α, Real.sin α] := by
    dsimp [Vf]; rw [hlam1]; simp
  have hv_at1 : vf 1 = torusBaseE0 := by
    have hα_Icc : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have := Real.two_le_pi; constructor <;> linarith
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hinv1 : extra05E_normalStripInv α ρ (Vf 1) = torusBaseE0 := by
      rw [hV1_at1]; unfold extra05E_normalStripInv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.arcsin_sin hα_Icc.1 hα_Icc.2,
        sub_self, zero_div, Real.cos_zero, Real.sin_zero, mul_one, div_self hcos_pos.ne']
      rfl
    dsimp [vf]; rw [hinv1]
    have h0 := swarmParFlipV1_rotBaseE0 sgnV1 0
    cases sgnV1 <;> simpa [rotAngle2D_zero] using h0
  have hlam_cont : Continuous lamf := by
    dsimp [lamf]; unfold spOutA_rhoEff
    have h1 : Continuous (fun r : ℝ => Real.smoothTransition ((r - 25 / 32) / (1 / 32))) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous.comp ((continuous_id.sub continuous_const).div_const _)
    have h2 : Continuous (fun r : ℝ => expNegInvGlue (r - 55 / 64) / expNegInvGlue (9 / 64)) :=
      ((expNegInvGlue.contDiff (n := ⊤)).continuous.comp (continuous_id.sub continuous_const)).div_const _
    exact continuous_const.mul ((continuous_const.add (continuous_const.mul h1)).sub (continuous_const.mul h2))
  have hVf_cont : Continuous Vf := by
    dsimp [Vf]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hlam_cont.mul continuous_const
    · exact hlam_cont.mul continuous_const
  have hVf1_at1 : |(Vf 1) 1| < 1 / 2 := by
    rw [hV1_at1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (Real.abs_sin_le_abs).trans_lt (by linarith [hα16])
  have hvf_contAt1 : ContinuousAt vf 1 := by
    have hopen : IsOpen {V : Euc 2 | |V 1| < 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const
    exact (extra05E_contDiff_swarmParFlipV1 sgnV1).continuous.continuousAt.comp
      ((continuousOn_extra05E_normalStripInv α ρ).continuousAt (hopen.mem_nhds hVf1_at1) |>.comp hVf_cont.continuousAt)
  -- At `r = 1`: `‖vf 1‖ = 1`, `(vf 1) 0 = 1 > 0`, `|(vf 1) 1| = 0`, `|(arcsin ((Vf 1) 1) - α)/ρ| = 0`.
  -- By continuity at `1`, choose `r_hit ∈ (r_lo, 1)` close enough to `1`!
  set ε_cap : ℝ := min (min ε_hi (α / 16)) (1 / 64)
  have hεcap_pos : 0 < ε_cap := lt_min (lt_min hεhi (by positivity)) (by norm_num)
  have hα_Icc : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := Real.two_le_pi; constructor <;> linarith
  have hev1 : ∀ᶠ r in 𝓝 (1 : ℝ), |(Vf r) 1| < 1 / 2 := by
    have hcont : ContinuousAt (fun r => |(Vf r) 1|) 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hVf_cont).abs.continuousAt
    exact hcont.eventually (Iio_mem_nhds hVf1_at1)
  have hev2 : ∀ᶠ r in 𝓝 (1 : ℝ), |(Real.arcsin ((Vf r) 1) - α) / ρ| < 1 / 2 := by
    have hcont : ContinuousAt (fun r => |(Real.arcsin ((Vf r) 1) - α) / ρ|) 1 :=
      (((Real.continuous_arcsin.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hVf_cont)).sub
        continuous_const).div_const ρ).abs.continuousAt
    have hval : |(Real.arcsin ((Vf 1) 1) - α) / ρ| = 0 := by
      rw [hV1_at1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.arcsin_sin hα_Icc.1 hα_Icc.2, sub_self, zero_div, abs_zero]
    exact hcont.eventually (Iio_mem_nhds (by dsimp only; rw [hval]; norm_num))
  have hev3 : ∀ᶠ r in 𝓝 (1 : ℝ), ‖vf r‖ < 1 + ε_cap := by
    have hcont : ContinuousAt (fun r => ‖vf r‖) 1 := hvf_contAt1.norm
    have hval : ‖vf 1‖ = 1 := by rw [hv_at1, norm_torusBaseE0]
    exact hcont.eventually (Iio_mem_nhds (by dsimp only; linarith))
  have hev4 : ∀ᶠ r in 𝓝 (1 : ℝ), 0 < (vf r) 0 := by
    have hcont : ContinuousAt (fun r => (vf r) 0) 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hvf_contAt1
    have hval : (vf 1) 0 = 1 := by rw [hv_at1]; simp [torusBaseE0]
    exact hcont.eventually (Ioi_mem_nhds (by dsimp only; linarith))
  have hev5 : ∀ᶠ r in 𝓝 (1 : ℝ), |(vf r) 1| < (1 / 128 : ℝ) * ‖vf r‖ := by
    have hcont : ContinuousAt (fun r => |(vf r) 1| - (1 / 128 : ℝ) * ‖vf r‖) 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hvf_contAt1).abs.sub
        (continuousAt_const.mul hvf_contAt1.norm)
    have hval : |(vf 1) 1| - (1 / 128 : ℝ) * ‖vf 1‖ = -(1 / 128 : ℝ) := by
      rw [hv_at1, norm_torusBaseE0]; simp [torusBaseE0]
    exact (hcont.eventually (Iio_mem_nhds (by dsimp only; rw [hval]; norm_num : (fun r => |(vf r) 1| - (1 / 128 : ℝ) * ‖vf r‖) 1 < 0))).mono fun r hr => by linarith
  have hev_all := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_all
  let r_hit : ℝ := max ((r_lo + 1) / 2) (1 - δ / 2)
  have hr_gt_lo : r_lo < r_hit := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt_1 : r_hit < 1 := max_lt (by linarith) (by linarith)
  have hr_ball : r_hit ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    have hge : 1 - δ / 2 ≤ r_hit := le_max_right _ _
    linarith
  obtain ⟨hV1_lt, ht_lt, hvf_lt, hvf0_pos, hvf1_lt⟩ := hδ_sub hr_ball
  -- Show `‖Vf r_hit‖ > 1` so `‖vf r_hit‖ > 1`:
  have hlam_gt1 : 1 < lamf r_hit := by
    dsimp [lamf]
    have hgt := spOutA_rhoEff_gt_at_lt_one hεA0 (by linarith) hr_lt_1
    have h1 : 32 * Real.sqrt 2 * (Real.sqrt 2 / 64) = 1 := by nlinarith
    have hpos : (0 : ℝ) < 32 * Real.sqrt 2 := by nlinarith [spOutA_sqrt2_bounds.1]
    nlinarith
  have hVf_norm : ‖Vf r_hit‖ = lamf r_hit := by
    have hsq : ‖Vf r_hit‖ ^ 2 = (lamf r_hit) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Vf, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hcs := Real.cos_sq_add_sin_sq α
      nlinarith
    nlinarith only [hsq, norm_nonneg (Vf r_hit), hlam_gt1]
  have hvf_gt1 : 1 < ‖vf r_hit‖ := by
    dsimp [vf]; rw [norm_swarmParFlipV1]
    exact extra05E_normalStripInv_norm_gt_one hα16 hρ0 hρ32 hV1_lt.le ht_lt.le (by linarith only [hVf_norm, hlam_gt1])
  set ε_s : ℝ := ‖vf r_hit‖ - 1
  have hεs0 : 0 < ε_s := by dsimp [ε_s]; linarith only [hvf_gt1]
  have hεs_cap : ε_s < ε_cap := by dsimp [ε_s]; linarith only [hvf_lt]
  have hεs_hi : ε_s < ε_hi := lt_of_lt_of_le hεs_cap ((min_le_left _ _).trans (min_le_left _ _))
  have hεs_α : ε_s ≤ α / 16 := le_of_lt (lt_of_lt_of_le hεs_cap ((min_le_left _ _).trans (min_le_right _ _)))
  have hεs_64 : ε_s ≤ 1 / 64 := le_of_lt (lt_of_lt_of_le hεs_cap (min_le_right _ _))
  have hvf_pos : 0 < ‖vf r_hit‖ := by linarith only [hvf_gt1]
  set y_unit : ℝ := (vf r_hit) 1 / ‖vf r_hit‖
  have hy_abs : |y_unit| < 1 / 128 := by
    dsimp [y_unit]; rw [abs_div, abs_of_pos hvf_pos, div_lt_iff₀ hvf_pos]; exact hvf1_lt
  set s_star : ℝ := Real.arcsin y_unit
  have hs_abs : |s_star| ≤ 1 / 64 := by
    have hsin_eq : Real.sin s_star = y_unit :=
      Real.sin_arcsin (by linarith only [(abs_lt.mp hy_abs).1]) (by linarith only [(abs_lt.mp hy_abs).2])
    have hs_Icc : s_star ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hlt64 : |s_star| < 1 / 64 := by
      have hsin64 : (1 / 128 : ℝ) < Real.sin (1 / 64) := by
        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 64)
        norm_num at h ⊢; linarith only [h]
      rw [abs_lt]; constructor
      · by_contra hle; push Not at hle
        have hmono : Real.sin s_star ≤ Real.sin (-(1 / 64)) :=
          Real.strictMonoOn_sin.monotoneOn hs_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hle
        rw [Real.sin_neg, hsin_eq] at hmono; linarith only [hmono, hsin64, (abs_lt.mp hy_abs).1]
      · by_contra hle; push Not at hle
        have hmono : Real.sin (1 / 64) ≤ Real.sin s_star :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hs_Icc hle
        rw [hsin_eq] at hmono; linarith only [hmono, hsin64, (abs_lt.mp hy_abs).2]
    exact hlt64.le
  have hvf_eq : (1 + ε_s) • rotAngle2D s_star torusBaseE0 = vf r_hit := by
    have h1 : 1 + ε_s = ‖vf r_hit‖ := by dsimp [ε_s]; ring
    rw [h1, rotAngle2D_torusBaseE0]
    have hsin_eq : Real.sin s_star = (vf r_hit) 1 / ‖vf r_hit‖ :=
      Real.sin_arcsin (by linarith only [(abs_lt.mp hy_abs).1]) (by linarith only [(abs_lt.mp hy_abs).2])
    have hcos_nn : 0 ≤ Real.cos s_star := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsq : ((vf r_hit) 0) ^ 2 + ((vf r_hit) 1) ^ 2 = ‖vf r_hit‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (vf r_hit); rw [Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsin_mul : ‖vf r_hit‖ * Real.sin s_star = (vf r_hit) 1 := by
      rw [hsin_eq, mul_div_cancel₀ _ hvf_pos.ne']
    have hcos_mul : ‖vf r_hit‖ * Real.cos s_star = (vf r_hit) 0 := by
      have hc2 : (‖vf r_hit‖ * Real.cos s_star) ^ 2 = ((vf r_hit) 0) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq s_star
        have hsum : (‖vf r_hit‖ * Real.cos s_star) ^ 2 + (‖vf r_hit‖ * Real.sin s_star) ^ 2 = ‖vf r_hit‖ ^ 2 := by
          calc (‖vf r_hit‖ * Real.cos s_star) ^ 2 + (‖vf r_hit‖ * Real.sin s_star) ^ 2
              = ‖vf r_hit‖ ^ 2 * (Real.cos s_star ^ 2 + Real.sin s_star ^ 2) := by ring
            _ = ‖vf r_hit‖ ^ 2 := by rw [hcs, mul_one]
        rw [hsin_mul] at hsum; linarith only [hsum, hsq]
      nlinarith only [hc2, mul_nonneg hvf_pos.le hcos_nn, hvf0_pos]
    ext i; fin_cases i
    · change ‖vf r_hit‖ * Real.cos s_star = (vf r_hit) 0; exact hcos_mul
    · change ‖vf r_hit‖ * Real.sin s_star = (vf r_hit) 1; exact hsin_mul
  refine ⟨r_hit, ε_s, s_star, hr_gt_lo, hr_lt_1, hεs0, hεs_hi, hεs_α, hεs_64, hs_abs,
    fun ε_t hεt0 hεt_le => ?_⟩
  have hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t :=
    ⟨hα0, hα, hρ0, hρ, hτ_lo, hτ_hi, hs_abs, hεt0, hεt_le, hεs0, hεs_α, hεs_64⟩
  have hchord0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    rw [h0]
    simp only [PiLp.zero_apply]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc0]
  rw [hchord0, extra05E_shellTorusMapA_on_thick sgnV1 hp false norm_torusBaseE0 norm_torusBaseE0
    (by simp) (by simp)]
  have hrefl0 : tgReflY2D (!false) (0 : Euc 2) = 0 := map_zero _
  rw [hrefl0]
  simp only [PiLp.zero_apply, mul_zero, add_zero]
  have hneg_base : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
  rw [hneg_base, hvf_eq]
  have hflip : swarmParFlipV1 sgnV1 (vf r_hit) = extra05E_normalStripInv α ρ (Vf r_hit) :=
    swarmParFlipV1_involutive sgnV1 _
  rw [hflip, extra05E_normalStripMap_inv_right hρ0 hV1_lt.le ht_lt.le]
  exact (extra05E_spOutA_eq_clifford_on_outer hεA0 hεA1 (by linarith) hr_lt_1.le hα16).symm

/-- **Exact Puncture-Hit Existence for Case B (`extra05E_exists_shellHitB`)**:
For ANY target upper shell radius `ε_hi > 0` and lower radius `r_lo ∈ [31/32, 1)`, produces
`r_hit ∈ (r_lo, 1)`, `ε_s ∈ (0, ε_hi)`, and `s_star` (`|s_star| ≤ 1/64`) such that for EVERY
`0 < ε_t ≤ ε_s / 4`, `extra05E_shellTorusMapB ... false (torusChordMap 0)` hits
`swarmMeridianBExt (euc2ProdToEuc4 (r_hit • rotAngle2D τ_p (-e₀), (0, -8*α)))` ON THE EXACT NOSE! -/
theorem extra05E_exists_shellHitB (sgnV1 : Bool) {α ρ τ_p r_lo ε_hi : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8)
    (hτ_lo : 1 / 64 ≤ τ_p) (hτ_hi : τ_p ≤ 1 / 32)
    (hrlo : 31 / 32 ≤ r_lo) (hrlo1 : r_lo < 1) (hεhi : 0 < ε_hi) :
    ∃ (r_hit ε_s s_star : ℝ),
      r_lo < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_hi ∧ ε_s ≤ α / 16 ∧ ε_s ≤ 1 / 64 ∧
      |s_star| ≤ 1 / 64 ∧
      ∀ ε_t : ℝ, 0 < ε_t → ε_t ≤ ε_s / 4 →
        extra05E_shellTorusMapB sgnV1 α ρ τ_p s_star ε_s ε_t false (torusChordMap 0) =
          swarmMeridianBExt (euc2ProdToEuc4 (r_hit • rotAngle2D τ_p torusAntiE0, WithLp.toLp 2 ![0, -(8 * α)])) := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  let Δf : ℝ → ℝ := fun r => 32 * (1 - r) * (1 - (Real.cos α + Real.sin α) / 64)
  let Vf : ℝ → Euc 2 := fun r => WithLp.toLp 2 ![-Real.cos α - Δf r, Real.sin α + Δf r]
  let vf : ℝ → Euc 2 := fun r => swarmParFlipV1 sgnV1 (extra05E_normalStripInv α ρ (Vf r))
  have hΔ1 : Δf 1 = 0 := by dsimp [Δf]; ring
  have hV1_at1 : Vf 1 = WithLp.toLp 2 ![-Real.cos α, Real.sin α] := by
    dsimp [Vf]; rw [hΔ1]; simp
  have hα_Icc : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have := Real.two_le_pi; constructor <;> linarith
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
  have hv_at1 : vf 1 = torusAntiE0 := by
    have hinv1 : extra05E_normalStripInv α ρ (Vf 1) = torusAntiE0 := by
      rw [hV1_at1]; unfold extra05E_normalStripInv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.arcsin_sin hα_Icc.1 hα_Icc.2,
        sub_self, zero_div, Real.cos_zero, Real.sin_zero, mul_one, neg_div, div_self hcos_pos.ne']
      rfl
    dsimp [vf]; rw [hinv1]
    have h0 := swarmParFlipV1_rotAntiE0 sgnV1 0
    cases sgnV1 <;> simpa [rotAngle2D_zero] using h0
  have hΔ_cont : Continuous Δf :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const
  have hVf_cont : Continuous Vf := by
    dsimp [Vf]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.sub hΔ_cont
    · exact continuous_const.add hΔ_cont
  have hVf1_at1 : |(Vf 1) 1| < 1 / 2 := by
    rw [hV1_at1]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (Real.abs_sin_le_abs).trans_lt (by linarith [hα16])
  have hvf_contAt1 : ContinuousAt vf 1 := by
    have hopen : IsOpen {V : Euc 2 | |V 1| < 1 / 2} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const
    exact (extra05E_contDiff_swarmParFlipV1 sgnV1).continuous.continuousAt.comp
      ((continuousOn_extra05E_normalStripInv α ρ).continuousAt (hopen.mem_nhds hVf1_at1) |>.comp hVf_cont.continuousAt)
  set ε_cap : ℝ := min (min ε_hi (α / 16)) (1 / 64)
  have hεcap_pos : 0 < ε_cap := lt_min (lt_min hεhi (by positivity)) (by norm_num)
  have hev1 : ∀ᶠ r in 𝓝 (1 : ℝ), |(Vf r) 1| < 1 / 2 := by
    have hcont : ContinuousAt (fun r => |(Vf r) 1|) 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hVf_cont).abs.continuousAt
    exact hcont.eventually (Iio_mem_nhds hVf1_at1)
  have hev2 : ∀ᶠ r in 𝓝 (1 : ℝ), |(Real.arcsin ((Vf r) 1) - α) / ρ| < 1 / 2 := by
    have hcont : ContinuousAt (fun r => |(Real.arcsin ((Vf r) 1) - α) / ρ|) 1 :=
      (((Real.continuous_arcsin.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hVf_cont)).sub
        continuous_const).div_const ρ).abs.continuousAt
    have hval : |(Real.arcsin ((Vf 1) 1) - α) / ρ| = 0 := by
      rw [hV1_at1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.arcsin_sin hα_Icc.1 hα_Icc.2, sub_self, zero_div, abs_zero]
    exact hcont.eventually (Iio_mem_nhds (by dsimp only; rw [hval]; norm_num))
  have hev3 : ∀ᶠ r in 𝓝 (1 : ℝ), ‖vf r‖ < 1 + ε_cap := by
    have hcont : ContinuousAt (fun r => ‖vf r‖) 1 := hvf_contAt1.norm
    have hval : ‖vf 1‖ = 1 := by rw [hv_at1, norm_torusAntiE0]
    exact hcont.eventually (Iio_mem_nhds (by dsimp only; linarith))
  have hev4 : ∀ᶠ r in 𝓝 (1 : ℝ), (vf r) 0 < 0 := by
    have hcont : ContinuousAt (fun r => (vf r) 0) 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp hvf_contAt1
    have hval : (vf 1) 0 = -1 := by rw [hv_at1]; simp [torusAntiE0]
    exact hcont.eventually (Iio_mem_nhds (by dsimp only; linarith))
  have hev5 : ∀ᶠ r in 𝓝 (1 : ℝ), |(vf r) 1| < (1 / 128 : ℝ) * ‖vf r‖ := by
    have hcont : ContinuousAt (fun r => |(vf r) 1| - (1 / 128 : ℝ) * ‖vf r‖) 1 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt.comp hvf_contAt1).abs.sub
        (continuousAt_const.mul hvf_contAt1.norm)
    have hval : |(vf 1) 1| - (1 / 128 : ℝ) * ‖vf 1‖ = -(1 / 128 : ℝ) := by
      rw [hv_at1, norm_torusAntiE0]; simp [torusAntiE0]
    exact (hcont.eventually (Iio_mem_nhds (by dsimp only; rw [hval]; norm_num : (fun r => |(vf r) 1| - (1 / 128 : ℝ) * ‖vf r‖) 1 < 0))).mono fun r hr => by linarith
  have hev_all := hev1.and (hev2.and (hev3.and (hev4.and hev5)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hev_all
  let r_hit : ℝ := max ((r_lo + 1) / 2) (1 - δ / 2)
  have hr_gt_lo : r_lo < r_hit := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_lt_1 : r_hit < 1 := max_lt (by linarith) (by linarith)
  have hr_ball : r_hit ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    have hge : 1 - δ / 2 ≤ r_hit := le_max_right _ _
    linarith
  obtain ⟨hV1_lt, ht_lt, hvf_lt, hvf0_neg, hvf1_lt⟩ := hδ_sub hr_ball
  -- Show `‖Vf r_hit‖ > 1`:
  have hΔ_pos : 0 < Δf r_hit := by
    dsimp [Δf]
    have h1 : Real.cos α ≤ 1 := Real.cos_le_one α
    have h2 : Real.sin α ≤ 1 := Real.sin_le_one α
    nlinarith only [hr_lt_1, h1, h2]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.two_le_pi])
  have hVf_gt1 : 1 < ‖Vf r_hit‖ := by
    have hsq : ‖Vf r_hit‖ ^ 2 = (-Real.cos α - Δf r_hit) ^ 2 + (Real.sin α + Δf r_hit) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Vf, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq α
    have hgt : 1 < ‖Vf r_hit‖ ^ 2 := by nlinarith only [hsq, hcs, hΔ_pos, hcos_pos, hsin_pos]
    nlinarith only [hgt, norm_nonneg (Vf r_hit)]
  have hvf_gt1 : 1 < ‖vf r_hit‖ := by
    dsimp [vf]; rw [norm_swarmParFlipV1]
    exact extra05E_normalStripInv_norm_gt_one hα16 hρ0 hρ32 hV1_lt.le ht_lt.le hVf_gt1
  set ε_s : ℝ := ‖vf r_hit‖ - 1
  have hεs0 : 0 < ε_s := by dsimp [ε_s]; linarith only [hvf_gt1]
  have hεs_cap : ε_s < ε_cap := by dsimp [ε_s]; linarith only [hvf_lt]
  have hεs_hi : ε_s < ε_hi := lt_of_lt_of_le hεs_cap ((min_le_left _ _).trans (min_le_left _ _))
  have hεs_α : ε_s ≤ α / 16 := le_of_lt (lt_of_lt_of_le hεs_cap ((min_le_left _ _).trans (min_le_right _ _)))
  have hεs_64 : ε_s ≤ 1 / 64 := le_of_lt (lt_of_lt_of_le hεs_cap (min_le_right _ _))
  have hvf_pos : 0 < ‖vf r_hit‖ := by linarith only [hvf_gt1]
  set y_unit : ℝ := -(vf r_hit) 1 / ‖vf r_hit‖
  have hy_abs : |y_unit| < 1 / 128 := by
    dsimp [y_unit]; rw [abs_div, abs_neg, abs_of_pos hvf_pos, div_lt_iff₀ hvf_pos]; exact hvf1_lt
  set s_star : ℝ := Real.arcsin y_unit
  have hs_abs : |s_star| ≤ 1 / 64 := by
    have hsin_eq : Real.sin s_star = y_unit :=
      Real.sin_arcsin (by linarith only [(abs_lt.mp hy_abs).1]) (by linarith only [(abs_lt.mp hy_abs).2])
    have hs_Icc : s_star ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hlt64 : |s_star| < 1 / 64 := by
      have hsin64 : (1 / 128 : ℝ) < Real.sin (1 / 64) := by
        have h := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 64)
        norm_num at h ⊢; linarith only [h]
      rw [abs_lt]; constructor
      · by_contra hle; push Not at hle
        have hmono : Real.sin s_star ≤ Real.sin (-(1 / 64)) :=
          Real.strictMonoOn_sin.monotoneOn hs_Icc ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hle
        rw [Real.sin_neg, hsin_eq] at hmono; linarith only [hmono, hsin64, (abs_lt.mp hy_abs).1]
      · by_contra hle; push Not at hle
        have hmono : Real.sin (1 / 64) ≤ Real.sin s_star :=
          Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hs_Icc hle
        rw [hsin_eq] at hmono; linarith only [hmono, hsin64, (abs_lt.mp hy_abs).2]
    exact hlt64.le
  have hvf_eq : -(1 + ε_s) • rotAngle2D s_star torusBaseE0 = vf r_hit := by
    have h1 : 1 + ε_s = ‖vf r_hit‖ := by dsimp [ε_s]; ring
    rw [h1, rotAngle2D_torusBaseE0]
    have hsin_eq : Real.sin s_star = -(vf r_hit) 1 / ‖vf r_hit‖ :=
      Real.sin_arcsin (by linarith only [(abs_lt.mp hy_abs).1]) (by linarith only [(abs_lt.mp hy_abs).2])
    have hcos_nn : 0 ≤ Real.cos s_star := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsq : ((vf r_hit) 0) ^ 2 + ((vf r_hit) 1) ^ 2 = ‖vf r_hit‖ ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (vf r_hit); rw [Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hsin_mul : ‖vf r_hit‖ * Real.sin s_star = -(vf r_hit) 1 := by
      rw [hsin_eq, mul_div_cancel₀ _ hvf_pos.ne']
    have hcos_mul : ‖vf r_hit‖ * Real.cos s_star = -(vf r_hit) 0 := by
      have hc2 : (‖vf r_hit‖ * Real.cos s_star) ^ 2 = (-(vf r_hit) 0) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq s_star
        have hsum : (‖vf r_hit‖ * Real.cos s_star) ^ 2 + (‖vf r_hit‖ * Real.sin s_star) ^ 2 = ‖vf r_hit‖ ^ 2 := by
          calc (‖vf r_hit‖ * Real.cos s_star) ^ 2 + (‖vf r_hit‖ * Real.sin s_star) ^ 2
              = ‖vf r_hit‖ ^ 2 * (Real.cos s_star ^ 2 + Real.sin s_star ^ 2) := by ring
            _ = ‖vf r_hit‖ ^ 2 := by rw [hcs, mul_one]
        rw [hsin_mul] at hsum; linarith only [hsum, hsq]
      nlinarith only [hc2, mul_nonneg hvf_pos.le hcos_nn, hvf0_neg]
    ext i; fin_cases i
    · change -‖vf r_hit‖ * Real.cos s_star = (vf r_hit) 0; linarith only [hcos_mul]
    · change -‖vf r_hit‖ * Real.sin s_star = (vf r_hit) 1; linarith only [hsin_mul]
  refine ⟨r_hit, ε_s, s_star, hr_gt_lo, hr_lt_1, hεs0, hεs_hi, hεs_α, hεs_64, hs_abs,
    fun ε_t hεt0 hεt_le => ?_⟩
  have hp : Extra05EShellParams α ρ τ_p s_star ε_s ε_t :=
    ⟨hα0, hα, hρ0, hρ, hτ_lo, hτ_hi, hs_abs, hεt0, hεt_le, hεs0, hεs_α, hεs_64⟩
  have hchord0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    rw [h0]
    simp only [PiLp.zero_apply]
    have hc0 : chordS1 0 = torusBaseE0 := by ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
    rw [hc0]
  rw [hchord0, extra05E_shellTorusMapB_on_thick sgnV1 hp false norm_torusBaseE0 norm_torusBaseE0
    (by simp) (by simp)]
  have hrefl0 : tgReflY2D (!false) (0 : Euc 2) = 0 := map_zero _
  rw [hrefl0]
  simp only [PiLp.zero_apply, mul_zero, add_zero]
  have hneg_base : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
  rw [hneg_base, hvf_eq]
  have hflip : swarmParFlipV1 sgnV1 (vf r_hit) = extra05E_normalStripInv α ρ (Vf r_hit) :=
    swarmParFlipV1_involutive sgnV1 _
  rw [hflip, extra05E_normalStripMap_inv_right hρ0 hV1_lt.le ht_lt.le]
  exact (extra05E_meridianB_eq_clifford_on_outer (by linarith) hr_lt_1.le hα16).symm

end ExactPunctureHit

#print axioms extra05E_swarmPuncDiskDiffeo2D_smul_near_anti
#print axioms contDiffOn_extra05E_shellTorusMapA
#print axioms contDiffOn_extra05E_shellTorusMapB
#print axioms extra05E_shellTorusMapA_bijective_fderiv
#print axioms extra05E_shellTorusMapB_bijective_fderiv
#print axioms extra05E_shellTorusMapA_injOn_full
#print axioms extra05E_shellTorusMapB_injOn_full
#print axioms extra05E_shellTorusMapA_bounds
#print axioms extra05E_shellTorusMapB_bounds
#print axioms extra05E_shellTorusMapA_disj_crescent
#print axioms extra05E_shellTorusMapB_disj_crescent
#print axioms extra05E_shellTorusMapA_disj_parTorus
#print axioms extra05E_shellTorusMapB_disj_parTorus
#print axioms extra05E_shellTorusMap_disj_of_eps_sep
#print axioms extra05E_exists_shellHitA
#print axioms extra05E_exists_shellHitB

end Poincare4DModern.Core

