import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04A_ShellTorusAndLTaper4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — Module 04B1: Stage-1 Torus Shell Chart & Boundary-Collar 4D IFT Pullback
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_04B1_ShellChartAndCollarPullback4D`)

Builds the `K_n`-free Stage-1 boundary-torus 1-handle chart directly inside the actual Stage-1
torus chart `G := (S1.t k_y).torusMap j_y` (eliminating any dependence on the parallel-torus neck
compactum `K_n`), together with the unified boundary-collar 4D IFT pullback and exact hit-point /
transversality readout for BOTH Case A (`torusBasisAMap`/`torusBasisBMap`) and Case B:

1. **Anisotropic Shifted Shell-Torus Models (`extra05E_shellMidA2`, `extra05E_shellMidB2`)**:
   - Introduces the tiny angle shift `φ_star` (so `torusChordMap 0` hits `C_cap.disc.core (r • rotAngle2D τ_p (-e₀))`
     identically for ANY `r` close to `1⁻`, without solving a nonlinear equation) and independent
     radial/angular tube widths `(ε_t0, ε_t1)` (`0 < ε_t0 ≤ ε_t1 ≤ ε_s / 16`) so the `childA`
     normal-derivative Jacobian is strictly diagonally dominant regardless of the ambient chart `G`.
   - Proves `ContDiffOn ℝ ∞`, bijective `fderiv` on `swarmParTorusOpenDom`, global `InjOn` on
     `swarmFullThickTorus4D`, exact `hT_flip` for `SwarmV5.exists_glued_neck_torus_chart_4d`,
     and exact evaluation on `torusChordMap 0`, `torusBasisAMap`, and `torusBasisBMap`.
2. **Stage-1 Lifted Shell Torus Properties (`extra05E_stage1Shell_threshold`)**:
   - Using `r2b_injOn_open_nhds_of_compact` on `G` around compact `modelPuncturedTorus4D`, produces
     `ε_0 > 0` such that for ALL `0 < ε_s < ε_0`, `0 < ε_t0 ≤ ε_t1 ≤ ε_s / 16`:
     - `extra05E_shellMidA2/B2 '' swarmFullThickTorus4D ⊆ UG`,
     - `G ∘ extra05E_shellMidA2/B2` is `ContMDiffOn ∞`, bijective 4D `fderiv`, injective on
       `swarmFullThickTorus4D`,
     - 100% disjoint from `G '' modelPuncturedTorus4D` (`‖v‖ > 1` vs `‖v‖ ≤ 1` in injective `G`),
     - 100% disjoint from any closed obstacle `Z_cl` avoiding the away-from-puncture torus compactum,
     - pairwise disjoint across distinct shells whenever `ε_t0₁ + ε_t0₂ < |ε_s₁ - ε_s₂|`, and
     - controlled within any target radius `R` strictly larger than `G '' modelPuncturedTorus4D`'s radius!
3. **Unified Boundary-Collar 4D IFT Pullback (`extra05E_exists_collar_pullback_B`, `_A`)**:
   - Given `G` and `C_cap : SmoothCap4D b` agreeing with `G ∘ torusBasisBMap` (or `torusBasisAMap`)
     on `attachingRegion` with `C_cap.disc.core '' OpenD2` disjoint from `G '' modelPuncturedTorus4D`:
     - Proves `d/dr (‖v(G⁻¹ (C_cap (r • u, w)))‖)|_{r=1} < 0` everywhere on connected `S¹ × ClosedD2`,
     - Produces a global `C^∞` pullback `P := invFunOn C_cap.disc.extMap V_att ∘ G` mapping the
       outer shell `{1 < ‖v‖ < 1 + ε_pb}` into `{r_lo < ‖u'‖ < 1, ‖w'‖ < 7/8}` with exact boundary
       identity at `‖v‖ = 1` and uniform `C^1` derivative bounds!
4. **Exact Finger-Push Hit & 4D Transversality Readout (`extra05E_exists_collar_hit_A`, `_B`)**:
   - For ANY `r_hit` close to `1⁻`, reads off `(τ_star, φ_star, s_star, ε_s)` directly from
     `G⁻¹ (C_cap.disc.core (r_hit • rotAngle2D τ_p (-e₀)))` with `ε_s → 0⁺`, exact equality at
     `torusChordMap 0`, AND exact `IsManifoldTransverseAt 4`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Anisotropic Shifted Shell-Torus Maps (`extra05E_shellMidA2`, `extra05E_shellMidB2`) -/

section AnisotropicShellMid

/-- Parameter admissibility bundle for our anisotropic shifted shell-torus models on `S1.t`. -/
structure Extra05EShell2Params (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) : Prop where
  hτ_abs : |τ_star| ≤ 1 / 16
  hφ_abs : |φ_star| ≤ 1 / 16
  hs_abs : |s_star| ≤ 1 / 16
  hεs0 : 0 < ε_s
  hεs_le : ε_s ≤ 1 / 64
  hεt0_pos : 0 < ε_t0
  hεt0_le : ε_t0 ≤ ε_t1
  hεt1_le : ε_t1 ≤ ε_s / 16

lemma Extra05EShell2Params.hεt1_pos {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) : 0 < ε_t1 :=
  lt_of_lt_of_le hp.hεt0_pos hp.hεt0_le

lemma Extra05EShell2Params.rad_bounds {τ_star φ_star s_star ε_s ε_t0 ε_t1 w0 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (hw0 : |w0| < 5 / 4) :
    1 < 1 + ε_s + ε_t0 * w0 ∧ 1 + ε_s + ε_t0 * w0 < 1 + 2 * ε_s ∧
    1 + ε_s + ε_t0 * w0 < 17 / 16 := by
  have hw := abs_lt.mp hw0
  have h1 : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  refine ⟨by nlinarith [hp.hεt0_pos, hp.hεs0],
          by nlinarith [hp.hεt0_pos, hp.hεs0],
          by nlinarith [hp.hεt0_pos, hp.hεs0, hp.hεs_le]⟩

lemma Extra05EShell2Params.ang_bounds {τ_star φ_star s_star ε_s ε_t0 ε_t1 w1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (hw1 : |w1| < 5 / 4) :
    |τ_star + ε_t1 * w1| < 1 / 8 := by
  have hw := abs_lt.mp hw1
  have hτ := abs_le.mp hp.hτ_abs
  have ht1 : 0 < ε_t1 := hp.hεt1_pos
  rw [abs_lt]
  constructor <;> nlinarith [hp.hεt1_le, hp.hεs_le]

private lemma shell2_torusThickInv_unit {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le), inv_mul_cancel₀ hn2.ne']

private lemma shell2_contDiff_rotAngle2D_anti :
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

private lemma shell2_contDiff_rotAngle2D_const (s : ℝ) :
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

private lemma shell2_contDiff_tgReflY2D (b : Bool) : ContDiff ℝ ∞ (tgReflY2D b) := by
  have hEq : tgReflY2D b = fun v : Euc 2 =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => v 0 | ⟨1, _⟩ => if b then -v 1 else v 1) := by
    funext v; ext i; cases b <;> fin_cases i <;> simp [tgReflY2D]
  rw [hEq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · cases b
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma shell2_rotAngle2D_neg (t : ℝ) (u : Euc 2) :
    rotAngle2D t (-u) = -rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma shell2_rotAngle2D_smul (t c : ℝ) (u : Euc 2) :
    rotAngle2D t (c • u) = c • rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

/-- **Case A Anisotropic Shifted Shell-Torus Coordinate Map (`extra05E_shellMidA2`)**:
wraps around a Stage-1 torus `(S1.t k).torusMap j` at `Θ ≈ rotAngle2D τ_star (-e₀)`,
`Φ = rotAngle2D φ_star (-θ)`, `v = (1 + ε_s + ε_t0 * w' 0) • rotAngle2D s_star φ`. -/
def extra05E_shellMidA2 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let w := tgReflY2D (!sgn) (torusThickInvV z)
  torusThickMap
    (rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0)
    (rotAngle2D φ_star (-θ))
    ((1 + ε_s + ε_t0 * w 0) • rotAngle2D s_star φ)

/-- Smooth local left-inverse of `extra05E_shellMidA2`. -/
def extra05E_shellMidA2Inv (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ_T := torusThickInvTheta z
  let φ_T := torusThickInvPhi z
  let v_in := torusThickInvV z
  let θ := -(rotAngle2D (-φ_star) φ_T)
  let φ := rotAngle2D (-s_star) (‖v_in‖⁻¹ • v_in)
  let w' : Euc 2 := WithLp.toLp 2 ![(‖v_in‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-θ_T 1) - τ_star) / ε_t1]
  torusThickMap θ φ (tgReflY2D (!sgn) w')

/-- **Case B Anisotropic Shifted Shell-Torus Coordinate Map (`extra05E_shellMidB2`)**:
wraps around a Stage-1 torus `(S1.t k).torusMap j` at `Θ = rotAngle2D φ_star (-θ)`,
`Φ ≈ rotAngle2D τ_star (-e₀)`, `v = -(1 + ε_s + ε_t0 * w' 0) • rotAngle2D s_star φ`. -/
def extra05E_shellMidB2 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ := torusThickInvTheta z
  let φ := torusThickInvPhi z
  let w := tgReflY2D (!sgn) (torusThickInvV z)
  torusThickMap
    (rotAngle2D φ_star (-θ))
    (rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0)
    (-(1 + ε_s + ε_t0 * w 0) • rotAngle2D s_star φ)

/-- Smooth local left-inverse of `extra05E_shellMidB2`. -/
def extra05E_shellMidB2Inv (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) (z : Euc4) : Euc4 :=
  let θ_T := torusThickInvTheta z
  let φ_T := torusThickInvPhi z
  let v_in := torusThickInvV z
  let θ := -(rotAngle2D (-φ_star) θ_T)
  let φ := rotAngle2D (-s_star) (‖v_in‖⁻¹ • (-v_in))
  let w' : Euc 2 := WithLp.toLp 2 ![(‖v_in‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-φ_T 1) - τ_star) / ε_t1]
  torusThickMap θ φ (tgReflY2D (!sgn) w')

lemma extra05E_shellMidA2_on_thick (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ φ w) =
      torusThickMap
        (rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (rotAngle2D φ_star (-θ))
        ((1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  unfold extra05E_shellMidA2; rw [h1, h2, h3]

lemma extra05E_shellMidB2_on_thick (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw0 : |w 0| < 2) (hw1 : |w 1| < 2) :
    extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusThickMap θ φ w) =
      torusThickMap
        (rotAngle2D φ_star (-θ))
        (rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) w) 1) torusAntiE0)
        (-(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0) • rotAngle2D s_star φ) := by
  obtain ⟨h1, h2, h3, _⟩ := torusThickInv_leftInverse_open hθ hφ hw0 hw1
  unfold extra05E_shellMidB2; rw [h1, h2, h3]

lemma extra05E_shellMidA2_flip (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (s : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 false (torusThickMap θ φ (tgReflY2D (!s) w)) =
      extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 s (torusThickMap θ φ w) := by
  have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  have hwf0 : |(tgReflY2D (!s) w) 0| < 2 := by
    have : (tgReflY2D (!s) w) 0 = w 0 := by cases s <;> simp [tgReflY2D]
    rwa [this]
  have hwf1 : |(tgReflY2D (!s) w) 1| < 2 := by
    have : |(tgReflY2D (!s) w) 1| = |w 1| := by cases s <;> simp [tgReflY2D]
    rwa [this]
  rw [extra05E_shellMidA2_on_thick _ _ _ _ _ _ false hθ hφ hwf0 hwf1,
      extra05E_shellMidA2_on_thick _ _ _ _ _ _ s hθ hφ hw0 hw1]
  have hid : tgReflY2D (!false) (tgReflY2D (!s) w) = tgReflY2D (!s) w := by
    ext i; fin_cases i <;> simp [tgReflY2D]
  rw [hid]

lemma extra05E_shellMidB2_flip (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (s : Bool)
    {θ φ w : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hw : ‖w‖ ≤ 1) :
    extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 false (torusThickMap θ φ (tgReflY2D (!s) w)) =
      extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 s (torusThickMap θ φ w) := by
  have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw).trans_lt (by norm_num)
  have hw1 : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw).trans_lt (by norm_num)
  have hwf0 : |(tgReflY2D (!s) w) 0| < 2 := by
    have : (tgReflY2D (!s) w) 0 = w 0 := by cases s <;> simp [tgReflY2D]
    rwa [this]
  have hwf1 : |(tgReflY2D (!s) w) 1| < 2 := by
    have : |(tgReflY2D (!s) w) 1| = |w 1| := by cases s <;> simp [tgReflY2D]
    rwa [this]
  rw [extra05E_shellMidB2_on_thick _ _ _ _ _ _ false hθ hφ hwf0 hwf1,
      extra05E_shellMidB2_on_thick _ _ _ _ _ _ s hθ hφ hw0 hw1]
  have hid : tgReflY2D (!false) (tgReflY2D (!s) w) = tgReflY2D (!s) w := by
    ext i; fin_cases i <;> simp [tgReflY2D]
  rw [hid]

private lemma extra05E_shellMidA2_dom_and_leftInv {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    let y := extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z
    y ∈ torusThickOpenDom ∧ 1 < ‖torusThickInvV y‖ ∧ ‖torusThickInvV y‖ < 1 + 2 * ε_s ∧
    (torusThickInvTheta y) 0 < 0 ∧ |(torusThickInvTheta y) 1| < 1 / 2 ∧
    extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y = z := by
  obtain ⟨hθ, hφ⟩ := shell2_torusThickInv_unit hz.1
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  have hw0 : |w 0| < 5 / 4 := by
    have : w 0 = (torusThickInvV z) 0 := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.1
  have hw1 : |w 1| < 5 / 4 := by
    have : |w 1| = |(torusThickInvV z) 1| := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.2
  have hrad := hp.rad_bounds hw0
  have hang := hp.ang_bounds hw1
  set r := 1 + ε_s + ε_t0 * w 0
  set v_in := r • rotAngle2D s_star (torusThickInvPhi z)
  set θ_T := rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0
  set φ_T := rotAngle2D φ_star (-torusThickInvTheta z)
  have hr_pos : 0 < r := by linarith [hrad.1]
  have hθT : ‖θ_T‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφT : ‖φ_T‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθ]
  have hv_norm : ‖v_in‖ = r := by
    dsimp [v_in]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ, mul_one]
  have hv0 : |v_in 0| < 2 := by
    have h := PiLp.norm_apply_le v_in (0 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  have hv1 : |v_in 1| < 2 := by
    have h := PiLp.norm_apply_le v_in (1 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hθT hφT hv0 hv1
  have hcos_pos : 0 < Real.cos (τ_star + ε_t1 * w 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_lt.mp hang).1],
      by linarith [Real.two_le_pi, (abs_lt.mp hang).2]⟩
  have hsin_lt : |Real.sin (τ_star + ε_t1 * w 1)| < 1 / 2 :=
    Real.abs_sin_le_abs.trans_lt (hang.trans (by norm_num))
  have hθT0 : θ_T 0 < 0 := by dsimp [θ_T]; rw [rotAngle2D_torusAntiE0]; simp; linarith
  have hθT1 : |θ_T 1| < 1 / 2 := by
    dsimp [θ_T]; rw [rotAngle2D_torusAntiE0]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg] using hsin_lt
  have hy_eq : extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z = torusThickMap θ_T φ_T v_in := rfl
  dsimp only
  rw [hy_eq]
  refine ⟨kdom, by rw [k3, hv_norm]; exact hrad.1, by rw [k3, hv_norm]; exact hrad.2.1,
    by rwa [k1], by rwa [k1], ?_⟩
  unfold extra05E_shellMidA2Inv
  dsimp only
  rw [k1, k2, k3, hv_norm]
  have hθ_rec : -(rotAngle2D (-φ_star) φ_T) = torusThickInvTheta z := by
    dsimp [φ_T]
    rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero, neg_neg]
  have hφ_rec : rotAngle2D (-s_star) (r⁻¹ • v_in) = torusThickInvPhi z := by
    dsimp [v_in]
    rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
  have harcsin : Real.arcsin (-θ_T 1) = τ_star + ε_t1 * w 1 := by
    dsimp [θ_T]; rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hang).1])
      (by linarith [Real.two_le_pi, (abs_lt.mp hang).2])
  have hw_rec : (WithLp.toLp 2 ![(r - (1 + ε_s)) / ε_t0, (Real.arcsin (-θ_T 1) - τ_star) / ε_t1] : Euc 2) = w := by
    rw [harcsin]; ext i; fin_cases i
    · dsimp [r]; simp; field_simp [hp.hεt0_pos.ne']
    · simp; field_simp [hp.hεt1_pos.ne']
  rw [hθ_rec, hφ_rec, hw_rec]
  have hinv_refl : tgReflY2D (!sgn) w = torusThickInvV z := by
    dsimp [w]; ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  rw [hinv_refl]
  exact torusThickMap_rightInverse hz.1

private lemma extra05E_shellMidB2_dom_and_leftInv {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    let y := extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z
    y ∈ torusThickOpenDom ∧ 1 < ‖torusThickInvV y‖ ∧ ‖torusThickInvV y‖ < 1 + 2 * ε_s ∧
    (torusThickInvPhi y) 0 < 0 ∧ |(torusThickInvPhi y) 1| < 1 / 2 ∧
    extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y = z := by
  obtain ⟨hθ, hφ⟩ := shell2_torusThickInv_unit hz.1
  set w := tgReflY2D (!sgn) (torusThickInvV z)
  have hw0 : |w 0| < 5 / 4 := by
    have : w 0 = (torusThickInvV z) 0 := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.1
  have hw1 : |w 1| < 5 / 4 := by
    have : |w 1| = |(torusThickInvV z) 1| := by cases sgn <;> simp [w, tgReflY2D]
    rw [this]; exact hz.2.2
  have hrad := hp.rad_bounds hw0
  have hang := hp.ang_bounds hw1
  set r := 1 + ε_s + ε_t0 * w 0
  set v_in := -(r • rotAngle2D s_star (torusThickInvPhi z))
  set θ_T := rotAngle2D φ_star (-torusThickInvTheta z)
  set φ_T := rotAngle2D (τ_star + ε_t1 * w 1) torusAntiE0
  have hr_pos : 0 < r := by linarith [hrad.1]
  have hθT : ‖θ_T‖ = 1 := by rw [norm_rotAngle2D, norm_neg, hθ]
  have hφT : ‖φ_T‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖v_in‖ = r := by
    dsimp [v_in]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ, mul_one]
  have hv0 : |v_in 0| < 2 := by
    have h := PiLp.norm_apply_le v_in (0 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  have hv1 : |v_in 1| < 2 := by
    have h := PiLp.norm_apply_le v_in (1 : Fin 2)
    rw [Real.norm_eq_abs, hv_norm] at h; linarith [hrad.2.2]
  obtain ⟨k1, k2, k3, kdom⟩ := torusThickInv_leftInverse_open hθT hφT hv0 hv1
  have hcos_pos : 0 < Real.cos (τ_star + ε_t1 * w 1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi, (abs_lt.mp hang).1],
      by linarith [Real.two_le_pi, (abs_lt.mp hang).2]⟩
  have hsin_lt : |Real.sin (τ_star + ε_t1 * w 1)| < 1 / 2 :=
    Real.abs_sin_le_abs.trans_lt (hang.trans (by norm_num))
  have hφT0 : φ_T 0 < 0 := by dsimp [φ_T]; rw [rotAngle2D_torusAntiE0]; simp; linarith
  have hφT1 : |φ_T 1| < 1 / 2 := by
    dsimp [φ_T]; rw [rotAngle2D_torusAntiE0]
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg] using hsin_lt
  have hy_eq : extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z = torusThickMap θ_T φ_T v_in := by
    unfold extra05E_shellMidB2; dsimp [θ_T, φ_T, v_in, r, w]; rw [neg_smul]
  dsimp only
  rw [hy_eq]
  refine ⟨kdom, by rw [k3, hv_norm]; exact hrad.1, by rw [k3, hv_norm]; exact hrad.2.1,
    by rwa [k2], by rwa [k2], ?_⟩
  unfold extra05E_shellMidB2Inv
  dsimp only
  rw [k1, k2, k3, hv_norm]
  have hθ_rec : -(rotAngle2D (-φ_star) θ_T) = torusThickInvTheta z := by
    dsimp [θ_T]
    rw [← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero, neg_neg]
  have hφ_rec : rotAngle2D (-s_star) (r⁻¹ • (-v_in)) = torusThickInvPhi z := by
    dsimp [v_in]
    rw [neg_neg, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, ← rotAngle2D_add, neg_add_cancel, rotAngle2D_zero]
  have harcsin : Real.arcsin (-φ_T 1) = τ_star + ε_t1 * w 1 := by
    dsimp [φ_T]; rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith [Real.two_le_pi, (abs_lt.mp hang).1])
      (by linarith [Real.two_le_pi, (abs_lt.mp hang).2])
  have hw_rec : (WithLp.toLp 2 ![(r - (1 + ε_s)) / ε_t0, (Real.arcsin (-φ_T 1) - τ_star) / ε_t1] : Euc 2) = w := by
    rw [harcsin]; ext i; fin_cases i
    · dsimp [r]; simp; field_simp [hp.hεt0_pos.ne']
    · simp; field_simp [hp.hεt1_pos.ne']
  rw [hθ_rec, hφ_rec, hw_rec]
  have hinv_refl : tgReflY2D (!sgn) w = torusThickInvV z := by
    dsimp [w]; ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  rw [hinv_refl]
  exact torusThickMap_rightInverse hz.1

lemma contDiffOn_extra05E_shellMidA2 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) torusThickOpenDom := by
  unfold extra05E_shellMidA2
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hw : ContDiffOn ℝ ∞ (fun z => tgReflY2D (!sgn) (torusThickInvV z)) torusThickOpenDom :=
    (shell2_contDiff_tgReflY2D (!sgn)).comp_contDiffOn hv
  have hθ_new : ContDiffOn ℝ ∞ (fun z => rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV z)) 1) torusAntiE0)
      torusThickOpenDom :=
    shell2_contDiff_rotAngle2D_anti.comp_contDiffOn
      (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hw)))
  have hφ_new : ContDiffOn ℝ ∞ (fun z => rotAngle2D φ_star (-torusThickInvTheta z)) torusThickOpenDom :=
    (shell2_contDiff_rotAngle2D_const φ_star).comp_contDiffOn hθ.neg
  have hv_new : ContDiffOn ℝ ∞
      (fun z => (1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z))
      torusThickOpenDom :=
    (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw))).smul
      ((shell2_contDiff_rotAngle2D_const s_star).comp_contDiffOn hφ)
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) *
      ((1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 0)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv_new))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) *
      ((1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 1)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv_new))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθ_new).prodMk (hc2.smul hφ_new))

lemma contDiffOn_extra05E_shellMidB2 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    ContDiffOn ℝ ∞ (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) torusThickOpenDom := by
  unfold extra05E_shellMidB2
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hw : ContDiffOn ℝ ∞ (fun z => tgReflY2D (!sgn) (torusThickInvV z)) torusThickOpenDom :=
    (shell2_contDiff_tgReflY2D (!sgn)).comp_contDiffOn hv
  have hθ_new : ContDiffOn ℝ ∞ (fun z => rotAngle2D φ_star (-torusThickInvTheta z)) torusThickOpenDom :=
    (shell2_contDiff_rotAngle2D_const φ_star).comp_contDiffOn hθ.neg
  have hφ_new : ContDiffOn ℝ ∞ (fun z => rotAngle2D (τ_star + ε_t1 * (tgReflY2D (!sgn) (torusThickInvV z)) 1) torusAntiE0)
      torusThickOpenDom :=
    shell2_contDiff_rotAngle2D_anti.comp_contDiffOn
      (contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hw)))
  have hv_new : ContDiffOn ℝ ∞
      (fun z => -(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z))
      torusThickOpenDom :=
    ((contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw))).neg).smul
      ((shell2_contDiff_rotAngle2D_const s_star).comp_contDiffOn hφ)
  have hc1 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) *
      (-(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 0)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv_new))
  have hc2 : ContDiffOn ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) *
      (-(1 + ε_s + ε_t0 * (tgReflY2D (!sgn) (torusThickInvV z)) 0) • rotAngle2D s_star (torusThickInvPhi z)) 1)
      torusThickOpenDom :=
    contDiffOn_const.add (contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv_new))
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn ((hc1.smul hθ_new).prodMk (hc2.smul hφ_new))

private lemma contDiffAt_extra05E_shellMidA2Inv (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {y : Euc4} (hy : y ∈ torusThickOpenDom) (hv_pos : 0 < ‖torusThickInvV y‖)
    (hθ1 : |(torusThickInvTheta y) 1| < 1 / 2) :
    ContDiffAt ℝ ∞ (extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) y := by
  unfold extra05E_shellMidA2Inv
  have hinv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy)
  have hθT : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiffAt_fst.comp y hinv
  have hφT : ContDiffAt ℝ ∞ torusThickInvPhi y := (contDiffAt_fst.comp _ contDiffAt_snd).comp y hinv
  have hv : ContDiffAt ℝ ∞ torusThickInvV y := (contDiffAt_snd.comp _ contDiffAt_snd).comp y hinv
  have hnv : ContDiffAt ℝ ∞ (fun z => ‖torusThickInvV z‖) y := hv.norm ℝ (norm_pos_iff.mp hv_pos)
  have hθ_new : ContDiffAt ℝ ∞ (fun z => -(rotAngle2D (-φ_star) (torusThickInvPhi z))) y :=
    ((shell2_contDiff_rotAngle2D_const (-φ_star)).contDiffAt.comp y hφT).neg
  have hφ_new : ContDiffAt ℝ ∞ (fun z => rotAngle2D (-s_star) (‖torusThickInvV z‖⁻¹ • torusThickInvV z)) y :=
    (shell2_contDiff_rotAngle2D_const (-s_star)).contDiffAt.comp y ((hnv.inv hv_pos.ne').smul hv)
  have hneg1 : ContDiffAt ℝ ∞ (fun z => -(torusThickInvTheta z) 1) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hθT).neg
  have harcsin_at : ContDiffAt ℝ ∞ Real.arcsin (-(torusThickInvTheta y) 1) := by
    have ha := abs_lt.mp hθ1
    exact Real.contDiffAt_arcsin (by linarith) (by linarith)
  have harcsin : ContDiffAt ℝ ∞ (fun z => Real.arcsin (-(torusThickInvTheta z) 1)) y :=
    ContDiffAt.comp (g := Real.arcsin) y harcsin_at hneg1
  have hw' : ContDiffAt ℝ ∞ (fun z => (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvTheta z) 1) - τ_star) / ε_t1] : Euc 2)) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hnv.sub contDiffAt_const).div_const ε_t0
    · exact (harcsin.sub contDiffAt_const).div_const ε_t1
  have hw : ContDiffAt ℝ ∞ (fun z => tgReflY2D (!sgn) (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvTheta z) 1) - τ_star) / ε_t1])) y :=
    (shell2_contDiff_tgReflY2D (!sgn)).contDiffAt.comp y hw'
  have hc1 : ContDiffAt ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn) (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvTheta z) 1) - τ_star) / ε_t1])) 0) y :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hw))
  have hc2 : ContDiffAt ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn) (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvTheta z) 1) - τ_star) / ε_t1])) 1) y :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hw))
  exact contDiff_euc2ProdToEuc4.contDiffAt.comp y ((hc1.smul hθ_new).prodMk (hc2.smul hφ_new))

private lemma contDiffAt_extra05E_shellMidB2Inv (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool)
    {y : Euc4} (hy : y ∈ torusThickOpenDom) (hv_pos : 0 < ‖torusThickInvV y‖)
    (hφ1 : |(torusThickInvPhi y) 1| < 1 / 2) :
    ContDiffAt ℝ ∞ (extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) y := by
  unfold extra05E_shellMidB2Inv
  have hinv := contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy)
  have hθT : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiffAt_fst.comp y hinv
  have hφT : ContDiffAt ℝ ∞ torusThickInvPhi y := (contDiffAt_fst.comp _ contDiffAt_snd).comp y hinv
  have hv : ContDiffAt ℝ ∞ torusThickInvV y := (contDiffAt_snd.comp _ contDiffAt_snd).comp y hinv
  have hnv : ContDiffAt ℝ ∞ (fun z => ‖torusThickInvV z‖) y := hv.norm ℝ (norm_pos_iff.mp hv_pos)
  have hθ_new : ContDiffAt ℝ ∞ (fun z => -(rotAngle2D (-φ_star) (torusThickInvTheta z))) y :=
    ((shell2_contDiff_rotAngle2D_const (-φ_star)).contDiffAt.comp y hθT).neg
  have hφ_new : ContDiffAt ℝ ∞ (fun z => rotAngle2D (-s_star) (‖torusThickInvV z‖⁻¹ • (-torusThickInvV z))) y :=
    (shell2_contDiff_rotAngle2D_const (-s_star)).contDiffAt.comp y ((hnv.inv hv_pos.ne').smul hv.neg)
  have hneg1 : ContDiffAt ℝ ∞ (fun z => -(torusThickInvPhi z) 1) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hφT).neg
  have harcsin_at : ContDiffAt ℝ ∞ Real.arcsin (-(torusThickInvPhi y) 1) := by
    have ha := abs_lt.mp hφ1
    exact Real.contDiffAt_arcsin (by linarith) (by linarith)
  have harcsin : ContDiffAt ℝ ∞ (fun z => Real.arcsin (-(torusThickInvPhi z) 1)) y :=
    ContDiffAt.comp (g := Real.arcsin) y harcsin_at hneg1
  have hw' : ContDiffAt ℝ ∞ (fun z => (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvPhi z) 1) - τ_star) / ε_t1] : Euc 2)) y := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact (hnv.sub contDiffAt_const).div_const ε_t0
    · exact (harcsin.sub contDiffAt_const).div_const ε_t1
  have hw : ContDiffAt ℝ ∞ (fun z => tgReflY2D (!sgn) (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvPhi z) 1) - τ_star) / ε_t1])) y :=
    (shell2_contDiff_tgReflY2D (!sgn)).contDiffAt.comp y hw'
  have hc1 : ContDiffAt ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn) (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvPhi z) 1) - τ_star) / ε_t1])) 0) y :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hw))
  have hc2 : ContDiffAt ℝ ∞ (fun z => 1 + (1 / 4 : ℝ) * (tgReflY2D (!sgn) (WithLp.toLp 2
      ![(‖torusThickInvV z‖ - (1 + ε_s)) / ε_t0, (Real.arcsin (-(torusThickInvPhi z) 1) - τ_star) / ε_t1])) 1) y :=
    contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hw))
  exact contDiff_euc2ProdToEuc4.contDiffAt.comp y ((hc1.smul hθ_new).prodMk (hc2.smul hφ_new))

lemma extra05E_shellMidA2_bijective_fderiv {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) := by
  have hd_f : DifferentiableAt ℝ (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z :=
    ((contDiffOn_extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hdom := extra05E_shellMidA2_dom_and_leftInv hp sgn hz
  have hd_g : DifferentiableAt ℝ (extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) :=
    (contDiffAt_extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hdom.1
      (by linarith [hdom.2.1]) hdom.2.2.2.2.1).differentiableAt (by simp)
  have hev : (extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ∘
      extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_swarmParTorusOpenDom.mem_nhds hz] with w hw
    exact (extra05E_shellMidA2_dom_and_leftInv hp sgn hw).2.2.2.2.2
  have hcomp : (fderiv ℝ (extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)).comp
      (fderiv ℝ (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hd_g hd_f, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) :=
    fun u v huv => by
      have h1 := congrArg (fderiv ℝ (extra05E_shellMidA2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
        (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)) huv
      have hu := DFunLike.congr_fun hcomp u
      have hv := DFunLike.congr_fun hcomp v
      simpa using hu.symm.trans (h1.trans hv)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma extra05E_shellMidB2_bijective_fderiv {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    Function.Bijective (fderiv ℝ (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) := by
  have hd_f : DifferentiableAt ℝ (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z :=
    ((contDiffOn_extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn).contDiffAt
      (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
  have hdom := extra05E_shellMidB2_dom_and_leftInv hp sgn hz
  have hd_g : DifferentiableAt ℝ (extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) :=
    (contDiffAt_extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn hdom.1
      (by linarith [hdom.2.1]) hdom.2.2.2.2.1).differentiableAt (by simp)
  have hev : (extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ∘
      extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_swarmParTorusOpenDom.mem_nhds hz] with w hw
    exact (extra05E_shellMidB2_dom_and_leftInv hp sgn hw).2.2.2.2.2
  have hcomp : (fderiv ℝ (extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
      (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)).comp
      (fderiv ℝ (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hd_g hd_f, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z) :=
    fun u v huv => by
      have h1 := congrArg (fderiv ℝ (extra05E_shellMidB2Inv τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn)
        (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z)) huv
      have hu := DFunLike.congr_fun hcomp u
      have hv := DFunLike.congr_fun hcomp v
      simpa using hu.symm.trans (h1.trans hv)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma extra05E_shellMidA2_injOn {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool) :
    Set.InjOn (extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 := (extra05E_shellMidA2_dom_and_leftInv hp sgn hz₁).2.2.2.2.2
  have h2 := (extra05E_shellMidA2_dom_and_leftInv hp sgn hz₂).2.2.2.2.2
  rw [← h1, hEq, h2]

lemma extra05E_shellMidB2_injOn {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool) :
    Set.InjOn (extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) swarmParTorusOpenDom := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 := (extra05E_shellMidB2_dom_and_leftInv hp sgn hz₁).2.2.2.2.2
  have h2 := (extra05E_shellMidB2_dom_and_leftInv hp sgn hz₂).2.2.2.2.2
  rw [← h1, hEq, h2]

/-- Exact evaluation of `extra05E_shellMidA2` at `torusChordMap 0` (independent of `ε_t0, ε_t1, sgn`). -/
lemma extra05E_shellMidA2_at_chord0 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusChordMap 0) =
      torusThickMap (rotAngle2D τ_star torusAntiE0) (rotAngle2D φ_star torusAntiE0)
        ((1 + ε_s) • rotAngle2D s_star torusBaseE0) := by
  have hch0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap torusThickMap
    congr 1
    apply Prod.ext
    · simp [euc4ToEuc2Prod, chordS1, torusBaseE0]
    · simp [euc4ToEuc2Prod, chordS1, torusBaseE0]
  rw [hch0, extra05E_shellMidA2_on_thick _ _ _ _ _ _ sgn norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)]
  have hw0 : tgReflY2D (!sgn) (0 : Euc 2) = 0 := by ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  have hneg : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
  rw [hw0, hneg]; simp

/-- Exact evaluation of `extra05E_shellMidB2` at `torusChordMap 0` (independent of `ε_t0, ε_t1, sgn`). -/
lemma extra05E_shellMidB2_at_chord0 (τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ) (sgn : Bool) :
    extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn (torusChordMap 0) =
      torusThickMap (rotAngle2D φ_star torusAntiE0) (rotAngle2D τ_star torusAntiE0)
        ((1 + ε_s) • rotAngle2D s_star torusAntiE0) := by
  have hch0 : torusChordMap 0 = torusThickMap torusBaseE0 torusBaseE0 0 := by
    unfold torusChordMap torusThickMap
    congr 1
    apply Prod.ext
    · simp [euc4ToEuc2Prod, chordS1, torusBaseE0]
    · simp [euc4ToEuc2Prod, chordS1, torusBaseE0]
  rw [hch0, extra05E_shellMidB2_on_thick _ _ _ _ _ _ sgn norm_torusBaseE0 norm_torusBaseE0 (by simp) (by simp)]
  have hw0 : tgReflY2D (!sgn) (0 : Euc 2) = 0 := by ext i; fin_cases i <;> cases sgn <;> simp [tgReflY2D]
  have hneg : -torusBaseE0 = torusAntiE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
  rw [hw0, hneg]
  have hvv : -(1 + ε_s + ε_t0 * (0 : Euc 2) 0) • rotAngle2D s_star torusBaseE0 =
      (1 + ε_s) • rotAngle2D s_star torusAntiE0 := by
    simp only [PiLp.zero_apply, mul_zero, add_zero, neg_smul, ← smul_neg, ← shell2_rotAngle2D_neg, hneg]
  rw [hvv]; simp

/-- Pairwise disjointness in `torusThickOpenDom` between any two shell-torus images (A/A, B/B, or A/B)
whose shell radii satisfy `ε_t0₁ + ε_t0₂ < |ε_s₁ - ε_s₂|`. -/
lemma extra05E_shellMid2_disj_of_eps_sep
    {τ₁ φ₁ s₁ ε_s1 ε_t01 ε_t11 τ₂ φ₂ s₂ ε_s2 ε_t02 ε_t12 : ℝ}
    (hp₁ : Extra05EShell2Params τ₁ φ₁ s₁ ε_s1 ε_t01 ε_t11)
    (hp₂ : Extra05EShell2Params τ₂ φ₂ s₂ ε_s2 ε_t02 ε_t12)
    (isB₁ isB₂ sgn₁ sgn₂ : Bool)
    (hsep : ε_t01 + ε_t02 < |ε_s1 - ε_s2|) :
    Disjoint
      ((if isB₁ then extra05E_shellMidB2 τ₁ φ₁ s₁ ε_s1 ε_t01 ε_t11 sgn₁
        else extra05E_shellMidA2 τ₁ φ₁ s₁ ε_s1 ε_t01 ε_t11 sgn₁) '' swarmFullThickTorus4D)
      ((if isB₂ then extra05E_shellMidB2 τ₂ φ₂ s₂ ε_s2 ε_t02 ε_t12 sgn₂
        else extra05E_shellMidA2 τ₂ φ₂ s₂ ε_s2 ε_t02 ε_t12 sgn₂) '' swarmFullThickTorus4D) := by
  have hnorm_bounds : ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}
      (hp : Extra05EShell2Params τ φ s ε_s ε_t0 ε_t1) (isB sgn : Bool) {z : Euc4},
      z ∈ swarmFullThickTorus4D →
      let y := (if isB then extra05E_shellMidB2 τ φ s ε_s ε_t0 ε_t1 sgn
                else extra05E_shellMidA2 τ φ s ε_s ε_t0 ε_t1 sgn) z
      |‖torusThickInvV y‖ - (1 + ε_s)| ≤ ε_t0 := by
    intro τ φ s ε_s ε_t0 ε_t1 hp isB sgn z hz
    rcases hz with ⟨θ, φ', w, hθ1, hφ1, hw_le, rfl⟩
    have hw0_le : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw_le
    have hw1_le : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw_le
    have hwf0 : |(tgReflY2D (!sgn) w) 0| ≤ 1 := by
      have : (tgReflY2D (!sgn) w) 0 = w 0 := by cases sgn <;> simp [tgReflY2D]
      rwa [this]
    have hrad := hp.rad_bounds (hwf0.trans_lt (by norm_num))
    set r := 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0
    have hr_pos : 0 < r := by linarith [hrad.1]
    have hv_abs : |r - (1 + ε_s)| ≤ ε_t0 := by
      dsimp [r]; rw [show 1 + ε_s + ε_t0 * (tgReflY2D (!sgn) w) 0 - (1 + ε_s) =
        ε_t0 * (tgReflY2D (!sgn) w) 0 by ring, abs_mul, abs_of_pos hp.hεt0_pos]
      nlinarith [hp.hεt0_pos]
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      rw [extra05E_shellMidA2_on_thick _ _ _ _ _ _ sgn hθ1 hφ1 (hw0_le.trans_lt (by norm_num)) (hw1_le.trans_lt (by norm_num))]
      set v_in := r • rotAngle2D s φ'
      have hvn : ‖v_in‖ = r := by
        dsimp [v_in]; rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ1, mul_one]
      have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in 0).trans_eq hvn).trans_lt (by linarith [hrad.2.2])
      have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in 1).trans_eq hvn).trans_lt (by linarith [hrad.2.2])
      obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_neg, hθ1]) hv0 hv1
      rw [k3, hvn]; exact hv_abs
    · dsimp only [↓reduceIte]
      rw [extra05E_shellMidB2_on_thick _ _ _ _ _ _ sgn hθ1 hφ1 (hw0_le.trans_lt (by norm_num)) (hw1_le.trans_lt (by norm_num))]
      set v_in := -(r • rotAngle2D s φ')
      have hvn : ‖v_in‖ = r := by
        dsimp [v_in]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotAngle2D, hφ1, mul_one]
      have hv0 : |v_in 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in 0).trans_eq hvn).trans_lt (by linarith [hrad.2.2])
      have hv1 : |v_in 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v_in 1).trans_eq hvn).trans_lt (by linarith [hrad.2.2])
      have hneg : -(r • rotAngle2D s φ') = -r • rotAngle2D s φ' := by rw [neg_smul]
      rw [← hneg]
      obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
        (by rw [norm_rotAngle2D, norm_neg, hθ1]) (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv0 hv1
      rw [k3, hvn]; exact hv_abs
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  have hb₁ := hnorm_bounds hp₁ isB₁ sgn₁ hz₁
  have hb₂ := hnorm_bounds hp₂ isB₂ sgn₂ hz₂
  rw [hEq] at hb₂
  have h1 := abs_le.mp hb₁
  have h2 := abs_le.mp hb₂
  rcases le_or_gt ε_s1 ε_s2 with hle | hgt
  · rw [abs_of_nonpos (by linarith)] at hsep; linarith
  · rw [abs_of_pos (by linarith)] at hsep; linarith

end AnisotropicShellMid

/-! ## Section 2: Stage-1 Lifted Shell-Torus Threshold & Disjointness -/

section Stage1LiftedShell

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Compact away-from-puncture region of `modelPuncturedTorus4D` where `θ 0 ≤ -1/2` (Case A) or
`φ 0 ≤ -1/2` (Case B): strictly disjoint from `torusPuncturedBdry` (`‖(θ, φ) - (e₀, e₀)‖ = 1/4`)! -/
def extra05E_torusAwayCompact (isB : Bool) : Set Euc4 :=
  {z ∈ modelPuncturedTorus4D |
    if isB then (torusThickInvPhi z) 0 ≤ -(1 / 2 : ℝ)
    else (torusThickInvTheta z) 0 ≤ -(1 / 2 : ℝ)}

lemma isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hP_cl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
       ((continuous_const.add (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
            (continuous_subtype_val.comp continuous_snd)))).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  exact (hP_cl.isCompact.prod isCompact_univ).image hcont

lemma extra05E_torusAwayCompact_isCompact (isB : Bool) :
    IsCompact (extra05E_torusAwayCompact isB) := by
  have hsub : modelPuncturedTorus4D ⊆ torusThickOpenDom := fun z hz => by
    rcases hz with ⟨⟨⟨θ, φ⟩, w⟩, _, rfl⟩
    have hw : ‖(w : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hw0 : |(w : Euc 2) 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans hw).trans_lt (by norm_num)
    have hw1 : |(w : Euc 2) 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans hw).trans_lt (by norm_num)
    exact (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hw0 hw1).2.2.2
  have hcont_inv : ContinuousOn (fun z =>
      if isB then (torusThickInvPhi z) 0 else (torusThickInvTheta z) 0) modelPuncturedTorus4D := by
    have hinv := contDiffOn_torusThickInv.continuousOn.mono hsub
    cases isB
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst).comp_continuousOn hinv
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_fst.comp continuous_snd)).comp_continuousOn hinv
  have hcl : IsClosed (extra05E_torusAwayCompact isB) := by
    have h1 := hcont_inv.preimage_isClosed_of_isClosed isCompact_modelPuncturedTorus4D.isClosed
      (isClosed_Iic (a := -(1 / 2 : ℝ)))
    simpa [extra05E_torusAwayCompact] using h1
  exact isCompact_modelPuncturedTorus4D.of_isClosed_subset hcl Set.inter_subset_left

/-- Every point of `extra05E_shellMidA2/B2 '' swarmFullThickTorus4D` sits within Euclidean distance
`≤ 2 * ε_s` of `extra05E_torusAwayCompact isB`! -/
lemma extra05E_shellMid2_mem_thickening_away
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
    (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (isB sgn : Bool)
    {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    (if isB then extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
     else extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn) z ∈
      Metric.thickening (2 * ε_s) (extra05E_torusAwayCompact isB) := by
  rcases hz with ⟨θ, φ, w, hθ1, hφ1, hw_le, rfl⟩
  have hw0_le : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw_le
  have hw1_le : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw_le
  set wf := tgReflY2D (!sgn) w
  have hwf0 : |wf 0| ≤ 1 := by
    have : wf 0 = w 0 := by cases sgn <;> simp [wf, tgReflY2D]
    rwa [this]
  have hwf1 : |wf 1| ≤ 1 := by
    have : |wf 1| = |w 1| := by cases sgn <;> simp [wf, tgReflY2D]
    rwa [this]
  have hrad := hp.rad_bounds (hwf0.trans_lt (by norm_num))
  have hang := hp.ang_bounds (hwf1.trans_lt (by norm_num))
  set r := 1 + ε_s + ε_t0 * wf 0
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (τ_star + ε_t1 * wf 1) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := τ_star + ε_t1 * wf 1)
    have ha := abs_lt.mp hang
    nlinarith
  have hanti_mem : ∀ a : ℝ, |a| < 1 / 8 →
      (rotAngle2D a torusAntiE0) 0 ≤ -(1 / 2 : ℝ) ∧
      ‖rotAngle2D a torusAntiE0 - torusBaseE0‖ ^ 2 ≥ 1 := by
    intro a ha
    have hc : (1 / 2 : ℝ) ≤ Real.cos a := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := a)
      have ha' := abs_lt.mp ha; nlinarith
    have h0 : (rotAngle2D a torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
      rw [rotAngle2D_torusAntiE0]; simp; linarith
    have hsub0 : |(rotAngle2D a torusAntiE0 - torusBaseE0) 0| ≥ 3 / 2 := by
      rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]
      simp [torusBaseE0]
      rw [abs_of_neg (by linarith)]; linarith
    have hn : ‖rotAngle2D a torusAntiE0 - torusBaseE0‖ ≥ 3 / 2 := by
      have h := PiLp.norm_apply_le (rotAngle2D a torusAntiE0 - torusBaseE0) (0 : Fin 2)
      rw [Real.norm_eq_abs] at h; linarith
    exact ⟨h0, by nlinarith⟩
  have hdist_thick : ∀ (Θ Φ u_unit : Euc 2), ‖Θ‖ = 1 → ‖Φ‖ = 1 → ‖u_unit‖ = 1 →
      dist (torusThickMap Θ Φ (r • u_unit)) (torusThickMap Θ Φ u_unit) < 2 * ε_s := by
    intro Θ Φ u_unit hΘ hΦ hu
    rw [dist_eq_norm]
    have hsq : ‖torusThickMap Θ Φ (r • u_unit) - torusThickMap Θ Φ u_unit‖ ^ 2 =
        ((1 / 4 : ℝ) * (r - 1) * u_unit 0) ^ 2 + ((1 / 4 : ℝ) * (r - 1) * u_unit 1) ^ 2 := by
      have hdiff : torusThickMap Θ Φ (r • u_unit) - torusThickMap Θ Φ u_unit =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (r - 1) * u_unit 0) • Θ,
            ((1 / 4 : ℝ) * (r - 1) * u_unit 1) • Φ) := by
        unfold torusThickMap
        ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
      rw [hdiff, v0_euc4_norm_sq_split]
      have h1 : euc4FstCLM (euc2ProdToEuc4 (((1 / 4 : ℝ) * (r - 1) * u_unit 0) • Θ,
          ((1 / 4 : ℝ) * (r - 1) * u_unit 1) • Φ)) = ((1 / 4 : ℝ) * (r - 1) * u_unit 0) • Θ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h2 : euc4SndCLM (euc2ProdToEuc4 (((1 / 4 : ℝ) * (r - 1) * u_unit 0) • Θ,
          ((1 / 4 : ℝ) * (r - 1) * u_unit 1) • Φ)) = ((1 / 4 : ℝ) * (r - 1) * u_unit 1) • Φ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [h1, h2, norm_smul, norm_smul, hΘ, hΦ, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
    have hu_sq : u_unit 0 ^ 2 + u_unit 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hsq2 : ‖torusThickMap Θ Φ (r • u_unit) - torusThickMap Θ Φ u_unit‖ ^ 2 =
        ((1 / 4 : ℝ) * (r - 1)) ^ 2 := by
      rw [hsq]
      calc ((1 / 4 : ℝ) * (r - 1) * u_unit 0) ^ 2 + ((1 / 4 : ℝ) * (r - 1) * u_unit 1) ^ 2
          = ((1 / 4 : ℝ) * (r - 1)) ^ 2 * (u_unit 0 ^ 2 + u_unit 1 ^ 2) := by ring
        _ = ((1 / 4 : ℝ) * (r - 1)) ^ 2 := by rw [hu_sq, mul_one]
    have hr1_lt : r - 1 < 2 * ε_s := by linarith [hrad.2.1]
    have hr1_pos : 0 < r - 1 := by linarith [hrad.1]
    nlinarith [norm_nonneg (torusThickMap Θ Φ (r • u_unit) - torusThickMap Θ Φ u_unit), hp.hεs0]
  cases isB
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [extra05E_shellMidA2_on_thick _ _ _ _ _ _ sgn hθ1 hφ1
      (hw0_le.trans_lt (by norm_num)) (hw1_le.trans_lt (by norm_num))]
    set Θ : BoundaryS1 := ⟨rotAngle2D (τ_star + ε_t1 * wf 1) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    set Φ : BoundaryS1 := ⟨rotAngle2D φ_star (-θ),
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_neg, hθ1])⟩
    set u_unit : ClosedD2 := ⟨rotAngle2D s_star φ,
      mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, hφ1])⟩
    have hmem_away : torusThickMap Θ.1 Φ.1 u_unit.1 ∈ extra05E_torusAwayCompact false := by
      have hΘp := hanti_mem (τ_star + ε_t1 * wf 1) hang
      refine ⟨⟨((Θ, Φ), u_unit), ⟨?_, Set.mem_univ _⟩, rfl⟩, ?_⟩
      · change (1 / 16 : ℝ) ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2
        linarith [sq_nonneg ‖Φ.1 - torusBaseE0‖, hΘp.2]
      · dsimp only [Bool.false_eq_true, ↓reduceIte]
        have hu1 : ‖u_unit.1‖ = 1 := by rw [norm_rotAngle2D, hφ1]
        have hu0 : |u_unit.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_unit.1 0).trans_eq hu1).trans_lt (by norm_num)
        have hu1' : |u_unit.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_unit.1 1).trans_eq hu1).trans_lt (by norm_num)
        obtain ⟨k1, _, _, _⟩ := torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ)
          (norm_eq_one_of_boundaryS1 Φ) hu0 hu1'
        rw [k1]; exact hΘp.1
    exact Metric.mem_thickening_iff.mpr ⟨torusThickMap Θ.1 Φ.1 u_unit.1, hmem_away,
      hdist_thick Θ.1 Φ.1 u_unit.1 (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ)
        (by rw [norm_rotAngle2D, hφ1])⟩
  · dsimp only [↓reduceIte]
    rw [extra05E_shellMidB2_on_thick _ _ _ _ _ _ sgn hθ1 hφ1
      (hw0_le.trans_lt (by norm_num)) (hw1_le.trans_lt (by norm_num))]
    set Θ : BoundaryS1 := ⟨rotAngle2D φ_star (-θ),
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_neg, hθ1])⟩
    set Φ : BoundaryS1 := ⟨rotAngle2D (τ_star + ε_t1 * wf 1) torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    set u_unit : ClosedD2 := ⟨-(rotAngle2D s_star φ),
      mem_closedBall_zero_iff.mpr (by rw [norm_neg, norm_rotAngle2D, hφ1])⟩
    have hmem_away : torusThickMap Θ.1 Φ.1 u_unit.1 ∈ extra05E_torusAwayCompact true := by
      have hΦp := hanti_mem (τ_star + ε_t1 * wf 1) hang
      refine ⟨⟨((Θ, Φ), u_unit), ⟨?_, Set.mem_univ _⟩, rfl⟩, ?_⟩
      · change (1 / 16 : ℝ) ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2
        linarith [sq_nonneg ‖Θ.1 - torusBaseE0‖, hΦp.2]
      · dsimp only [↓reduceIte]
        have hu1 : ‖u_unit.1‖ = 1 := by rw [norm_neg, norm_rotAngle2D, hφ1]
        have hu0 : |u_unit.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_unit.1 0).trans_eq hu1).trans_lt (by norm_num)
        have hu1' : |u_unit.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u_unit.1 1).trans_eq hu1).trans_lt (by norm_num)
        obtain ⟨_, k2, _, _⟩ := torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ)
          (norm_eq_one_of_boundaryS1 Φ) hu0 hu1'
        rw [k2]; exact hΦp.1
    have heq : -r • rotAngle2D s_star φ = r • u_unit.1 := by dsimp [u_unit]; rw [smul_neg, neg_smul]
    rw [heq]
    exact Metric.mem_thickening_iff.mpr ⟨torusThickMap Θ.1 Φ.1 u_unit.1, hmem_away,
      hdist_thick Θ.1 Φ.1 u_unit.1 (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ)
        (by rw [norm_neg, norm_rotAngle2D, hφ1])⟩

/-- **Stage-1 Lifted Shell-Torus Master Threshold (`extra05E_stage1Shell_threshold`)**:
Given ANY Stage-1 torus chart `(G, UG)` (`ContMDiffOn ∞`, bijective 4D `fderiv`, injective on
`modelPuncturedTorus4D`), ANY closed obstacle `Z_cl` disjoint from `G '' extra05E_torusAwayCompact isB`,
and ANY control target `(r, R_target)` strictly containing `G '' modelPuncturedTorus4D` (via
`HasControlDiameter r R_tight` with `R_tight < R_target` — or direct `HasControlDiameter r R_target`),
produces a single threshold `ε_0 > 0` such that for ALL admissible `(τ_star, φ_star, s_star, ε_s, ε_t0, ε_t1)`
with `ε_s < ε_0`:
1. `shellMid '' swarmFullThickTorus4D ⊆ V_inj ⊆ UG` (where `G` is globally injective on `V_inj`),
2. `G ∘ shellMid` is `ContMDiffOn ∞`, bijective 4D `fderiv`, injective on `swarmFullThickTorus4D`,
3. `(G ∘ shellMid) '' swarmFullThickTorus4D` is **100% DISJOINT** from `G '' modelPuncturedTorus4D`,
4. `(G ∘ shellMid) '' swarmFullThickTorus4D` is **100% DISJOINT** from `Z_cl`, and
5. `HasControlDiameter r R_target ((G ∘ shellMid) '' swarmFullThickTorus4D)`! -/
theorem extra05E_stage1Shell_threshold
    {r : M → HalfLine} (hr : Continuous r) {R_target : ControlRadius}
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG) (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG) (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    (isB : Bool)
    {Z_cl : Set M} (hZ_cl : IsClosed Z_cl)
    (hZ_disj : Disjoint (G '' extra05E_torusAwayCompact isB) Z_cl)
    (hG_small : HasControlDiameter r R_target (G '' extra05E_torusAwayCompact isB)) :
    ∃ (ε_0 : ℝ) (V_inj : Set Euc4),
      0 < ε_0 ∧ ε_0 ≤ 1 / 64 ∧
      IsOpen V_inj ∧ modelPuncturedTorus4D ⊆ V_inj ∧ V_inj ⊆ UG ∧ Set.InjOn G V_inj ∧
      ∀ {τ_star φ_star s_star ε_s ε_t0 ε_t1 : ℝ}
        (hp : Extra05EShell2Params τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool),
        ε_s < ε_0 →
        let S := if isB then extra05E_shellMidB2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
                 else extra05E_shellMidA2 τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
        let U_dom := swarmParTorusOpenDom ∩ S ⁻¹' V_inj
        IsOpen U_dom ∧
        swarmFullThickTorus4D ⊆ U_dom ∧
        S '' swarmFullThickTorus4D ⊆ V_inj ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ S) U_dom ∧
        (∀ z ∈ U_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 ((G ∘ S) z) ∘ (G ∘ S)) z)) ∧
        Set.InjOn (G ∘ S) swarmFullThickTorus4D ∧
        Disjoint ((G ∘ S) '' swarmFullThickTorus4D) (G '' modelPuncturedTorus4D) ∧
        Disjoint ((G ∘ S) '' swarmFullThickTorus4D) Z_cl ∧
        HasControlDiameter r R_target ((G ∘ S) '' swarmFullThickTorus4D) := by
  classical
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open isCompact_modelPuncturedTorus4D hG_dom hG_cd hG_bij hG_inj
  let V_inj : Set Euc4 := Metric.thickening r_inj modelPuncturedTorus4D
  have hV_open : IsOpen V_inj := Metric.isOpen_thickening
  have hMod_V : modelPuncturedTorus4D ⊆ V_inj := Metric.self_subset_thickening hr_inj0 _
  let K_aw : Set Euc4 := extra05E_torusAwayCompact isB
  have hKaw_cpt : IsCompact K_aw := extra05E_torusAwayCompact_isCompact isB
  have hKaw_sub : K_aw ⊆ V_inj := fun _ hz => hMod_V hz.1
  -- Open subset `W_Z ⊆ V_inj` avoiding `Z_cl`:
  let W_Z : Set Euc4 := V_inj ∩ G ⁻¹' Z_clᶜ
  have hWZ_open : IsOpen W_Z :=
    (hG_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hV_open hZ_cl.isOpen_compl
  have hKaw_WZ : K_aw ⊆ W_Z := fun z hz =>
    ⟨hKaw_sub hz, Set.disjoint_left.mp hZ_disj ⟨z, hz, rfl⟩⟩
  obtain ⟨r_Z, hrZ0, hrZ_sub⟩ := hKaw_cpt.exists_thickening_subset_open hWZ_open hKaw_WZ
  -- Open thickening preserving `HasControlDiameter r R_target`:
  have hGKaw_cpt : IsCompact (G '' K_aw) :=
    hKaw_cpt.image_of_continuousOn (hG_cd.continuousOn.mono (hKaw_sub.trans hr_inj_sub))
  have hR_open : IsOpen {p : M × M | dist (r p.1) (r p.2) < R_target (r p.1)} :=
    isOpen_lt ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
      (R_target.continuous_toFun.comp (hr.comp continuous_fst))
  -- Uniform distance margin on `K_aw` inside `W_Z`:
  have hCtrl_ex : ∃ r_c : ℝ, 0 < r_c ∧ r_c ≤ r_Z ∧
      HasControlDiameter r R_target (G '' Metric.thickening r_c K_aw) := by
    by_cases hne : K_aw.Nonempty
    · have hprod_cpt : IsCompact (K_aw ×ˢ K_aw) := hKaw_cpt.prod hKaw_cpt
      let U_c : Set (Euc4 × Euc4) :=
        (W_Z ×ˢ W_Z) ∩ (fun p : Euc4 × Euc4 => (G p.1, G p.2)) ⁻¹'
          {p : M × M | dist (r p.1) (r p.2) < R_target (r p.1)}
      have hG_W : ContinuousOn G W_Z := hG_cd.continuousOn.mono (Set.inter_subset_left.trans hr_inj_sub)
      have hUc_open : IsOpen U_c :=
        (hG_W.prodMap hG_W).isOpen_inter_preimage (hWZ_open.prod hWZ_open) hR_open
      have hprod_sub : K_aw ×ˢ K_aw ⊆ U_c := fun p hp =>
        ⟨⟨hKaw_WZ hp.1, hKaw_WZ hp.2⟩, hG_small (G p.1) ⟨p.1, hp.1, rfl⟩ (G p.2) ⟨p.2, hp.2, rfl⟩⟩
      obtain ⟨δ_c, hδc0, hδc_sub⟩ := hprod_cpt.exists_thickening_subset_open hUc_open hprod_sub
      refine ⟨min r_Z δ_c, lt_min hrZ0 hδc0, min_le_left _ _, ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      obtain ⟨kx, hkx, hdx⟩ := Metric.mem_thickening_iff.mp hx
      obtain ⟨ky, hky, hdy⟩ := Metric.mem_thickening_iff.mp hy
      have hxy : (x, y) ∈ Metric.thickening δ_c (K_aw ×ˢ K_aw) :=
        Metric.mem_thickening_iff.mpr ⟨(kx, ky), ⟨hkx, hky⟩, by
          rw [Prod.dist_eq]
          exact max_lt (hdx.trans_le (min_le_right _ _)) (hdy.trans_le (min_le_right _ _))⟩
      exact (hδc_sub hxy).2
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_Z, hrZ0, le_rfl, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk, _⟩ := Metric.mem_thickening_iff.mp hx
      rw [hne] at hk; exact hk.elim
  obtain ⟨r_c, hrc0, hrc_le, hrc_ctrl⟩ := hCtrl_ex
  let ε_0 : ℝ := min (1 / 64) (r_c / 2)
  refine ⟨ε_0, V_inj, lt_min (by norm_num) (half_pos hrc0), min_le_left _ _,
    hV_open, hMod_V, hr_inj_sub, hr_inj, fun hp sgn hεs_lt => ?_⟩
  have h2ε : 2 * _ < r_c := by
    have h1 := hεs_lt.trans_le (min_le_right _ _); linarith
  set S := if isB then extra05E_shellMidB2 _ _ _ _ _ _ sgn else extra05E_shellMidA2 _ _ _ _ _ _ sgn
  have hS_cd : ContDiffOn ℝ ∞ S torusThickOpenDom := by
    dsimp only [S]; cases isB
    · exact contDiffOn_extra05E_shellMidA2 _ _ _ _ _ _ sgn
    · exact contDiffOn_extra05E_shellMidB2 _ _ _ _ _ _ sgn
  have hS_thick : S '' swarmFullThickTorus4D ⊆ Metric.thickening r_c K_aw := by
    rintro _ ⟨z, hz, rfl⟩
    have hm := extra05E_shellMid2_mem_thickening_away hp isB sgn hz
    exact Metric.thickening_subset_of_subset r_c Subset.rfl
      (Metric.thickening_mono h2ε.le K_aw hm)
  have hS_WZ : S '' swarmFullThickTorus4D ⊆ W_Z :=
    hS_thick.trans ((Metric.thickening_mono hrc_le K_aw).trans hrZ_sub)
  have hS_V : S '' swarmFullThickTorus4D ⊆ V_inj := hS_WZ.trans Set.inter_subset_left
  let U_dom : Set Euc4 := swarmParTorusOpenDom ∩ S ⁻¹' V_inj
  have hUdom_open : IsOpen U_dom :=
    (hS_cd.continuousOn.mono (fun _ hz => hz.1)).isOpen_inter_preimage isOpen_swarmParTorusOpenDom hV_open
  have hFull_sub : swarmFullThickTorus4D ⊆ U_dom := fun z hz =>
    ⟨swarmFullThickTorus4D_subset_openDom hz, hS_V ⟨z, hz, rfl⟩⟩
  have hGS_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (G ∘ S) U_dom :=
    (hG_cd.mono hr_inj_sub).comp ((hS_cd.mono (fun _ hz => hz.1.1)).contMDiffOn) fun _ hz => hz.2
  have hGS_bij : ∀ z ∈ U_dom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((G ∘ S) z) ∘ (G ∘ S)) z) := fun z hz => by
    have hSz_V : S z ∈ V_inj := hz.2
    have hSz_UG : S z ∈ UG := hr_inj_sub hSz_V
    have hG_at : DifferentiableAt ℝ (chartAt Euc4 (G (S z)) ∘ G) (S z) := by
      have hch := contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G (S z)))
      have hmd := (hch.contMDiffAt (chartAt Euc4 (G (S z)) |>.open_source.mem_nhds
        (mem_chart_source Euc4 (G (S z))))).comp (S z) (hG_cd.contMDiffAt (hUG_open.mem_nhds hSz_UG))
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hS_at : DifferentiableAt ℝ S z :=
      (hS_cd.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)).differentiableAt (by simp)
    have hcomp : fderiv ℝ ((chartAt Euc4 (G (S z)) ∘ G) ∘ S) z =
        (fderiv ℝ (chartAt Euc4 (G (S z)) ∘ G) (S z)).comp (fderiv ℝ S z) :=
      (hG_at.hasFDerivAt.comp z hS_at.hasFDerivAt).fderiv
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G (S z)) ∘ G) ∘ S) z)
    rw [hcomp]
    have hS_bij : Function.Bijective (fderiv ℝ S z) := by
      dsimp only [S]; cases isB
      · exact extra05E_shellMidA2_bijective_fderiv hp sgn hz.1
      · exact extra05E_shellMidB2_bijective_fderiv hp sgn hz.1
    exact (hG_bij (S z) hSz_UG).comp hS_bij
  have hGS_inj : Set.InjOn (G ∘ S) swarmFullThickTorus4D := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have hS_eq : S z₁ = S z₂ := hr_inj (hS_V ⟨z₁, hz₁, rfl⟩) (hS_V ⟨z₂, hz₂, rfl⟩) hEq
    have hS_inj : Set.InjOn S swarmParTorusOpenDom := by
      dsimp only [S]; cases isB
      · exact extra05E_shellMidA2_injOn hp sgn
      · exact extra05E_shellMidB2_injOn hp sgn
    exact hS_inj (swarmFullThickTorus4D_subset_openDom hz₁) (swarmFullThickTorus4D_subset_openDom hz₂) hS_eq
  have hGS_disj_mod : Disjoint ((G ∘ S) '' swarmFullThickTorus4D) (G '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hS_eq : S z₁ = z₂ := hr_inj (hS_V ⟨z₁, hz₁, rfl⟩) (hMod_V hz₂) hEq.symm
    have hgt1 : 1 < ‖torusThickInvV (S z₁)‖ := by
      have hz₁' := swarmFullThickTorus4D_subset_openDom hz₁
      dsimp only [S]; cases isB
      · exact (extra05E_shellMidA2_dom_and_leftInv hp sgn hz₁').2.1
      · exact (extra05E_shellMidB2_dom_and_leftInv hp sgn hz₁').2.1
    rcases hz₂ with ⟨⟨⟨θ, φ⟩, w⟩, _, rfl⟩
    have hw_le : ‖(w : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
    have hw0 : |(w : Euc 2) 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans hw_le).trans_lt (by norm_num)
    have hw1 : |(w : Euc 2) 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans hw_le).trans_lt (by norm_num)
    obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 θ)
      (norm_eq_one_of_boundaryS1 φ) hw0 hw1
    rw [hS_eq, k3] at hgt1
    linarith
  have hGS_disj_Z : Disjoint ((G ∘ S) '' swarmFullThickTorus4D) Z_cl := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hZ
    exact (hS_WZ ⟨z, hz, rfl⟩).2 hZ
  have hGS_small : HasControlDiameter r R_target ((G ∘ S) '' swarmFullThickTorus4D) := by
    rw [Set.image_comp]
    exact hrc_ctrl.mono (Set.image_mono hS_thick)
  exact ⟨hUdom_open, hFull_sub, hS_V, hGS_cd, hGS_bij, hGS_inj, hGS_disj_mod, hGS_disj_Z, hGS_small⟩

end Stage1LiftedShell

/-! ## Section 3: Unified Boundary-Collar 4D IFT Pullback & Exact Hit Readout -/

section UnifiedCollarPullback

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: 2D unit-circle normalization `u ↦ ‖u‖⁻¹ • u` is `C^∞` on `{u ≠ 0}`. -/
private lemma contDiffAt_unitNorm2D {u : Euc 2} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Euc 2 => ‖x‖⁻¹ • x) u :=
  ((contDiffAt_id.norm ℝ hu).inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id

/-- Parameterized outer-shell point in `torusThickOpenDom` around `torusBasisBMap` (`isB = true`) or
`torusBasisAMap` (`isB = false`):
- `isB = true`:  `torusThickMap (rotAngle2D τ (-e₀)) (‖u‖⁻¹ • u) ((1 + δ_v) • rotAngle2D s (-e₀))`
- `isB = false`: `torusThickMap (‖u‖⁻¹ • u) (rotAngle2D τ (-e₀)) ((1 + δ_v) • rotAngle2D s (+e₀))`
At `‖u‖ = 1, δ_v = 0`, equals `torusBasisBMap (u, (8 τ, 8 s))` / `torusBasisAMap (u, (8 τ, 8 s))`! -/
def extra05E_collarShellPt (isB : Bool) (u : Euc 2) (τ s δ_v : ℝ) : Euc4 :=
  if isB then
    torusThickMap (rotAngle2D τ torusAntiE0) (‖u‖⁻¹ • u) ((1 + δ_v) • rotAngle2D s torusAntiE0)
  else
    torusThickMap (‖u‖⁻¹ • u) (rotAngle2D τ torusAntiE0) ((1 + δ_v) • rotAngle2D s torusBaseE0)

lemma extra05E_collarShellPt_at_zero (isB : Bool) {u : ClosedD2} (hu : (u : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1)
    {τ s : ℝ} (hτ : |8 * τ| ≤ 1 / 2) (hs : |8 * s| ≤ 1 / 2) :
    let w : ClosedD2 := ⟨WithLp.toLp 2 ![8 * τ, 8 * s], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have h1 := abs_le.mp hτ; have h2 := abs_le.mp hs; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]⟩
    extra05E_collarShellPt isB u.1 τ s 0 =
      if isB then torusBasisBMap ⟨(u, w), hu⟩ else torusBasisAMap ⟨(u, w), hu⟩ := by
  intro w
  have hu1 : ‖(u : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hw0 : (w : Euc 2) 0 / 8 = τ := by simp [w]; ring
  have hw1 : (w : Euc 2) 1 / 8 = s := by simp [w]; ring
  unfold extra05E_collarShellPt
  cases isB
  · simp [torusBasisAMap, hu1, hw0, hw1]
  · simp [torusBasisBMap, hu1, hw0, hw1]

lemma contDiffAt_extra05E_collarShellPt (isB : Bool) {u : Euc 2} (hu : u ≠ 0) (τ s δ_v : ℝ) :
    ContDiffAt ℝ ∞ (fun p : Euc 2 × ℝ × ℝ × ℝ => extra05E_collarShellPt isB p.1 p.2.1 p.2.2.1 p.2.2.2)
      (u, τ, s, δ_v) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : Euc 2 × ℝ × ℝ × ℝ => ‖p.1‖⁻¹ • p.1) (u, τ, s, δ_v) :=
    (contDiffAt_unitNorm2D hu).comp _ contDiffAt_fst
  have hτ : ContDiffAt ℝ ∞ (fun p : Euc 2 × ℝ × ℝ × ℝ => p.2.1) (u, τ, s, δ_v) :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun p : Euc 2 × ℝ × ℝ × ℝ => p.2.2.1) (u, τ, s, δ_v) :=
    (contDiffAt_fst.comp _ contDiffAt_snd).comp _ contDiffAt_snd
  have hδ : ContDiffAt ℝ ∞ (fun p : Euc 2 × ℝ × ℝ × ℝ => p.2.2.2) (u, τ, s, δ_v) :=
    (contDiffAt_snd.comp _ contDiffAt_snd).comp _ contDiffAt_snd
  have hanti : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusAntiE0) := shell2_contDiff_rotAngle2D_anti
  have hbase : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => -(rotAngle2D t torusAntiE0) := by
      funext t; rw [← shell2_rotAngle2D_neg]
      have : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
      rw [this]
    rw [hEq]; exact hanti.neg
  have hmk : ∀ (Θ Φ V : (Euc 2 × ℝ × ℝ × ℝ) → Euc 2),
      ContDiffAt ℝ ∞ Θ (u, τ, s, δ_v) → ContDiffAt ℝ ∞ Φ (u, τ, s, δ_v) → ContDiffAt ℝ ∞ V (u, τ, s, δ_v) →
      ContDiffAt ℝ ∞ (fun p => torusThickMap (Θ p) (Φ p) (V p)) (u, τ, s, δ_v) := by
    intro Θ Φ V hΘ hΦ hV
    unfold torusThickMap
    have hc1 := contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp _ hV))
    have hc2 := contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp _ hV))
    exact contDiff_euc2ProdToEuc4.contDiffAt.comp _ ((hc1.smul hΘ).prodMk (hc2.smul hΦ))
  unfold extra05E_collarShellPt
  cases isB
  · exact hmk _ _ _ h1 (hanti.contDiffAt.comp _ hτ)
      ((contDiffAt_const.add hδ).smul (hbase.contDiffAt.comp _ hs))
  · exact hmk _ _ _ (hanti.contDiffAt.comp _ hτ) h1
      ((contDiffAt_const.add hδ).smul (hanti.contDiffAt.comp _ hs))

/-- Helper: given an injective `C^∞` immersion `F : Euc4 → M` on open `V_F`, its set-theoretic inverse
`invFunOn F V_F` composed with another `C^∞` map `G : Euc4 → M` is `ContDiffAt ℝ ∞` at every `z ∈ UG`
with `G z ∈ F '' V_F`! -/
private lemma contDiffAt_invFunOn_comp
    {F G : Euc4 → M} {V_F UG : Set Euc4}
    (hVF_open : IsOpen V_F) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V_F)
    (hF_bij : ∀ w ∈ V_F, Function.Bijective (fderiv ℝ (chartAt Euc4 (F w) ∘ F) w))
    (hF_inj : Set.InjOn F V_F)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    {z₀ : Euc4} (hz₀ : z₀ ∈ UG) {w₀ : Euc4} (hw₀ : w₀ ∈ V_F) (hEq : F w₀ = G z₀) :
    ContDiffAt ℝ ∞ (Function.invFunOn F V_F ∘ G) z₀ ∧
    (Function.invFunOn F V_F ∘ G) z₀ = w₀ ∧
    (∀ᶠ z in 𝓝 z₀, G z ∈ F '' V_F ∧ F ((Function.invFunOn F V_F ∘ G) z) = G z ∧
      (Function.invFunOn F V_F ∘ G) z ∈ V_F) := by
  let e := chartAt Euc4 (F w₀)
  have hFw_src : F w₀ ∈ e.source := mem_chart_source Euc4 (F w₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F w₀))
  have hfF : ContDiffAt ℝ ∞ (e ∘ F) w₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFw_src)).comp w₀ (hF_cd.contMDiffAt (hVF_open.mem_nhds hw₀)))
  have hfG : ContDiffAt ℝ ∞ (e ∘ G) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hEq ▸ hFw_src))).comp z₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hz₀)))
  let LF : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) w₀).toLinearMap (hF_bij w₀ hw₀)).toContinuousLinearEquiv
  have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) w₀ := by
    have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) w₀ := by ext v; rfl
    rw [this]; exact hfF.hasStrictFDerivAt (by simp)
  let phF := hfF.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
  have hw₀_ph : w₀ ∈ phF.source := hfF.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
  have hph_symm_cd : ContDiffAt ℝ ∞ phF.symm (e (F w₀)) :=
    hfF.contDiffAt_symm_toOpenPartialHomeomorph hLF_st.hasFDerivAt (by simp)
  have hloc_cd : ContDiffAt ℝ ∞ (phF.symm ∘ e ∘ G) z₀ := by
    have heq0 : (e ∘ G) z₀ = e (F w₀) := congrArg e hEq.symm
    exact (heq0 ▸ hph_symm_cd).comp z₀ hfG
  have hcont_G : ContinuousAt G z₀ := (hG_cd.contMDiffAt (hUG_open.mem_nhds hz₀)).continuousAt
  have hcont_eG : ContinuousAt (e ∘ G) z₀ := hfG.continuousAt
  have hcont_loc : ContinuousAt (phF.symm ∘ e ∘ G) z₀ := hloc_cd.continuousAt
  have hloc_z0 : (phF.symm ∘ e ∘ G) z₀ = w₀ := by
    change phF.symm (e (G z₀)) = w₀
    rw [← hEq]
    have h1 : phF w₀ = e (F w₀) := rfl
    rw [← h1]
    exact phF.left_inv hw₀_ph
  have hnhds : ∀ᶠ z in 𝓝 z₀, G z ∈ e.source ∧ e (G z) ∈ phF.target ∧
      (phF.symm ∘ e ∘ G) z ∈ V_F ∧ (phF.symm ∘ e ∘ G) z ∈ phF.source ∧
      F ((phF.symm ∘ e ∘ G) z) ∈ e.source := by
    have h1 : ∀ᶠ z in 𝓝 z₀, G z ∈ e.source :=
      hcont_G.eventually (e.open_source.mem_nhds (hEq ▸ hFw_src))
    have h2 : ∀ᶠ z in 𝓝 z₀, e (G z) ∈ phF.target :=
      hcont_eG.eventually (phF.open_target.mem_nhds (by
        change e (G z₀) ∈ phF.target; rw [← hEq]
        exact phF.map_source hw₀_ph))
    have h3 : ∀ᶠ z in 𝓝 z₀, (phF.symm ∘ e ∘ G) z ∈ V_F :=
      hcont_loc.eventually (hVF_open.mem_nhds (hloc_z0.symm ▸ hw₀))
    have h4 : ∀ᶠ z in 𝓝 z₀, (phF.symm ∘ e ∘ G) z ∈ phF.source :=
      hcont_loc.eventually (phF.open_source.mem_nhds (hloc_z0.symm ▸ hw₀_ph))
    have hF_cont_w0 : ContinuousAt F w₀ := (hF_cd.contMDiffAt (hVF_open.mem_nhds hw₀)).continuousAt
    have h5 : ∀ᶠ z in 𝓝 z₀, F ((phF.symm ∘ e ∘ G) z) ∈ e.source :=
      (hF_cont_w0.comp (hloc_z0.symm ▸ hcont_loc)).eventually (e.open_source.mem_nhds (by
        change F ((phF.symm ∘ e ∘ G) z₀) ∈ e.source; rw [hloc_z0]; exact hFw_src))
    filter_upwards [h1, h2, h3, h4, h5] with z a b c d f using ⟨a, b, c, d, f⟩
  have hF_of_loc : ∀ᶠ z in 𝓝 z₀, F ((phF.symm ∘ e ∘ G) z) = G z ∧ (phF.symm ∘ e ∘ G) z ∈ V_F := by
    filter_upwards [hnhds] with z ⟨hz_src, hz_tgt, hz_VF, _, hz_Fsrc⟩
    have heF : e (F ((phF.symm ∘ e ∘ G) z)) = e (G z) := by
      change phF (phF.symm (e (G z))) = e (G z)
      exact phF.right_inv hz_tgt
    exact ⟨e.injOn hz_Fsrc hz_src heF, hz_VF⟩
  have hEq_ev : (Function.invFunOn F V_F ∘ G) =ᶠ[𝓝 z₀] (phF.symm ∘ e ∘ G) := by
    filter_upwards [hF_of_loc] with z ⟨hFz, hwV⟩
    have hmem : G z ∈ F '' V_F := ⟨(phF.symm ∘ e ∘ G) z, hwV, hFz⟩
    have hinv_mem : Function.invFunOn F V_F (G z) ∈ V_F := Function.invFunOn_mem hmem
    have hinv_eq : F (Function.invFunOn F V_F (G z)) = G z := Function.invFunOn_eq hmem
    exact hF_inj hinv_mem hwV (hinv_eq.trans hFz.symm)
  refine ⟨hloc_cd.congr_of_eventuallyEq hEq_ev, ?_, ?_⟩
  · exact hEq_ev.self_of_nhds.trans hloc_z0
  · filter_upwards [hF_of_loc, hEq_ev] with z ⟨hFz, hwV⟩ hEqz
    refine ⟨⟨(phF.symm ∘ e ∘ G) z, hwV, hFz⟩, ?_, ?_⟩
    · rw [hEqz]; exact hFz
    · rw [hEqz]; exact hwV

/-- Helper: `fderiv ℝ (fun z => ‖torusThickInvV z‖) (torusThickMap θ φ v) ≠ 0` when `‖θ‖ = ‖φ‖ = 1`
and `0 < ‖v‖`, `|v 0| < 2`, `|v 1| < 2`. -/
private lemma fderiv_norm_torusThickInvV_ne_zero
    {θ φ v : Euc 2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv_pos : 0 < ‖v‖)
    (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    fderiv ℝ (fun z => ‖torusThickInvV z‖) (torusThickMap θ φ v) ≠ 0 := by
  intro hzero
  let γ : ℝ → Euc4 := fun t => torusThickMap θ φ ((1 + t) • v)
  have hγ0 : γ 0 = torusThickMap θ φ v := by simp [γ]
  have hγ_cd : ContDiff ℝ ∞ γ := by
    unfold γ torusThickMap
    have hc1 : ContDiff ℝ ∞ (fun t : ℝ => 1 + (1 / 4 : ℝ) * ((1 + t) * v 0)) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_const.add contDiff_id).mul contDiff_const))
    have hc2 : ContDiff ℝ ∞ (fun t : ℝ => 1 + (1 / 4 : ℝ) * ((1 + t) * v 1)) :=
      contDiff_const.add (contDiff_const.mul ((contDiff_const.add contDiff_id).mul contDiff_const))
    exact contDiff_euc2ProdToEuc4.comp ((hc1.smul contDiff_const).prodMk (hc2.smul contDiff_const))
  obtain ⟨_, _, hv_inv, hdom⟩ := torusThickInv_leftInverse_open hθ hφ hv0 hv1
  have hnorm_cd : ContDiffAt ℝ ∞ (fun z => ‖torusThickInvV z‖) (torusThickMap θ φ v) := by
    have hv_cd : ContDiffAt ℝ ∞ torusThickInvV (torusThickMap θ φ v) :=
      (contDiffAt_snd.comp _ contDiffAt_snd).comp _
        (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom))
    exact hv_cd.norm ℝ (by rw [hv_inv]; exact norm_pos_iff.mp hv_pos)
  have hcomp_eq : (fun t => ‖torusThickInvV (γ t)‖) =ᶠ[𝓝 (0 : ℝ)] fun t => (1 + t) * ‖v‖ := by
    have hopen : IsOpen {t : ℝ | 0 < 1 + t ∧ |((1 + t) • v) 0| < 2 ∧ |((1 + t) • v) 1| < 2} :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
        ((isOpen_lt ((continuous_const.add continuous_id).mul continuous_const).abs continuous_const).inter
         (isOpen_lt ((continuous_const.add continuous_id).mul continuous_const).abs continuous_const))
    have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 < 1 + t ∧ |((1 + t) • v) 0| < 2 ∧ |((1 + t) • v) 1| < 2} := by
      simp [hv0, hv1]
    filter_upwards [hopen.mem_nhds h0_mem] with t ht
    obtain ⟨_, _, kt, _⟩ := torusThickInv_leftInverse_open hθ hφ ht.2.1 ht.2.2
    change ‖torusThickInvV (torusThickMap θ φ ((1 + t) • v))‖ = (1 + t) * ‖v‖
    rw [kt, norm_smul, Real.norm_of_nonneg ht.1.le]
  have hd_lhs : HasDerivAt (fun t => ‖torusThickInvV (γ t)‖) 0 0 := by
    have h1 := (hnorm_cd.differentiableAt (by simp)).hasFDerivAt
    have h2 := (hγ_cd.differentiable (by simp) 0).hasDerivAt
    rw [hγ0, hzero] at h1
    have h3 := h1.comp_hasDerivAt 0 h2
    simpa using h3
  have hd_rhs : HasDerivAt (fun t => (1 + t) * ‖v‖) ‖v‖ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) * ‖v‖) ((0 + 1) * ‖v‖) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))).mul_const ‖v‖
    simpa using h1
  have h0eq : (0 : ℝ) = ‖v‖ := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hcomp_eq)
  linarith

/-- Helper: `attachingRegion` is connected (image of `S¹ × ClosedD2`), so any continuous nonvanishing
real function on `attachingRegion` has constant sign! -/
private lemma isPreconnected_attachingRegion_prod :
    IsPreconnected (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
  have hS1 : IsPreconnected (Metric.sphere (0 : Euc 2) 1) := by
    have hEq : Metric.sphere (0 : Euc 2) 1 = Set.range (fun t : ℝ => rotAngle2D t torusBaseE0) := by
      ext u; constructor
      · intro hu
        have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hu1
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simpa [Real.norm_eq_abs, sq_abs] using h
        refine ⟨Complex.arg (⟨u 0, u 1⟩ : ℂ), ?_⟩
        have hz_norm : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]; dsimp only
          rw [show u 0 * u 0 + u 1 * u 1 = 1 by nlinarith, Real.sqrt_one]
        ext i; fin_cases i
        · simp [rotAngle2D, torusBaseE0]
          have hc := Complex.cos_arg (show (⟨u 0, u 1⟩ : ℂ) ≠ 0 by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm)
          rw [hz_norm, div_one] at hc; exact hc
        · simp [rotAngle2D, torusBaseE0]
          have hs := Complex.sin_arg (⟨u 0, u 1⟩ : ℂ)
          rw [hz_norm, div_one] at hs; exact hs
      · rintro ⟨t, rfl⟩
        rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]
    rw [hEq]
    have hcont : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
      have h1 : (fun t : ℝ => rotAngle2D t torusBaseE0) = fun t => -(rotAngle2D t torusAntiE0) := by
        funext t; rw [← shell2_rotAngle2D_neg]
        have : -torusAntiE0 = torusBaseE0 := by ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]
        rw [this]
      rw [h1]; exact shell2_contDiff_rotAngle2D_anti.continuous.neg
    exact isPreconnected_univ.image _ hcont.continuousOn
  have hD2 : IsPreconnected (Metric.closedBall (0 : Euc 2) 1) :=
    (convex_closedBall (0 : Euc 2) 1).isPreconnected
  exact hS1.prod hD2

/-- Helper: given `C_cap` agreeing with `G ∘ (if isB then torusBasisBMap else torusBasisAMap)` on
`attachingRegion` and avoiding `G '' modelPuncturedTorus4D` on `core '' OpenD2`, the outward radial
derivative `∂/∂r (‖torusThickInvV (G⁻¹ (C_cap (r • u, w)))‖)|_{r=1}` is STRICTLY NEGATIVE at every
`(u, w) ∈ S¹ × ClosedD2`! -/
private lemma collar_radial_deriv_neg
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {G : Euc4 → M} {UG V_G : Set Euc4}
    (hUG_open : IsOpen UG) (hVG_open : IsOpen V_G) (hVG_sub : V_G ⊆ UG)
    (hMod_VG : modelPuncturedTorus4D ⊆ V_G)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_inj : Set.InjOn G V_G)
    (isB : Bool)
    (C_cap : SmoothCap4D b)
    (hAgree : ∀ p : attachingRegion,
      C_cap.disc.framing p.1 = G (if isB then torusBasisBMap p else torusBasisAMap p))
    (hOpenDisj : Disjoint (C_cap.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (G '' modelPuncturedTorus4D)) :
    let H : Euc4 → Euc4 := Function.invFunOn G V_G ∘ C_cap.disc.extMap
    (∀ p : attachingRegion,
      ContDiffAt ℝ ∞ H (handleToEuc4 p.1) ∧
      Function.Bijective (fderiv ℝ H (handleToEuc4 p.1)) ∧
      H (handleToEuc4 p.1) = (if isB then torusBasisBMap p else torusBasisAMap p) ∧
      (∀ᶠ z in 𝓝 (handleToEuc4 p.1), G (H z) = C_cap.disc.extMap z ∧ H z ∈ V_G) ∧
      fderiv ℝ (fun z => ‖torusThickInvV (H z)‖) (handleToEuc4 p.1)
        (euc2ProdToEuc4 (p.1.1.1, 0)) < 0) := by
  intro H
  -- Step 1: Verify `ContDiffAt`, `Bijective fderiv`, and `H = basisMap` at every `p : attachingRegion`.
  have hBas_mem : ∀ p : attachingRegion,
      (if isB then torusBasisBMap p else torusBasisAMap p) ∈ modelPuncturedTorus4D ∧
      (if isB then torusBasisBMap p else torusBasisAMap p) ∈ torusThickOpenDom := fun p => by
    have hanti_far : ∀ t : ℝ, |t| ≤ 1 / 8 → ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 ≥ 1 := by
      intro t ht
      have hc : (1 / 2 : ℝ) ≤ Real.cos t := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
        have ha := abs_le.mp ht; nlinarith
      have hsub0 : |(rotAngle2D t torusAntiE0 - torusBaseE0) 0| ≥ 3 / 2 := by
        rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]; simp [torusBaseE0]
        rw [abs_of_neg (by linarith)]; linarith
      have hn : ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ≥ 3 / 2 := by
        have h := PiLp.norm_apply_le (rotAngle2D t torusAntiE0 - torusBaseE0) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; linarith
      nlinarith
    have hv0_le : |(p.1.2 : Euc 2) 0 / 8| ≤ 1 / 8 := by
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
      set Θ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
      set Φ : BoundaryS1 := ⟨rotAngle2D (p.1.2.1 0 / 8) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      set w : ClosedD2 := ⟨rotAngle2D (p.1.2.1 1 / 8) torusBaseE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hw1 : ‖w.1‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hw0' : |w.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans_eq hw1).trans_lt (by norm_num)
      have hw1' : |w.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans_eq hw1).trans_lt (by norm_num)
      refine ⟨⟨((Θ, Φ), w), ⟨?_, Set.mem_univ _⟩, rfl⟩,
        (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hw0' hw1').2.2.2⟩
      change (1 / 16 : ℝ) ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2
      linarith [sq_nonneg ‖Θ.1 - torusBaseE0‖, hanti_far _ hv0_le]
    · dsimp only [↓reduceIte, torusBasisBMap]
      set Θ : BoundaryS1 := ⟨rotAngle2D (p.1.2.1 0 / 8) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      set Φ : BoundaryS1 := ⟨p.1.1.1, p.2⟩
      set w : ClosedD2 := ⟨rotAngle2D (p.1.2.1 1 / 8) torusAntiE0,
        mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hw1 : ‖w.1‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hw0' : |w.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans_eq hw1).trans_lt (by norm_num)
      have hw1' : |w.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans_eq hw1).trans_lt (by norm_num)
      refine ⟨⟨((Θ, Φ), w), ⟨?_, Set.mem_univ _⟩, rfl⟩,
        (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hw0' hw1').2.2.2⟩
      change (1 / 16 : ℝ) ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2
      linarith [sq_nonneg ‖Φ.1 - torusBaseE0‖, hanti_far _ hv0_le]
  have hH_loc : ∀ p : attachingRegion,
      ContDiffAt ℝ ∞ H (handleToEuc4 p.1) ∧
      Function.Bijective (fderiv ℝ H (handleToEuc4 p.1)) ∧
      H (handleToEuc4 p.1) = (if isB then torusBasisBMap p else torusBasisAMap p) ∧
      (∀ᶠ z in 𝓝 (handleToEuc4 p.1), G (H z) = C_cap.disc.extMap z ∧ H z ∈ V_G) := fun p => by
    have hEq : G (if isB then torusBasisBMap p else torusBasisAMap p) = C_cap.disc.extMap (handleToEuc4 p.1) := by
      rw [C_cap.disc.extMap_eq p.1, hAgree p]
    obtain ⟨hcd, heq_val, hev⟩ := contDiffAt_invFunOn_comp hVG_open isOpen_univ
      (hG_cd.mono hVG_sub) (fun w hw => hG_bij w (hVG_sub hw)) hG_inj
      C_cap.disc.contMDiff_extMap.contMDiffOn (Set.mem_univ _) (hMod_VG (hBas_mem p).1) hEq
    have hbij : Function.Bijective (fderiv ℝ H (handleToEuc4 p.1)) := by
      let e := chartAt Euc4 (C_cap.disc.extMap (handleToEuc4 p.1))
      have hsrc : C_cap.disc.extMap (handleToEuc4 p.1) ∈ e.source := mem_chart_source Euc4 _
      have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
      have hG_at : DifferentiableAt ℝ (e ∘ G) (H (handleToEuc4 p.1)) := by
        have hmd := (he_on.contMDiffAt (e.open_source.mem_nhds (by rw [heq_val, hEq]; exact hsrc))).comp
          (H (handleToEuc4 p.1)) (hG_cd.contMDiffAt (hUG_open.mem_nhds (hVG_sub (hMod_VG (heq_val ▸ (hBas_mem p).1)))))
        exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
      have hH_at : DifferentiableAt ℝ H (handleToEuc4 p.1) := hcd.differentiableAt (by simp)
      have hcomp_ev : ((e ∘ G) ∘ H) =ᶠ[𝓝 (handleToEuc4 p.1)] (e ∘ C_cap.disc.extMap) := by
        filter_upwards [hev] with z hz; change e (G (H z)) = e (C_cap.disc.extMap z); rw [hz.2.1]
      have hfd_eq : (fderiv ℝ (e ∘ G) (H (handleToEuc4 p.1))).comp (fderiv ℝ H (handleToEuc4 p.1)) =
          fderiv ℝ (e ∘ C_cap.disc.extMap) (handleToEuc4 p.1) := by
        rw [← fderiv_comp (handleToEuc4 p.1) hG_at hH_at, hcomp_ev.fderiv_eq]
      have hG_b : Function.Bijective (fderiv ℝ (e ∘ G) (H (handleToEuc4 p.1))) := by
        have heqG : G (H (handleToEuc4 p.1)) = C_cap.disc.extMap (handleToEuc4 p.1) := by rw [heq_val, hEq]
        have hb := hG_bij (H (handleToEuc4 p.1)) (hVG_sub (hMod_VG (heq_val ▸ (hBas_mem p).1)))
        simpa only [e, ← heqG] using hb
      have hC_b := C_cap.bij_fderiv p.1
      have hinj : Function.Injective (fderiv ℝ H (handleToEuc4 p.1)) := fun x y hxy => by
        apply hC_b.1
        have := congrArg (fderiv ℝ (e ∘ G) (H (handleToEuc4 p.1))) hxy
        simpa [← hfd_eq] using this
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine ⟨hcd, hbij, heq_val, ?_⟩
    filter_upwards [hev] with z hz using ⟨hz.2.1, hz.2.2⟩
  -- Step 2: `ρ(z) := ‖torusThickInvV (H z)‖` is `C^∞` near `attachingRegion`, equals `1` on `attachingRegion`,
  -- and has nonvanishing radial derivative EVERYWHERE on `attachingRegion`!
  let ρ : Euc4 → ℝ := fun z => ‖torusThickInvV (H z)‖
  have hρ_cd : ∀ p : attachingRegion, ContDiffAt ℝ ∞ ρ (handleToEuc4 p.1) := fun p => by
    have hH := hH_loc p
    have hinv_cd : ContDiffAt ℝ ∞ torusThickInvV (H (handleToEuc4 p.1)) :=
      (contDiffAt_snd.comp _ contDiffAt_snd).comp _
        (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hH.2.2.1.symm ▸ (hBas_mem p).2)))
    have hnorm1 : ‖torusThickInvV (H (handleToEuc4 p.1))‖ = 1 := by
      rw [hH.2.2.1]
      cases isB
      · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
        set w := rotAngle2D (p.1.2.1 1 / 8) torusBaseE0
        have hw1 : ‖w‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_eq hw1).trans_lt (by norm_num)
        have hw1' : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans_eq hw1).trans_lt (by norm_num)
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp p.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hw0 hw1'
        rw [k3, hw1]
      · dsimp only [↓reduceIte, torusBasisBMap]
        set w := rotAngle2D (p.1.2.1 1 / 8) torusAntiE0
        have hw1 : ‖w‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_eq hw1).trans_lt (by norm_num)
        have hw1' : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans_eq hw1).trans_lt (by norm_num)
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p.2) hw0 hw1'
        rw [k3, hw1]
    exact (hinv_cd.comp _ hH.1).norm ℝ (by rw [← norm_ne_zero_iff, hnorm1]; norm_num)
  have hρ_on_att : ∀ p : attachingRegion, ρ (handleToEuc4 p.1) = 1 := fun p => by
    dsimp only [ρ]; rw [(hH_loc p).2.2.1]
    cases isB
    · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
      set w := rotAngle2D (p.1.2.1 1 / 8) torusBaseE0
      have hw1 : ‖w‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
      have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_eq hw1).trans_lt (by norm_num)
      have hw1' : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans_eq hw1).trans_lt (by norm_num)
      obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp p.2)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) hw0 hw1'
      rw [k3, hw1]
    · dsimp only [↓reduceIte, torusBasisBMap]
      set w := rotAngle2D (p.1.2.1 1 / 8) torusAntiE0
      have hw1 : ‖w‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
      have hw0 : |w 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans_eq hw1).trans_lt (by norm_num)
      have hw1' : |w 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans_eq hw1).trans_lt (by norm_num)
      obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p.2) hw0 hw1'
      rw [k3, hw1]
  -- Nonvanishing of radial derivative `fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (p.1.1.1, 0)) ≠ 0`:
  have hrad_ne : ∀ p : attachingRegion,
      fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (p.1.1.1, 0)) ≠ 0 := fun p hzero => by
    have hρ_diff : DifferentiableAt ℝ ρ (handleToEuc4 p.1) := (hρ_cd p).differentiableAt (by simp)
    -- Tangent vector 1: `u⊥ = rotAngle2D (π/2) u` via `t ↦ (rotAngle2D t u, w)`:
    let u := p.1.1.1
    let w := p.1.2.1
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    let u_perp : Euc 2 := WithLp.toLp 2 ![-u 1, u 0]
    have htan_u : fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (u_perp, 0)) = 0 := by
      let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (rotAngle2D t u, w)
      have hγ0 : γ 0 = handleToEuc4 p.1 := by simp [γ, rotAngle2D_zero, handleToEuc4, u, w]
      have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (u_perp, 0)) 0 := by
        have hrot_d : HasDerivAt (fun t => rotAngle2D t u) u_perp 0 := by
          have hpi : HasDerivAt (fun t : ℝ => fun i : Fin 2 => rotAngle2D t u i)
              (fun i : Fin 2 => u_perp i) 0 := by
            rw [hasDerivAt_pi]; intro i; fin_cases i
            · simp only [rotAngle2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, u_perp]
              have h1 := ((Real.hasDerivAt_cos 0).mul_const (u 0)).sub ((Real.hasDerivAt_sin 0).mul_const (u 1))
              simpa using h1
            · simp only [rotAngle2D, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, u_perp]
              have h1 := ((Real.hasDerivAt_sin 0).mul_const (u 0)).add ((Real.hasDerivAt_cos 0).mul_const (u 1))
              simpa using h1
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
        have hpr := hrot_d.prodMk (hasDerivAt_const (0 : ℝ) w)
        simpa [γ] using euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 hpr
      have hconst : (fun t => ρ (γ t)) = fun _ => (1 : ℝ) := funext fun t => by
        let q : attachingRegion := ⟨(⟨rotAngle2D t u, mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, hu1])⟩, p.1.2),
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, hu1])⟩
        exact hρ_on_att q
      have h1 := (hγ0 ▸ hρ_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_d
      rw [hconst] at h1
      exact h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    -- Tangent vectors 2 & 3: `(0, e₀)` and `(0, e₁)` (for `‖w‖ < 1` directly, and for `‖w‖ = 1` by continuity!):
    have htan_w : ∀ (i : Fin 2), ‖w‖ < 1 →
        fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)) = 0 := fun i hw_lt => by
      let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u, w + t • EuclideanSpace.single i 1)
      have hγ0 : γ 0 = handleToEuc4 p.1 := by simp [γ, handleToEuc4, u, w]
      have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)) 0 := by
        have hw_d : HasDerivAt (fun t : ℝ => w + t • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) w).add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
        simpa [γ] using euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk hw_d)
      have hev : (fun t => ρ (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hw_lt)] with t ht
        have ht' : |t| < 1 - ‖w‖ := by simpa [Real.dist_eq] using ht
        have hwn : ‖w + t • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
          calc ‖w + t • EuclideanSpace.single i (1 : ℝ)‖
              ≤ ‖w‖ + ‖t • EuclideanSpace.single i (1 : ℝ)‖ := norm_add_le _ _
            _ = ‖w‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_single]; simp
            _ ≤ 1 := by linarith
        let q : attachingRegion := ⟨(p.1.1, ⟨w + t • EuclideanSpace.single i 1, mem_closedBall_zero_iff.mpr hwn⟩), p.2⟩
        exact hρ_on_att q
      have h1 := ((hγ0 ▸ hρ_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_d).congr_of_eventuallyEq hev
      exact h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have htan_w_all : ∀ i : Fin 2,
        fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)) = 0 := fun i => by
      by_cases hw_lt : ‖w‖ < 1
      · exact htan_w i hw_lt
      · -- Approximate `w` by `(1 - 1/(n+2)) • w` (strictly inside `OpenD2`) using continuity of `fderiv ℝ ρ`!
        have hcont_fd : ContinuousAt (fun z => fderiv ℝ ρ z (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)))
            (handleToEuc4 p.1) := by
          have hfd_c : ContinuousAt (fderiv ℝ ρ) (handleToEuc4 p.1) :=
            (hρ_cd p).continuousAt_fderiv (by simp)
          exact (ContinuousLinearMap.apply ℝ ℝ (euc2ProdToEuc4 (0, EuclideanSpace.single i 1))).continuous.continuousAt.comp hfd_c
        let seq : ℕ → Euc4 := fun n => euc2ProdToEuc4 (u, (1 - 1 / ((n : ℝ) + 2)) • w)
        have hseq_tend : Tendsto seq atTop (𝓝 (handleToEuc4 p.1)) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
            have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
            simpa using tendsto_const_nhds.sub h0
          have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • w) atTop (𝓝 w) := by
            simpa using h1.smul_const w
          simpa [seq, handleToEuc4, u, w] using euc2ProdToEuc4CLM.continuous.continuousAt.tendsto.comp
            (tendsto_const_nhds.prodMk_nhds h2)
        have hseq_zero : ∀ n : ℕ, fderiv ℝ ρ (seq n) (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)) = 0 := fun n => by
          have hc0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            linarith
          have hc1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith
          have hwn : ‖(1 - 1 / ((n : ℝ) + 2)) • w‖ < 1 := by
            rw [norm_smul, Real.norm_of_nonneg hc0]
            have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
            nlinarith [norm_nonneg w]
          let q : attachingRegion := ⟨(p.1.1, ⟨(1 - 1 / ((n : ℝ) + 2)) • w, mem_closedBall_zero_iff.mpr hwn.le⟩), p.2⟩
          -- Repeat the same curve derivative for `q`:
          have hρq_diff : DifferentiableAt ℝ ρ (handleToEuc4 q.1) := (hρ_cd q).differentiableAt (by simp)
          let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (u, q.1.2.1 + t • EuclideanSpace.single i 1)
          have hγ0 : γ 0 = handleToEuc4 q.1 := by simp [γ, handleToEuc4, q, u]
          have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)) 0 := by
            have hw_d : HasDerivAt (fun t : ℝ => q.1.2.1 + t • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i (1 : ℝ)) 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) q.1.2.1).add ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ)))
            simpa [γ] using euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) u).prodMk hw_d)
          have hev : (fun t => ρ (γ t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.mpr hwn)] with t ht
            have ht' : |t| < 1 - ‖q.1.2.1‖ := by simpa [Real.dist_eq, q] using ht
            have hwn' : ‖q.1.2.1 + t • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
              calc ‖q.1.2.1 + t • EuclideanSpace.single i (1 : ℝ)‖
                  ≤ ‖q.1.2.1‖ + ‖t • EuclideanSpace.single i (1 : ℝ)‖ := norm_add_le _ _
                _ = ‖q.1.2.1‖ + |t| := by rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_single]; simp
                _ ≤ 1 := by linarith
            let q' : attachingRegion := ⟨(p.1.1, ⟨q.1.2.1 + t • EuclideanSpace.single i 1, mem_closedBall_zero_iff.mpr hwn'⟩), p.2⟩
            exact hρ_on_att q'
          have h1 := ((hγ0 ▸ hρq_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_d).congr_of_eventuallyEq hev
          exact h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
        have htend0 : Tendsto (fun n => fderiv ℝ ρ (seq n) (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)))
            atTop (𝓝 (fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (0, EuclideanSpace.single i 1)))) :=
          hcont_fd.tendsto.comp hseq_tend
        have hconst0 : (fun n => fderiv ℝ ρ (seq n) (euc2ProdToEuc4 (0, EuclideanSpace.single i 1))) = fun _ => 0 :=
          funext hseq_zero
        rw [hconst0] at htend0
        exact (tendsto_nhds_unique htend0 tendsto_const_nhds).symm
    -- Since `{euc2ProdToEuc4 (u, 0), euc2ProdToEuc4 (u_perp, 0), euc2ProdToEuc4 (0, e₀), euc2ProdToEuc4 (0, e₁)}`
    -- spans `Euc4`, `fderiv ℝ ρ (handleToEuc4 p.1) = 0`!
    have hρ_fd_zero : fderiv ℝ ρ (handleToEuc4 p.1) = 0 := by
      ext v
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have h := congrArg (· ^ 2) hu1
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      let a := v 0 * u 0 + v 1 * u 1
      let b := -v 0 * u 1 + v 1 * u 0
      have hv_decomp : v = a • euc2ProdToEuc4 (u, 0) + b • euc2ProdToEuc4 (u_perp, 0) +
          v 2 • euc2ProdToEuc4 (0, EuclideanSpace.single 0 1) +
          v 3 • euc2ProdToEuc4 (0, EuclideanSpace.single 1 1) := by
        ext i; fin_cases i
        · simp [a, b, u_perp, euc2ProdToEuc4, EuclideanSpace.single_apply]; nlinarith
        · simp [a, b, u_perp, euc2ProdToEuc4, EuclideanSpace.single_apply]; nlinarith
        · simp [a, b, u_perp, euc2ProdToEuc4, EuclideanSpace.single_apply]
        · simp [a, b, u_perp, euc2ProdToEuc4, EuclideanSpace.single_apply]
      rw [hv_decomp]
      simp [map_add, map_smul, hzero, htan_u, htan_w_all 0, htan_w_all 1]
    -- Contradiction with `fderiv ℝ (‖torusThickInvV ·‖) ≠ 0` and bijectivity of `fderiv ℝ H`!
    have hH := hH_loc p
    have hnorm_cd : ContDiffAt ℝ ∞ (fun z => ‖torusThickInvV z‖) (H (handleToEuc4 p.1)) := by
      have hinv_cd : ContDiffAt ℝ ∞ torusThickInvV (H (handleToEuc4 p.1)) :=
        (contDiffAt_snd.comp _ contDiffAt_snd).comp _
          (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds (hH.2.2.1.symm ▸ (hBas_mem p).2)))
      exact hinv_cd.norm ℝ (by rw [← norm_ne_zero_iff]; exact (hρ_on_att p).symm ▸ one_ne_zero)
    have hcomp : fderiv ℝ ρ (handleToEuc4 p.1) =
        (fderiv ℝ (fun z => ‖torusThickInvV z‖) (H (handleToEuc4 p.1))).comp
          (fderiv ℝ H (handleToEuc4 p.1)) :=
      ((hnorm_cd.differentiableAt (by simp)).hasFDerivAt.comp _ (hH.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hnz : fderiv ℝ (fun z => ‖torusThickInvV z‖) (H (handleToEuc4 p.1)) ≠ 0 := by
      rw [hH.2.2.1]; cases isB
      · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
        set w0 := rotAngle2D (p.1.2.1 1 / 8) torusBaseE0
        have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        exact fderiv_norm_torusThickInvV_ne_zero (mem_sphere_zero_iff_norm.mp p.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [hw1]; norm_num)
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
      · dsimp only [↓reduceIte, torusBasisBMap]
        set w0 := rotAngle2D (p.1.2.1 1 / 8) torusAntiE0
        have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        exact fderiv_norm_torusThickInvV_ne_zero (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp p.2) (by rw [hw1]; norm_num)
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
    apply hnz; ext y
    obtain ⟨x, rfl⟩ := hH.2.1.2 y
    have h0 := DFunLike.congr_fun (hρ_fd_zero.symm.trans hcomp) x
    simpa using h0.symm
  -- Step 3: Check negative sign at ONE point `p₀ = (torusAntiE0, 0)` using `hOpenDisj`!
  let p₀ : attachingRegion :=
    ⟨(⟨torusAntiE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusAntiE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩),
     mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  have hrad_neg_p0 : fderiv ℝ ρ (handleToEuc4 p₀.1) (euc2ProdToEuc4 (p₀.1.1.1, 0)) < 0 := by
    refine lt_of_le_of_ne ?_ (hrad_ne p₀)
    -- For `r` slightly `< 1`, `ρ (r • u₀, 0) > 1 = ρ (u₀, 0)`!
    let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (r • torusAntiE0, 0)
    have hγ1 : γ 1 = handleToEuc4 p₀.1 := by simp [γ, handleToEuc4, p₀]
    have hγ_d : HasDerivAt γ (euc2ProdToEuc4 (p₀.1.1.1, 0)) 1 := by
      have h1 : HasDerivAt (fun r : ℝ => r • torusAntiE0) torusAntiE0 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const torusAntiE0
      simpa [γ, p₀] using euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 1 (h1.prodMk (hasDerivAt_const (1 : ℝ) (0 : Euc 2)))
    have hcomp_d : HasDerivAt (fun r => ρ (γ r))
        (fderiv ℝ ρ (handleToEuc4 p₀.1) (euc2ProdToEuc4 (p₀.1.1.1, 0))) 1 :=
      (hγ1 ▸ (hρ_cd p₀).differentiableAt (by simp).hasFDerivAt).comp_hasDerivAt 1 hγ_d
    have hgt1_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 1 < ρ (γ r) := by
      have hH0 := hH_loc p₀
      have hbas0 : H (handleToEuc4 p₀.1) = torusThickMap torusAntiE0 torusAntiE0
          (if isB then torusAntiE0 else torusBaseE0) := by
        rw [hH0.2.2.1]; cases isB <;> simp [torusBasisAMap, torusBasisBMap, p₀, rotAngle2D_zero]
      have hfar0 : 1 < ‖torusThickInvTheta (H (handleToEuc4 p₀.1)) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (H (handleToEuc4 p₀.1)) - torusBaseE0‖ ^ 2 := by
        rw [hbas0]
        have h1 : |((if isB then torusAntiE0 else torusBaseE0) : Euc 2) 0| < 2 := by
          cases isB <;> simp [torusAntiE0, torusBaseE0]
        have h2 : |((if isB then torusAntiE0 else torusBaseE0) : Euc 2) 1| < 2 := by
          cases isB <;> simp [torusAntiE0, torusBaseE0]
        obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open norm_torusAntiE0 norm_torusAntiE0 h1 h2
        rw [k1, k2]
        have hsq : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
        linarith
      have hcont_γ : Continuous γ :=
        euc2ProdToEuc4CLM.continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
      have hcont_Hγ : ContinuousAt (H ∘ γ) 1 :=
        (hH0.1.continuousAt.comp (hγ1.symm ▸ hcont_γ.continuousAt))
      have hdom_ev : ∀ᶠ r in 𝓝 (1 : ℝ), H (γ r) ∈ torusThickOpenDom ∧
          G (H (γ r)) = C_cap.disc.extMap (γ r) ∧ H (γ r) ∈ V_G ∧
          (1 / 16 : ℝ) ≤ ‖torusThickInvTheta (H (γ r)) - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi (H (γ r)) - torusBaseE0‖ ^ 2 := by
        have h1 := hcont_Hγ.eventually (isOpen_torusThickOpenDom.mem_nhds (by
          change H (γ 1) ∈ torusThickOpenDom; rw [hγ1, hH0.2.2.1]; exact (hBas_mem p₀).2))
        have h2 := (hγ1.symm ▸ hcont_γ.continuousAt).eventually hH0.2.2.2
        have h3 : ContinuousAt (fun r => ‖torusThickInvTheta (H (γ r)) - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi (H (γ r)) - torusBaseE0‖ ^ 2) 1 := by
          have hinv_c : ContinuousAt (fun z => (torusThickInvTheta z, torusThickInvPhi z)) (H (γ 1)) :=
            ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp_continuousOn
              contDiffOn_torusThickInv.continuousOn).continuousAt
                (isOpen_torusThickOpenDom.mem_nhds (by rw [hγ1, hH0.2.2.1]; exact (hBas_mem p₀).2))
          have hc := hinv_c.comp hcont_Hγ
          exact (((continuous_fst.sub continuous_const).norm.pow 2).add
            ((continuous_snd.sub continuous_const).norm.pow 2)).continuousAt.comp hc
        have h4 := h3.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds (by
          change (1 / 16 : ℝ) < _; rw [hγ1]; linarith))
        filter_upwards [h1, h2, h4] with r a b c using ⟨a, b.1, b.2, c.le⟩
      have hIoo_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 :=
        (nhdsWithin_le_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds zero_lt_one)).and
          self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds hdom_ev, hIoo_ev] with r ⟨hdomr, hGr, _, hfarr⟩ ⟨hr0, hr1⟩
      by_contra hle
      push Not at hle
      -- If `‖torusThickInvV (H (γ r))‖ ≤ 1`, then `H (γ r) ∈ modelPuncturedTorus4D`, contradicting `hOpenDisj`!
      obtain ⟨hθ1, hφ1⟩ := shell2_torusThickInv_unit hdomr
      let Θ : BoundaryS1 := ⟨torusThickInvTheta (H (γ r)), mem_sphere_zero_iff_norm.mpr hθ1⟩
      let Φ : BoundaryS1 := ⟨torusThickInvPhi (H (γ r)), mem_sphere_zero_iff_norm.mpr hφ1⟩
      let w : ClosedD2 := ⟨torusThickInvV (H (γ r)), mem_closedBall_zero_iff.mpr hle⟩
      have hmem_mod : H (γ r) ∈ modelPuncturedTorus4D := by
        refine ⟨((Θ, Φ), w), ⟨hfarr, Set.mem_univ _⟩, ?_⟩
        exact torusThickMap_rightInverse hdomr
      have hru_open : r • torusAntiE0 ∈ OpenD2 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, norm_torusAntiE0, mul_one]; exact hr1
      let u_r : ClosedD2 := ⟨r • torusAntiE0, Metric.ball_subset_closedBall hru_open⟩
      have hcore_eq : C_cap.disc.core u_r = G (H (γ r)) := by
        rw [hGr]; exact (C_cap.disc.extMap_eq (u_r, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact Set.disjoint_left.mp hOpenDisj ⟨u_r, hru_open, hcore_eq⟩ ⟨H (γ r), hmem_mod, rfl⟩
    by_contra hpos
    push Not at hpos
    -- If derivative `d > 0` at `1`, then for `r < 1` close to `1`, `ρ (γ r) < ρ (γ 1) = 1`, contradiction!
    have hlim : Tendsto (fun r => (ρ (γ r) - ρ (γ 1)) / (r - 1)) (𝓝[<] 1)
        (𝓝 (fderiv ℝ ρ (handleToEuc4 p₀.1) (euc2ProdToEuc4 (p₀.1.1.1, 0)))) :=
      (hasDerivAt_iff_tendsto_slope.mp hcomp_d).mono_left (nhdsWithin_mono 1 fun _ h => ne_of_lt h)
    have hpos_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < (ρ (γ r) - ρ (γ 1)) / (r - 1) :=
      hlim.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hpos)
    have hlt1_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
    obtain ⟨r, hr_gt, hr_pos, hr_lt⟩ := (hgt1_ev.and (hpos_ev.and hlt1_ev)).exists
    have hρ1 : ρ (γ 1) = 1 := by rw [hγ1]; exact hρ_on_att p₀
    rw [hρ1] at hr_pos
    have hneg_div : (ρ (γ r) - 1) / (r - 1) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  -- Step 4: Connectedness of `S¹ × ClosedD2` extends `< 0` from `p₀` to ALL `p : attachingRegion`!
  let φ_rad : Euc 2 × Euc 2 → ℝ := fun q =>
    fderiv ℝ ρ (euc2ProdToEuc4 q) (euc2ProdToEuc4 (q.1, 0))
  have hφ_cont : ContinuousOn φ_rad (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    intro q hq
    let pq : attachingRegion := ⟨(⟨q.1, Metric.sphere_subset_closedBall hq.1⟩, ⟨q.2, hq.2⟩), hq.1⟩
    have hfd_c : ContinuousAt (fderiv ℝ ρ) (euc2ProdToEuc4 q) := (hρ_cd pq).continuousAt_fderiv (by simp)
    have hpair : ContinuousAt (fun x : Euc 2 × Euc 2 =>
        (fderiv ℝ ρ (euc2ProdToEuc4 x), euc2ProdToEuc4 (x.1, 0))) q :=
      (hfd_c.comp euc2ProdToEuc4CLM.continuous.continuousAt).prodMk
        (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk continuous_const)).continuousAt
    exact (isBoundedBilinearMap_apply.continuous.continuousAt.comp hpair).continuousWithinAt
  have hneg_all : ∀ p : attachingRegion,
      fderiv ℝ ρ (handleToEuc4 p.1) (euc2ProdToEuc4 (p.1.1.1, 0)) < 0 := by
    intro p
    by_contra hge; push Not at hge
    have hgt : 0 < φ_rad (p.1.1.1, p.1.2.1) := lt_of_le_of_ne hge (hrad_ne p).symm
    have hlt : φ_rad (p₀.1.1.1, p₀.1.2.1) < 0 := hrad_neg_p0
    have himg := isPreconnected_attachingRegion_prod.image φ_rad hφ_cont
    have h0_mem : (0 : ℝ) ∈ φ_rad '' (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) :=
      himg.intermediate_value ⟨(p₀.1.1.1, p₀.1.2.1), ⟨p₀.2, p₀.1.2.2⟩, rfl⟩
        ⟨(p.1.1.1, p.1.2.1), ⟨p.2, p.1.2.2⟩, rfl⟩ ⟨hlt.le, hgt.le⟩
    rcases h0_mem with ⟨q, hq, hq0⟩
    let pq : attachingRegion := ⟨(⟨q.1, Metric.sphere_subset_closedBall hq.1⟩, ⟨q.2, hq.2⟩), hq.1⟩
    exact hrad_ne pq hq0
  intro p
  obtain ⟨h1, h2, h3, h4⟩ := hH_loc p
  exact ⟨h1, h2, h3, h4, hneg_all p⟩

set_option maxHeartbeats 1200000 in
/-- **Unified Boundary-Collar 4D IFT Pullback (`extra05E_exists_collar_pullback`)**:
Given ANY Stage-1 torus chart `(G, UG)` and ANY `C_cap : SmoothCap4D b` agreeing with
`G ∘ (if isB then torusBasisBMap else torusBasisAMap)` on `attachingRegion` whose open core avoids
`G '' modelPuncturedTorus4D`, together with ANY `r_lo ∈ (1/2, 1)`, constructs:
- an open neighborhood `V_att` of `handleToEuc4 '' attachingRegion` on which `C_cap.disc.extMap` is
  injective with bijective `fderiv`,
- a positive shell thickness `ε_pb ∈ (0, 1/64]`, and
- a `ContDiffOn ℝ ∞` pullback `Q : Euc 2 × ℝ × ℝ × ℝ → Euc4` on an open neighborhood `U_dom` of
  `K_dom := S¹ × [-1/16, 1/16] × [-1/16, 1/16] × [0, ε_pb]` such that:
  1. `Q (u, τ, s, 0) = euc2ProdToEuc4 (u, ![8 * τ, 8 * s])` identically on `S¹ × [-1/16, 1/16]²`,
  2. `C_cap.disc.extMap (Q p) = G (extra05E_collarShellPt isB p.1 p.2.1 p.2.2.1 p.2.2.2)` on `K_dom`,
  3. for EVERY `p = (u, τ, s, δ_v) ∈ K_dom`: `r_lo < ‖(euc4ToEuc2Prod (Q p)).1‖`,
     `‖(euc4ToEuc2Prod (Q p)).2‖ < 7 / 8`, AND whenever **`0 < δ_v`**:
     **`‖(euc4ToEuc2Prod (Q p)).1‖ < 1` STRICTLY**!! -/
theorem extra05E_exists_collar_pullback
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG) (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG) (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    (isB : Bool)
    (C_cap : SmoothCap4D b)
    (hAgree : ∀ p : attachingRegion,
      C_cap.disc.framing p.1 = G (if isB then torusBasisBMap p else torusBasisAMap p))
    (hOpenDisj : Disjoint (C_cap.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (G '' modelPuncturedTorus4D))
    {r_lo : ℝ} (hrlo_lt : r_lo < 1) :
    ∃ (V_att : Set Euc4) (U_dom : Set (Euc 2 × ℝ × ℝ × ℝ)) (ε_pb M_deriv : ℝ)
      (Q : Euc 2 × ℝ × ℝ × ℝ → Euc4),
      IsOpen V_att ∧ handleToEuc4 '' attachingRegion ⊆ V_att ∧
      Set.InjOn C_cap.disc.extMap V_att ∧
      0 < ε_pb ∧ ε_pb ≤ 1 / 64 ∧ 0 < M_deriv ∧
      IsOpen U_dom ∧
      (Metric.sphere (0 : Euc 2) 1 ×ˢ Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ
        Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ Set.Icc (0 : ℝ) ε_pb) ⊆ U_dom ∧
      ContDiffOn ℝ ∞ Q U_dom ∧
      (∀ (u : Euc 2) (τ s : ℝ), ‖u‖ = 1 → |τ| ≤ 1 / 16 → |s| ≤ 1 / 16 →
        Q (u, τ, s, 0) = euc2ProdToEuc4 (u, WithLp.toLp 2 ![8 * τ, 8 * s])) ∧
      (∀ (u : Euc 2) (τ s δ_v : ℝ), ‖u‖ = 1 → |τ| ≤ 1 / 16 → |s| ≤ 1 / 16 →
        0 ≤ δ_v → δ_v ≤ ε_pb →
        extra05E_collarShellPt isB u τ s δ_v ∈ UG ∧
        Q (u, τ, s, δ_v) ∈ V_att ∧
        C_cap.disc.extMap (Q (u, τ, s, δ_v)) = G (extra05E_collarShellPt isB u τ s δ_v) ∧
        r_lo < ‖(euc4ToEuc2Prod (Q (u, τ, s, δ_v))).1‖ ∧
        ‖(euc4ToEuc2Prod (Q (u, τ, s, δ_v))).2‖ < 7 / 8 ∧
        (0 < δ_v → ‖(euc4ToEuc2Prod (Q (u, τ, s, δ_v))).1‖ < 1) ∧
        ‖fderiv ℝ Q (u, τ, s, δ_v)‖ ≤ M_deriv) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAtt_cl : IsClosed attachingRegion :=
    isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  have hKatt_cpt : IsCompact (handleToEuc4 '' attachingRegion) :=
    hAtt_cl.isCompact.image isEmbedding_handleToEuc4.continuous
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C_cap.exists_open_bij_nhds
  have hKatt_sub : handleToEuc4 '' attachingRegion ⊆ U_bij := fun _ ⟨p, _, rfl⟩ => hUbij_sub ⟨p, trivial, rfl⟩
  have hC_inj_att : Set.InjOn C_cap.disc.extMap (handleToEuc4 '' attachingRegion) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    rw [C_cap.disc.extMap_eq p₁, C_cap.disc.extMap_eq p₂] at hEq
    have h1 := C_cap.disc.agrees_boundary ⟨p₁, hp₁⟩
    have h2 := C_cap.disc.agrees_boundary ⟨p₂, hp₂⟩
    have hb : b.map ⟨p₁, hp₁⟩ = b.map ⟨p₂, hp₂⟩ := h1.symm.trans (hEq.trans h2)
    exact congrArg (fun q : attachingRegion => handleToEuc4 q.1) (b.isEmbedding.injective hb)
  obtain ⟨r_att, hr_att0, hr_att_sub, hr_att_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUbij_open hKatt_cpt hKatt_sub
      C_cap.disc.contMDiff_extMap.contMDiffOn hUbij hC_inj_att
  let V_att : Set Euc4 := Metric.thickening r_att (handleToEuc4 '' attachingRegion)
  have hVatt_open : IsOpen V_att := Metric.isOpen_thickening
  have hKatt_Vatt : handleToEuc4 '' attachingRegion ⊆ V_att := Metric.self_subset_thickening hr_att0 _
  -- Also build injective thickening `V_G` of `modelPuncturedTorus4D` for `collar_radial_deriv_neg`:
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open isCompact_modelPuncturedTorus4D hG_dom hG_cd hG_bij hG_inj
  let V_G : Set Euc4 := Metric.thickening r_G modelPuncturedTorus4D
  have hRad := collar_radial_deriv_neg hUG_open Metric.isOpen_thickening hrG_sub
    (Metric.self_subset_thickening hrG0 _) hG_cd hG_bij hrG_inj isB C_cap hAgree hOpenDisj
  let H : Euc4 → Euc4 := Function.invFunOn G V_G ∘ C_cap.disc.extMap
  -- Step 1: On a small thickening `1 - δ₁ < ‖u'‖ < 1 + δ₁, ‖w'‖ ≤ 7/8`, `1 < ‖u'‖` forces `‖torusThickInvV (H (u', w'))‖ < 1`!
  let K_78 : Set (Euc 2 × Euc 2) := Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) (7 / 8)
  have hK78_cpt : IsCompact K_78 :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) (7 / 8))
  have hOuter_lt1 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 4 ∧
      ∀ (u' w' : Euc 2), 1 < ‖u'‖ → ‖u'‖ < 1 + δ₁ → ‖w'‖ ≤ 7 / 8 →
        euc2ProdToEuc4 (u', w') ∈ V_att ∧ H (euc2ProdToEuc4 (u', w')) ∈ V_G ∧
        G (H (euc2ProdToEuc4 (u', w'))) = C_cap.disc.extMap (euc2ProdToEuc4 (u', w')) ∧
        H (euc2ProdToEuc4 (u', w')) ∈ torusThickOpenDom ∧
        ‖torusThickInvV (H (euc2ProdToEuc4 (u', w')))‖ < 1 := by
    let ρ_fn : Euc4 → ℝ := fun z => ‖torusThickInvV (H z)‖
    have hpt : ∀ q ∈ K_78, ∃ δq : ℝ, 0 < δq ∧
        ∀ (u' w' : Euc 2), dist (‖u'‖⁻¹ • u', w') q < δq → 1 < ‖u'‖ → ‖u'‖ < 1 + δq →
          euc2ProdToEuc4 (u', w') ∈ V_att ∧ H (euc2ProdToEuc4 (u', w')) ∈ V_G ∧
          G (H (euc2ProdToEuc4 (u', w'))) = C_cap.disc.extMap (euc2ProdToEuc4 (u', w')) ∧
          H (euc2ProdToEuc4 (u', w')) ∈ torusThickOpenDom ∧
          ρ_fn (euc2ProdToEuc4 (u', w')) < 1 := by
      intro q hq
      have hq2 : ‖q.2‖ ≤ 1 := (mem_closedBall_zero_iff.mp hq.2).trans (by norm_num)
      let pq : attachingRegion := ⟨(⟨q.1, Metric.sphere_subset_closedBall hq.1⟩, ⟨q.2, mem_closedBall_zero_iff.mpr hq2⟩), hq.1⟩
      obtain ⟨hHcd, _, hHeq, hHev, hHneg⟩ := hRad pq
      have hdom0 : H (handleToEuc4 pq.1) ∈ torusThickOpenDom := by
        rw [hHeq]; cases isB
        · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set w0 := rotAngle2D (pq.1.2.1 1 / 8) torusBaseE0
          have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          exact (torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp pq.2)
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))).2.2.2
        · dsimp only [↓reduceIte, torusBasisBMap]
          set w0 := rotAngle2D (pq.1.2.1 1 / 8) torusAntiE0
          have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          exact (torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp pq.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))).2.2.2
      have hρ_at : ContDiffAt ℝ ∞ ρ_fn (handleToEuc4 pq.1) := by
        have hinv_cd : ContDiffAt ℝ ∞ torusThickInvV (H (handleToEuc4 pq.1)) :=
          (contDiffAt_snd.comp _ contDiffAt_snd).comp _
            (contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom0))
        have h1 : ‖torusThickInvV (H (handleToEuc4 pq.1))‖ = 1 := by
          rw [hHeq]; cases isB
          · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
            set w0 := rotAngle2D (pq.1.2.1 1 / 8) torusBaseE0
            have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
            obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp pq.2)
              (by rw [norm_rotAngle2D, norm_torusAntiE0])
              (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
              (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
            rw [k3, hw1]
          · dsimp only [↓reduceIte, torusBasisBMap]
            set w0 := rotAngle2D (pq.1.2.1 1 / 8) torusAntiE0
            have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
            obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
              (mem_sphere_zero_iff_norm.mp pq.2)
              (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
              (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
            rw [k3, hw1]
        exact (hinv_cd.comp _ hHcd).norm ℝ (by rw [← norm_ne_zero_iff, h1]; norm_num)
      -- Since `fderiv ℝ ρ_fn (handleToEuc4 pq.1) (q.1, 0) < 0`, it stays `< 0` on a ball `Metric.ball (handleToEuc4 pq.1) r_q`!
      have hfd_neg_ev : ∀ᶠ z in 𝓝 (handleToEuc4 pq.1),
          z ∈ V_att ∧ H z ∈ V_G ∧ G (H z) = C_cap.disc.extMap z ∧ H z ∈ torusThickOpenDom ∧
          DifferentiableAt ℝ ρ_fn z ∧
          fderiv ℝ ρ_fn z (euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, 0)) < 0 := by
        have h1 := hVatt_open.mem_nhds (hKatt_Vatt ⟨pq.1, pq.2, rfl⟩)
        have h2 := hHev
        have h3 := hHcd.continuousAt.eventually (isOpen_torusThickOpenDom.mem_nhds hdom0)
        have h4 : ∀ᶠ z in 𝓝 (handleToEuc4 pq.1), DifferentiableAt ℝ ρ_fn z := by
          obtain ⟨u, hu_mem, hu_cd⟩ := hρ_at.contDiffOn (m := 1) (by simp)
          filter_upwards [hu_mem] with z hz
          -- Better: use `ContDiffAt.eventually`!
          exact ((hu_cd.contDiffAt (mem_nhds_iff.mpr ⟨interior u, interior_subset, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu_mem⟩)).differentiableAt (by simp))
        have hfd_cont : ContinuousAt (fun z : Euc4 =>
            fderiv ℝ ρ_fn z (euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, 0)))
            (handleToEuc4 pq.1) := by
          have h1c : ContinuousAt (fderiv ℝ ρ_fn) (handleToEuc4 pq.1) := hρ_at.continuousAt_fderiv (by simp)
          have hq1_ne : q.1 ≠ 0 := by intro h0; have := mem_sphere_zero_iff_norm.mp hq.1; rw [h0, norm_zero] at this; norm_num at this
          have h2c : ContinuousAt (fun z : Euc4 => euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, 0))
              (handleToEuc4 pq.1) :=
            euc2ProdToEuc4CLM.continuous.continuousAt.comp
              (((contDiffAt_unitNorm2D hq1_ne).continuousAt.comp
                (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).continuousAt).prodMk continuousAt_const)
          exact isBoundedBilinearMap_apply.continuous.continuousAt.comp (h1c.prodMk h2c)
        have h5 : ∀ᶠ z in 𝓝 (handleToEuc4 pq.1),
            fderiv ℝ ρ_fn z (euc2ProdToEuc4 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, 0)) < 0 :=
          hfd_cont.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds (by
            have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1
            simpa [handleToEuc4, pq, euc4ToEuc2Prod_euc2ProdToEuc4, hq1] using hHneg))
        -- Replace `h4` cleanly via `ContDiffAt.eventually`:
        have h4' : ∀ᶠ z in 𝓝 (handleToEuc4 pq.1), DifferentiableAt ℝ ρ_fn z := by
          have hcd_ev : ∀ᶠ z in 𝓝 (handleToEuc4 pq.1), ContDiffAt ℝ 1 ρ_fn z :=
            (hρ_at.of_le (by simp)).eventually (by simp)
          filter_upwards [hcd_ev] with z hz using hz.differentiableAt le_rfl
        filter_upwards [h1, h2, h3, h4', h5] with z a b c d f using ⟨a, b.2, b.1, c, d, f⟩
      obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.mem_nhds_iff.mp hfd_neg_ev
      refine ⟨min (r_b / 4) (1 / 16), lt_min (by positivity) (by norm_num), fun u' w' hdist hgt1 hlt1 => ?_⟩
      have hu'_pos : 0 < ‖u'‖ := by linarith
      set u0 := ‖u'‖⁻¹ • u'
      have hu0_1 : ‖u0‖ = 1 := by dsimp [u0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu'_pos.le), inv_mul_cancel₀ hu'_pos.ne']
      have hw'_le1 : ‖w'‖ ≤ 1 := by
        have hd2 : dist w' q.2 < r_b / 4 := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
        have hd2' : dist w' q.2 < 1 / 16 := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
        have htri : ‖w'‖ ≤ ‖q.2‖ + dist w' q.2 := by
          have := norm_add_le q.2 (w' - q.2); rw [add_sub_cancel] at this; simpa [dist_eq_norm] using this
        have hq2' : ‖q.2‖ ≤ 7 / 8 := mem_closedBall_zero_iff.mp hq.2
        linarith
      -- For every `t ∈ [1, ‖u'‖]`, `euc2ProdToEuc4 (t • u0, w') ∈ Metric.ball (handleToEuc4 pq.1) r_b`!
      have hseg_in : ∀ t ∈ Set.Icc (1 : ℝ) ‖u'‖, euc2ProdToEuc4 (t • u0, w') ∈ Metric.ball (handleToEuc4 pq.1) r_b := by
        intro t ht
        have hd1 : dist u0 q.1 < r_b / 4 := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
        have hd2 : dist w' q.2 < r_b / 4 := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
        have ht1 : |t - 1| < r_b / 4 := by
          rw [abs_of_nonneg (by linarith [ht.1])]
          have : ‖u'‖ - 1 < r_b / 4 := by linarith [hlt1, min_le_left (r_b / 4) (1 / 16)]
          linarith [ht.2]
        have htu : dist (t • u0) q.1 < r_b / 2 := by
          calc dist (t • u0) q.1 ≤ dist (t • u0) u0 + dist u0 q.1 := dist_triangle _ _ _
            _ = ‖(t - 1) • u0‖ + dist u0 q.1 := by rw [dist_eq_norm, sub_smul, one_smul]
            _ = |t - 1| + dist u0 q.1 := by rw [norm_smul, Real.norm_eq_abs, hu0_1, mul_one]
            _ < r_b / 4 + r_b / 4 := add_lt_add ht1 hd1
            _ = r_b / 2 := by ring
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : euc2ProdToEuc4 (t • u0, w') - handleToEuc4 pq.1 = euc2ProdToEuc4 (t • u0 - q.1, w' - q.2) := by
          ext i; fin_cases i <;> simp [handleToEuc4, pq, euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (t • u0 - q.1, w' - q.2)‖ ^ 2 = ‖t • u0 - q.1‖ ^ 2 + ‖w' - q.2‖ ^ 2 := by
          rw [v0_euc4_norm_sq_split]
          have h1 : euc4FstCLM (euc2ProdToEuc4 (t • u0 - q.1, w' - q.2)) = t • u0 - q.1 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          have h2 : euc4SndCLM (euc2ProdToEuc4 (t • u0 - q.1, w' - q.2)) = w' - q.2 := by
            change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [h1, h2]
        rw [dist_eq_norm] at htu hd2
        nlinarith [norm_nonneg (euc2ProdToEuc4 (t • u0 - q.1, w' - q.2)),
          norm_nonneg (t • u0 - q.1), norm_nonneg (w' - q.2)]
      have htop_mem : euc2ProdToEuc4 (u', w') ∈ Metric.ball (handleToEuc4 pq.1) r_b := by
        have h1 := hseg_in ‖u'‖ ⟨hgt1.le, le_rfl⟩
        have heq : ‖u'‖ • u0 = u' := by dsimp [u0]; rw [smul_smul, mul_inv_cancel₀ hu'_pos.ne', one_smul]
        rwa [heq] at h1
      have htop := hrb_sub htop_mem
      refine ⟨htop.1, htop.2.1, htop.2.2.1, htop.2.2.2.1, ?_⟩
      -- Apply MVT to `f(t) := ρ_fn (euc2ProdToEuc4 (t • u0, w'))` on `[1, ‖u'‖]`: `f(1) = 1` and `f'(t) < 0`!
      let f : ℝ → ℝ := fun t => ρ_fn (euc2ProdToEuc4 (t • u0, w'))
      have hf_d : ∀ t ∈ Set.Icc (1 : ℝ) ‖u'‖,
          HasDerivAt f (fderiv ℝ ρ_fn (euc2ProdToEuc4 (t • u0, w')) (euc2ProdToEuc4 (u0, 0))) t ∧
          fderiv ℝ ρ_fn (euc2ProdToEuc4 (t • u0, w')) (euc2ProdToEuc4 (u0, 0)) < 0 := fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        have hmem := hrb_sub (hseg_in t ht)
        have hγd : HasDerivAt (fun s : ℝ => euc2ProdToEuc4 (s • u0, w')) (euc2ProdToEuc4 (u0, 0)) t := by
          have h1 : HasDerivAt (fun s : ℝ => s • u0) u0 t := by simpa using (hasDerivAt_id t).smul_const u0
          exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt t (h1.prodMk (hasDerivAt_const t w'))
        have hd := hmem.2.2.2.2.1.hasFDerivAt.comp_hasDerivAt t hγd
        have hneg := hmem.2.2.2.2.2
        have heq_u : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (t • u0, w'))).1‖⁻¹ •
            (euc4ToEuc2Prod (euc2ProdToEuc4 (t • u0, w'))).1 = u0 := by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg ht_pos.le, hu0_1, mul_one,
            smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        rw [heq_u] at hneg
        exact ⟨hd, hneg⟩
      have hf_anti : StrictAntiOn f (Set.Icc 1 ‖u'‖) :=
        strictAntiOn_of_deriv_neg (convex_Icc 1 ‖u'‖)
          (fun t ht => (hf_d t ht).1.continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht' : t ∈ Set.Icc (1 : ℝ) ‖u'‖ := interior_subset ht
            rw [(hf_d t ht').1.deriv]; exact (hf_d t ht').2)
      have hf_lt : f ‖u'‖ < f 1 := hf_anti ⟨le_rfl, hgt1.le⟩ ⟨hgt1.le, le_rfl⟩ hgt1
      have hf_top : f ‖u'‖ = ρ_fn (euc2ProdToEuc4 (u', w')) := by
        dsimp [f, u0]; rw [smul_smul, mul_inv_cancel₀ hu'_pos.ne', one_smul]
      have hf_1 : f 1 = 1 := by
        let q1 : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0_1.le⟩,
          ⟨w', mem_closedBall_zero_iff.mpr hw'_le1⟩), mem_sphere_zero_iff_norm.mpr hu0_1⟩
        have hq1_eq := (hRad q1).2.2.1
        dsimp [f, ρ_fn]; rw [one_smul]
        change ‖torusThickInvV (H (handleToEuc4 q1.1))‖ = 1
        rw [hq1_eq]; cases isB
        · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set w0 := rotAngle2D (q1.1.2.1 1 / 8) torusBaseE0
          have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp q1.2)
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
          rw [k3, hw1]
        · dsimp only [↓reduceIte, torusBasisBMap]
          set w0 := rotAngle2D (q1.1.2.1 1 / 8) torusAntiE0
          have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp q1.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
          rw [k3, hw1]
      linarith
    -- Finite subcover of compact `K_78` via Lebesgue number!
    choose δq hδq0 hδq using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK78_cpt.elim_finite_subcover_image
      (fun q hq => Metric.isOpen_ball (x := q) (ε := δq q hq / 2))
      (fun q hq => mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self (half_pos (hδq0 q hq))⟩)
    have hs_ne : s.Nonempty := by
      have h0 : (torusBaseE0, (0 : Euc 2)) ∈ K_78 :=
        ⟨mem_sphere_zero_iff_norm.mpr norm_torusBaseE0, mem_closedBall_self (by norm_num)⟩
      rcases mem_iUnion₂.mp (hs_cov h0) with ⟨c, hcs, _⟩
      exact ⟨c, hcs⟩
    let sFin := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨c, hc⟩; exact ⟨c, hs_fin.mem_toFinset.mpr hc⟩
    let δ₁ : ℝ := min (1 / 4) (sFin.inf' hsFin_ne fun c => if hc : c ∈ K_78 then δq c hc / 2 else 1)
    have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) ((Finset.lt_inf'_iff hsFin_ne).mpr fun c hc => by
      have hck : c ∈ K_78 := hs_sub (hs_fin.mem_toFinset.mp hc)
      rw [dif_pos hck]; exact half_pos (hδq0 c hck))
    refine ⟨δ₁, hδ₁0, min_le_left _ _, fun u' w' hgt1 hlt1 hw' => ?_⟩
    have hu'_pos : 0 < ‖u'‖ := by linarith
    have hmem_K78 : (‖u'‖⁻¹ • u', w') ∈ K_78 :=
      ⟨mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu'_pos.le), inv_mul_cancel₀ hu'_pos.ne']),
       mem_closedBall_zero_iff.mpr hw'⟩
    rcases mem_iUnion₂.mp (hs_cov hmem_K78) with ⟨c, hcs, hdist_c⟩
    have hck : c ∈ K_78 := hs_sub hcs
    have hδle : δ₁ ≤ δq c hck / 2 := by
      have h1 := Finset.inf'_le (f := fun x => if hx : x ∈ K_78 then δq x hx / 2 else 1) (hs_fin.mem_toFinset.mpr hcs)
      rw [dif_pos hck] at h1
      exact (min_le_right _ _).trans h1
    exact hδq c hck u' w' ((Metric.mem_ball.mp hdist_c).trans (half_lt_self (hδq0 c hck)))
      hgt1 (hlt1.trans_le (by linarith))
  obtain ⟨δ₁, hδ₁0, hδ₁_le, hOuter⟩ := hOuter_lt1
  -- Step 2: Define global pullback `Q` and certify smoothness + bounds on a thickening of `K₀ := S¹ × [-1/16,1/16]² × {0}`!
  let P : Euc4 → Euc4 := Function.invFunOn C_cap.disc.extMap V_att ∘ G
  let Q : Euc 2 × ℝ × ℝ × ℝ → Euc4 := fun p => P (extra05E_collarShellPt isB p.1 p.2.1 p.2.2.1 p.2.2.2)
  let K₀ : Set (Euc 2 × ℝ × ℝ × ℝ) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ
      Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ ({(0 : ℝ)} : Set ℝ)
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton))
  -- At every `p ∈ K₀`, `Q` is `ContDiffAt ℝ ∞`, `Q p = (u, ![8 τ, 8 s])`, and `Q p` satisfies the strict open bounds!
  have hQ_at_K0 : ∀ p ∈ K₀,
      extra05E_collarShellPt isB p.1 p.2.1 p.2.2.1 p.2.2.2 ∈ UG ∧
      ContDiffAt ℝ ∞ Q p ∧
      Q p = euc2ProdToEuc4 (p.1, WithLp.toLp 2 ![8 * p.2.1, 8 * p.2.2.1]) ∧
      (∀ᶠ q in 𝓝 p, extra05E_collarShellPt isB q.1 q.2.1 q.2.2.1 q.2.2.2 ∈ V_G ∧
        Q q ∈ V_att ∧
        C_cap.disc.extMap (Q q) = G (extra05E_collarShellPt isB q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        r_lo < ‖(euc4ToEuc2Prod (Q q)).1‖ ∧
        ‖(euc4ToEuc2Prod (Q q)).1‖ < 1 + δ₁ ∧
        ‖(euc4ToEuc2Prod (Q q)).2‖ < 7 / 8 ∧
        ContDiffAt ℝ ∞ Q q) := by
    rintro ⟨u, τ, s, δ0⟩ ⟨hu1, hτ, hs, hδ0⟩
    rw [Set.mem_singleton_iff] at hδ0; subst hδ0
    have hτ8 : |8 * τ| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [abs_le.mpr hτ]
    have hs8 : |8 * s| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [abs_le.mpr hs]
    let wD : ClosedD2 := ⟨WithLp.toLp 2 ![8 * τ, 8 * s], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 ≤ 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have h1 := abs_le.mp hτ8; have h2 := abs_le.mp hs8; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]⟩
    let uD : ClosedD2 := ⟨u, Metric.sphere_subset_closedBall hu1⟩
    let pa : attachingRegion := ⟨(uD, wD), hu1⟩
    have hsh_eq : extra05E_collarShellPt isB u τ s 0 =
        if isB then torusBasisBMap pa else torusBasisAMap pa :=
      extra05E_collarShellPt_at_zero isB hu1 hτ8 hs8
    have hsh_mod : extra05E_collarShellPt isB u τ s 0 ∈ modelPuncturedTorus4D := by
      rw [hsh_eq]
      have h1 := (hRad pa).2.2.1
      have hanti_far : ∀ t : ℝ, |t| ≤ 1 / 8 → ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ^ 2 ≥ 1 := by
        intro t ht
        have hc : (1 / 2 : ℝ) ≤ Real.cos t := by
          have := Real.one_sub_sq_div_two_le_cos (x := t); have := abs_le.mp ht; nlinarith
        have hsub0 : |(rotAngle2D t torusAntiE0 - torusBaseE0) 0| ≥ 3 / 2 := by
          rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]; simp [torusBaseE0]
          rw [abs_of_neg (by linarith)]; linarith
        have hn : ‖rotAngle2D t torusAntiE0 - torusBaseE0‖ ≥ 3 / 2 := by
          have := PiLp.norm_apply_le (rotAngle2D t torusAntiE0 - torusBaseE0) (0 : Fin 2)
          rw [Real.norm_eq_abs] at this; linarith
        nlinarith
      cases isB
      · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
        refine ⟨((⟨pa.1.1.1, pa.2⟩, ⟨rotAngle2D (pa.1.2.1 0 / 8) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩),
          ⟨rotAngle2D (pa.1.2.1 1 / 8) torusBaseE0,
            mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩),
          ⟨?_, Set.mem_univ _⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖pa.1.1.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D (pa.1.2.1 0 / 8) torusAntiE0 - torusBaseE0‖ ^ 2
        have hv0 : |pa.1.2.1 0 / 8| ≤ 1 / 8 := by
          have := abs_le.mpr hτ; simp [pa, wD]; linarith
        linarith [sq_nonneg ‖pa.1.1.1 - torusBaseE0‖, hanti_far _ hv0]
      · dsimp only [↓reduceIte, torusBasisBMap]
        refine ⟨((⟨rotAngle2D (pa.1.2.1 0 / 8) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩,
          ⟨pa.1.1.1, pa.2⟩),
          ⟨rotAngle2D (pa.1.2.1 1 / 8) torusAntiE0,
            mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩),
          ⟨?_, Set.mem_univ _⟩, rfl⟩
        change (1 / 16 : ℝ) ≤ ‖rotAngle2D (pa.1.2.1 0 / 8) torusAntiE0 - torusBaseE0‖ ^ 2 + ‖pa.1.1.1 - torusBaseE0‖ ^ 2
        have hv0 : |pa.1.2.1 0 / 8| ≤ 1 / 8 := by
          have := abs_le.mpr hτ; simp [pa, wD]; linarith
        linarith [sq_nonneg ‖pa.1.1.1 - torusBaseE0‖, hanti_far _ hv0]
    have hsh_UG : extra05E_collarShellPt isB u τ s 0 ∈ UG := hG_dom hsh_mod
    have hC_eq : C_cap.disc.extMap (handleToEuc4 pa.1) = G (extra05E_collarShellPt isB u τ s 0) := by
      rw [C_cap.disc.extMap_eq pa.1, hAgree pa, ← hsh_eq]
    obtain ⟨hP_cd, hP_val, hP_ev⟩ := contDiffAt_invFunOn_comp hVatt_open hUG_open
      (C_cap.disc.contMDiff_extMap.contMDiffOn) (fun w hw => hUbij w (hr_att_sub hw)) hr_att_inj
      hG_cd hsh_UG (hKatt_Vatt ⟨pa.1, pa.2, rfl⟩) hC_eq
    have hu_ne : u ≠ 0 := by intro h0; have := mem_sphere_zero_iff_norm.mp hu1; rw [h0, norm_zero] at this; norm_num at this
    have hsh_cd : ContDiffAt ℝ ∞ (fun p : Euc 2 × ℝ × ℝ × ℝ => extra05E_collarShellPt isB p.1 p.2.1 p.2.2.1 p.2.2.2)
        (u, τ, s, 0) := contDiffAt_extra05E_collarShellPt isB hu_ne τ s 0
    have hQ_cd : ContDiffAt ℝ ∞ Q (u, τ, s, 0) := hP_cd.comp (u, τ, s, 0) hsh_cd
    have hQ_val : Q (u, τ, s, 0) = euc2ProdToEuc4 (u, WithLp.toLp 2 ![8 * τ, 8 * s]) := hP_val
    refine ⟨hsh_UG, hQ_cd, hQ_val, ?_⟩
    have h1 := hsh_cd.continuousAt.eventually (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrG0 _ hsh_mod))
    have h2 := hsh_cd.continuousAt.eventually hP_ev
    have h3 : ∀ᶠ q in 𝓝 (u, τ, s, 0), r_lo < ‖(euc4ToEuc2Prod (Q q)).1‖ :=
      ((continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm.continuousAt.comp hQ_cd.continuousAt).eventually
        (isOpen_lt continuous_const continuous_id |>.mem_nhds (by
          change r_lo < ‖(euc4ToEuc2Prod (Q (u, τ, s, 0))).1‖
          rw [hQ_val, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp hu1]; exact hrlo_lt))
    have h4 : ∀ᶠ q in 𝓝 (u, τ, s, 0), ‖(euc4ToEuc2Prod (Q q)).1‖ < 1 + δ₁ :=
      ((continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm.continuousAt.comp hQ_cd.continuousAt).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by
          change ‖(euc4ToEuc2Prod (Q (u, τ, s, 0))).1‖ < 1 + δ₁
          rw [hQ_val, euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp hu1]; linarith))
    have h5 : ∀ᶠ q in 𝓝 (u, τ, s, 0), ‖(euc4ToEuc2Prod (Q q)).2‖ < 7 / 8 :=
      ((continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).norm.continuousAt.comp hQ_cd.continuousAt).eventually
        (isOpen_lt continuous_id continuous_const |>.mem_nhds (by
          change ‖(euc4ToEuc2Prod (Q (u, τ, s, 0))).2‖ < 7 / 8
          rw [hQ_val, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 ≤ 1 / 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
            have h1 := abs_le.mp hτ8; have h2 := abs_le.mp hs8; nlinarith
          nlinarith [norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]))
    have h6 : ∀ᶠ q in 𝓝 (u, τ, s, 0), ContDiffAt ℝ ∞ Q q := by
      have hcd_open : ∃ U : Set (Euc 2 × ℝ × ℝ × ℝ), IsOpen U ∧ (u, τ, s, 0) ∈ U ∧
          ∀ q ∈ U, ContDiffAt ℝ ∞ Q q := by
        -- `Q` is `C^∞` at every `q` where `q.1 ≠ 0`, `extra05E_collarShellPt q ∈ UG`, and `Q q ∈ V_att` with `extMap (Q q) = G (...)`!
        have hu_open : ∀ᶠ q : Euc 2 × ℝ × ℝ × ℝ in 𝓝 (u, τ, s, 0), q.1 ≠ 0 :=
          continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds hu_ne)
        obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp (h1.and (h2.and hu_open))
        refine ⟨U, hU_open, hU_mem, fun q hq => ?_⟩
        obtain ⟨hq_VG, ⟨_, hq_eq, hq_V⟩, hq_ne⟩ := hU_sub hq
        have hP_q := (contDiffAt_invFunOn_comp hVatt_open hUG_open
          C_cap.disc.contMDiff_extMap.contMDiffOn (fun w hw => hUbij w (hr_att_sub hw)) hr_att_inj
          hG_cd (hrG_sub hq_VG) hq_V hq_eq).1
        exact hP_q.comp q (contDiffAt_extra05E_collarShellPt isB hq_ne q.2.1 q.2.2.1 q.2.2.2)
      rcases hcd_open with ⟨U, hU_open, hU_mem, hU_cd⟩
      filter_upwards [hU_open.mem_nhds hU_mem] with q hq using hU_cd q hq
    filter_upwards [h1, h2, h3, h4, h5, h6] with q a b c d f g using ⟨a, b.2.2, b.2.1, c, d, f, g⟩
  -- Build open neighborhood `U_good` of compact `K₀`!
  let U_good : Set (Euc 2 × ℝ × ℝ × ℝ) :=
    interior {q | extra05E_collarShellPt isB q.1 q.2.1 q.2.2.1 q.2.2.2 ∈ V_G ∧
      Q q ∈ V_att ∧
      C_cap.disc.extMap (Q q) = G (extra05E_collarShellPt isB q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      r_lo < ‖(euc4ToEuc2Prod (Q q)).1‖ ∧
      ‖(euc4ToEuc2Prod (Q q)).1‖ < 1 + δ₁ ∧
      ‖(euc4ToEuc2Prod (Q q)).2‖ < 7 / 8 ∧
      ContDiffAt ℝ ∞ Q q}
  have hK₀_sub : K₀ ⊆ U_good := fun p hp => mem_interior_iff_mem_nhds.mpr (hQ_at_K0 p hp).2.2.2
  obtain ⟨r_good, hrg0, hrg_sub⟩ := hK₀_cpt.exists_thickening_subset_open isOpen_interior hK₀_sub
  let ε_pb : ℝ := min (1 / 64) (r_good / 2)
  have hεpb0 : 0 < ε_pb := lt_min (by norm_num) (half_pos hrg0)
  have hKdom_sub : Metric.sphere (0 : Euc 2) 1 ×ˢ Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ
      Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ Set.Icc (0 : ℝ) ε_pb ⊆ U_good := by
    rintro ⟨u, τ, s, δ_v⟩ ⟨hu1, hτ, hs, hδ0, hδle⟩
    apply hrg_sub
    refine Metric.mem_thickening_iff.mpr ⟨(u, τ, s, 0), ⟨hu1, hτ, hs, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg hδ0]
    exact lt_of_le_of_lt (hδle.trans (min_le_right _ _)) (half_lt_self hrg0)
  have hQ_cd_on : ContDiffOn ℝ ∞ Q U_good := fun q hq => (interior_subset hq).2.2.2.2.2.2.contDiffWithinAt
  -- Compact bound `M_deriv` on `‖fderiv ℝ Q‖` over `K_dom`:
  let K_dom : Set (Euc 2 × ℝ × ℝ × ℝ) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ
      Set.Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ Set.Icc (0 : ℝ) ε_pb
  have hKdom_cpt : IsCompact K_dom :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hKdom_ne : K_dom.Nonempty :=
    ⟨(torusBaseE0, 0, 0, 0), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, hεpb0.le⟩⟩
  have hfd_cont : ContinuousOn (fun p => ‖fderiv ℝ Q p‖) K_dom :=
    ((hQ_cd_on.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).mono hKdom_sub).norm
  obtain ⟨pmax, _, hpmax⟩ := hKdom_cpt.exists_isMaxOn hKdom_ne hfd_cont
  let M_deriv : ℝ := max 1 ‖fderiv ℝ Q pmax‖
  refine ⟨V_att, U_good, ε_pb, M_deriv, Q, hVatt_open, hKatt_Vatt, hr_att_inj,
    hεpb0, min_le_left _ _, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    isOpen_interior, hKdom_sub, hQ_cd_on, ?_, ?_⟩
  · intro u τ s hu1 hτ hs
    exact (hQ_at_K0 (u, τ, s, 0) ⟨mem_sphere_zero_iff_norm.mpr hu1, abs_le.mp hτ, abs_le.mp hs, rfl⟩).2.2.1
  · intro u τ s δ_v hu1 hτ hs hδ0 hδle
    have hp_mem : (u, τ, s, δ_v) ∈ K_dom :=
      ⟨mem_sphere_zero_iff_norm.mpr hu1, abs_le.mp hτ, abs_le.mp hs, hδ0, hδle⟩
    have hq := interior_subset (hKdom_sub hp_mem)
    refine ⟨hrG_sub hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.2.1, ?_,
      (hpmax hp_mem).trans (le_max_right _ _)⟩
    intro hδ_pos
    -- Prove `‖u'‖ < 1` strictly when `0 < δ_v`:
    set u' := (euc4ToEuc2Prod (Q (u, τ, s, δ_v))).1
    set w' := (euc4ToEuc2Prod (Q (u, τ, s, δ_v))).2
    have hQ_split : Q (u, τ, s, δ_v) = euc2ProdToEuc4 (u', w') := (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
    have hsh_V : ‖torusThickInvV (extra05E_collarShellPt isB u τ s δ_v)‖ = 1 + δ_v := by
      have h1 : 1 + δ_v < 2 := by linarith [hδle.trans (min_le_left (1 / 64) (r_good / 2))]
      unfold extra05E_collarShellPt
      cases isB
      · dsimp only [Bool.false_eq_true, ↓reduceIte]
        set v0 := (1 + δ_v) • rotAngle2D s torusBaseE0
        have hv0n : ‖v0‖ = 1 + δ_v := by
          dsimp [v0]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
          (by rw [hu1, inv_one, one_smul, hu1]) (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v0 0).trans_eq hv0n).trans_lt h1)
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v0 1).trans_eq hv0n).trans_lt h1)
        rw [k3, hv0n]
      · dsimp only [↓reduceIte]
        set v0 := (1 + δ_v) • rotAngle2D s torusAntiE0
        have hv0n : ‖v0‖ = 1 + δ_v := by
          dsimp [v0]; rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
        obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [hu1, inv_one, one_smul, hu1])
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v0 0).trans_eq hv0n).trans_lt h1)
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v0 1).trans_eq hv0n).trans_lt h1)
        rw [k3, hv0n]
    have hsh_in_VG : extra05E_collarShellPt isB u τ s δ_v ∈ V_G := hq.1
    by_contra hge1; push Not at hge1
    rcases eq_or_lt_of_le hge1 with heq1 | hgt1
    · -- `‖u'‖ = 1` gives `C_cap.disc.extMap (u', w') = G (basisMap ...)` with `‖v‖ = 1`, contradicting `1 + δ_v > 1`!
      let q1 : attachingRegion := ⟨(⟨u', mem_closedBall_zero_iff.mpr heq1.symm.le⟩,
        ⟨w', mem_closedBall_zero_iff.mpr (hq.2.2.2.2.2.1.le.trans (by norm_num))⟩),
        mem_sphere_zero_iff_norm.mpr heq1.symm⟩
      have hEqG : G (if isB then torusBasisBMap q1 else torusBasisAMap q1) =
          G (extra05E_collarShellPt isB u τ s δ_v) := by
        rw [← hAgree q1, ← C_cap.disc.extMap_eq q1.1]
        change C_cap.disc.extMap (euc2ProdToEuc4 (u', w')) = _
        rw [← hQ_split]; exact hq.2.2.1
      have hbas_mod : (if isB then torusBasisBMap q1 else torusBasisAMap q1) ∈ V_G := by
        have h1 := (hRad q1).2.2.1
        have h2 := (hRad q1).2.2.2.1.self_of_nhds.2
        rwa [h1] at h2
      have hEq_pt : (if isB then torusBasisBMap q1 else torusBasisAMap q1) =
          extra05E_collarShellPt isB u τ s δ_v := hrG_inj hbas_mod hsh_in_VG hEqG
      have hv1 : ‖torusThickInvV (if isB then torusBasisBMap q1 else torusBasisAMap q1)‖ = 1 := by
        cases isB
        · dsimp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set w0 := rotAngle2D (q1.1.2.1 1 / 8) torusBaseE0
          have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp q1.2)
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
          rw [k3, hw1]
        · dsimp only [↓reduceIte, torusBasisBMap]
          set w0 := rotAngle2D (q1.1.2.1 1 / 8) torusAntiE0
          have hw1 : ‖w0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          obtain ⟨_, _, k3, _⟩ := torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (mem_sphere_zero_iff_norm.mp q1.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 0).trans_eq hw1).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w0 1).trans_eq hw1).trans_lt (by norm_num))
          rw [k3, hw1]
      rw [hEq_pt, hsh_V] at hv1; linarith
    · -- `1 < ‖u'‖ < 1 + δ₁` gives `‖torusThickInvV (H (u', w'))‖ < 1`, contradicting `1 + δ_v > 1`!
      obtain ⟨_, hHG_mem, hHG_eq, _, hHG_lt1⟩ := hOuter u' w' hgt1 hq.2.2.2.2.1 hq.2.2.2.2.2.1.le
      have hEqG : G (H (euc2ProdToEuc4 (u', w'))) = G (extra05E_collarShellPt isB u τ s δ_v) := by
        rw [hHG_eq, ← hQ_split]; exact hq.2.2.1
      have hEq_pt := hrG_inj hHG_mem hsh_in_VG hEqG
      rw [hEq_pt, hsh_V] at hHG_lt1; linarith

end UnifiedCollarPullback

end Poincare4DModern.Core

