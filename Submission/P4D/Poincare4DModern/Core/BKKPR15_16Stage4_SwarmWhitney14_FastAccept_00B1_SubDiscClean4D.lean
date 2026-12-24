import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_00A_FineSubDiscClean4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part3

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 14 — Module 00B1: Strip+Corner Covers, Sub-Lens Pullback/Splice, & Single Sub-Disc Cleaning

Builds the three core geometric engines on `B0 : SwarmW14PreCleanBundle η_fill P A`:
1. **Section 1 (`StripCornerCover`)**:
   - Explicit elementary global `C^∞` diffeomorphism `swarmW14StripCornerDiffeo` (`sinh`/`log` +
     `smoothTransition`) producing `swarmW14_stripCornerDiscs_on_disc`: finite pairwise-disjoint
     `EmbeddedDisc2D` obstacles inside `OpenD2` on each Casson disc `A.F i` that cover EVERY point
     of `(⋃ k, outerCollar k) ∪ (⋃ k, slipChart k.imgBall)` while avoiding BOTH `B0.B11.CF.x₀ i`
     and ALL sub-lens hits `S_subHits`.
2. **Section 2 (`SubLensPullbackAndSplice`)**:
   - Canonical outer rings `swarmW14OuterRing B0 l` (compact, locally finite, disjoint from all
     `A.F`, `A.G`, foreign `F.W`, and own inner sub-lens `ball 0 (1 - ε_lens^2 / 2)`).
   - `SwarmW14SubDiscData B0 k` (`swarmW14_exists_subDiscData`): smooth pullback `D_sub` of
     `B0.D₀ k` onto the sub-lens `lensInnerMap (B0.B11.ε_lens k)` with explicit smooth inverse
     `ψ_inv`, shrunk normal fiber avoiding `outerCollar` and `slipChart`, and inherited `A.F`-hit
     transversality.
   - `swarmW14_splice_subDisc`: smooth splice-back of ANY `D_new` fixing `{1 - ε_lens^2/2 ≤ ‖p.1‖}`
     back into `B0.D₀ k`, preserving `{7/16 ≤ ‖p.1‖}` verbatim and full `bij_fderiv`.
3. **Section 3 (`SingleSubDiscClean`)**:
   - `swarmW14_clean_single_subDisc`: eliminates ALL `A.F`-hits of `S.D_sub` via `swarmW07_thin_sphere`
     + `swarmW09C_disc_constPushoff_stability_prox` + `swarmW10_exists_pipeData_avoiding_discs`
     + `swarmW07_glue_disjoint_pipeData` + `swarmW07_iterated_pipe_chain_of_disjoint`, preserving
     `{1 - ε_lens^2/2 ≤ ‖p.1‖}` verbatim, avoiding `stage3WhitneyObstacle`, `outerCollar`,
     `slipChart`, and `swarmW14OuterRing`, with fine-scale control diameter
     `p1aFineStage3Radius (stage4PieceRadius_A3 η_fill)`.

All declarations use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Strip+Corner `EmbeddedDisc2D` Cover on Casson Discs -/

section StripCornerPure

/-- Explicit elementary `C^∞` 1D bijection mapping `[-1, 1]` onto `[m - h, m + h]` with
exponentially steep center and flat ends (inverse of shifted `sinh`). -/
def swarmW14StripSinh (m A h : ℝ) (t : ℝ) : ℝ :=
  m + A * Real.log (Real.sinh (h / A) * t + Real.sqrt ((Real.sinh (h / A) * t) ^ 2 + 1))

/-- Explicit closed-form `C^∞` inverse of `swarmW14StripSinh m A h`. -/
def swarmW14StripSinhInv (m A h : ℝ) (x : ℝ) : ℝ :=
  Real.sinh ((x - m) / A) / Real.sinh (h / A)

private lemma swarmW14_add_sqrt_sq_add_one_pos (u : ℝ) : 0 < u + Real.sqrt (u ^ 2 + 1) := by
  have hsq : u ^ 2 < (Real.sqrt (u ^ 2 + 1)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith
  have habs : |u| < Real.sqrt (u ^ 2 + 1) := by
    nlinarith [abs_nonneg u, Real.sqrt_nonneg (u ^ 2 + 1), sq_abs u]
  linarith [neg_abs_le u]

private lemma swarmW14_contDiff_stripSinh (m A h : ℝ) :
    ContDiff ℝ ∞ (swarmW14StripSinh m A h) := by
  unfold swarmW14StripSinh
  have hu : ContDiff ℝ ∞ (fun t : ℝ => Real.sinh (h / A) * t) := contDiff_const.mul contDiff_id
  have hrad : ContDiff ℝ ∞ (fun t : ℝ => (Real.sinh (h / A) * t) ^ 2 + 1) :=
    (hu.pow 2).add contDiff_const
  have hsq : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt ((Real.sinh (h / A) * t) ^ 2 + 1)) :=
    hrad.sqrt fun t => by positivity
  have hlog : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.log (Real.sinh (h / A) * t + Real.sqrt ((Real.sinh (h / A) * t) ^ 2 + 1))) :=
    (hu.add hsq).log fun t => (swarmW14_add_sqrt_sq_add_one_pos _).ne'
  exact contDiff_const.add (contDiff_const.mul hlog)

private lemma swarmW14_contDiff_sinh : ContDiff ℝ ∞ Real.sinh := by
  have hEq : Real.sinh = fun x => (Real.exp x - Real.exp (-x)) / 2 := by
    funext x; exact Real.sinh_eq x
  rw [hEq]
  exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma swarmW14_sinh_strictMono : StrictMono Real.sinh := by
  intro a b hab
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a < Real.exp b := Real.exp_strictMono hab
  have h2 : Real.exp (-b) < Real.exp (-a) := Real.exp_strictMono (neg_lt_neg hab)
  linarith

private lemma swarmW14_sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  simpa [Real.sinh_zero] using swarmW14_sinh_strictMono hx

private lemma swarmW14_contDiff_stripSinhInv (m A h : ℝ) :
    ContDiff ℝ ∞ (swarmW14StripSinhInv m A h) := by
  unfold swarmW14StripSinhInv
  exact (swarmW14_contDiff_sinh.comp ((contDiff_id.sub contDiff_const).div_const A)).div_const _

private lemma swarmW14_stripSinh_right_inv {m A h : ℝ} (hA : 0 < A) (hh : 0 < h) (x : ℝ) :
    swarmW14StripSinh m A h (swarmW14StripSinhInv m A h x) = x := by
  unfold swarmW14StripSinh swarmW14StripSinhInv
  have hB : 0 < Real.sinh (h / A) := swarmW14_sinh_pos_of_pos (div_pos hh hA)
  set y := (x - m) / A
  rw [mul_div_cancel₀ _ hB.ne']
  have hsq : Real.sinh y ^ 2 + 1 = Real.cosh y ^ 2 := by
    have hexp : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.sinh_eq, Real.cosh_eq]; nlinarith
  rw [hsq, Real.sqrt_sq (Real.cosh_pos y).le, Real.sinh_add_cosh, Real.log_exp]
  dsimp only [y]; rw [mul_div_cancel₀ _ hA.ne']; ring

private lemma swarmW14_stripSinh_left_inv {m A h : ℝ} (hA : 0 < A) (hh : 0 < h) (t : ℝ) :
    swarmW14StripSinhInv m A h (swarmW14StripSinh m A h t) = t := by
  unfold swarmW14StripSinh swarmW14StripSinhInv
  have hB : 0 < Real.sinh (h / A) := swarmW14_sinh_pos_of_pos (div_pos hh hA)
  set u := Real.sinh (h / A) * t
  set r := u + Real.sqrt (u ^ 2 + 1)
  have hr_pos : 0 < r := swarmW14_add_sqrt_sq_add_one_pos u
  have hlin : (m + A * Real.log r - m) / A = Real.log r := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hA.ne']
  rw [hlin, Real.sinh_eq, Real.exp_log hr_pos, Real.exp_neg, Real.exp_log hr_pos]
  have hinv : r⁻¹ = Real.sqrt (u ^ 2 + 1) - u := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : (u + Real.sqrt (u ^ 2 + 1)) * (Real.sqrt (u ^ 2 + 1) - u) =
        (Real.sqrt (u ^ 2 + 1)) ^ 2 - u ^ 2 := by ring
    dsimp only [r]; rw [hmul, Real.sq_sqrt (by positivity)]; ring
  rw [hinv]
  have hnum : (r - (Real.sqrt (u ^ 2 + 1) - u)) / 2 = u := by dsimp only [r]; ring
  rw [hnum]; dsimp only [u]; exact mul_div_cancel_left₀ t hB.ne'

private lemma swarmW14_two_mul_sinh_lt_sinh_add_one (y : ℝ) :
    2 * Real.sinh y < Real.sinh (y + 1) := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have he_inv : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h1 : 0 < (Real.exp 1 - 2) * Real.exp y := mul_pos (by linarith) (Real.exp_pos y)
  have h2 : 0 < (2 - (Real.exp 1)⁻¹) * (Real.exp y)⁻¹ := mul_pos (by linarith) (inv_pos.mpr (Real.exp_pos y))
  linarith

private lemma swarmW14_stripSinh_bounds {m A h : ℝ} (hA : 0 < A) (hh : 0 < h)
    {t : ℝ} (ht : |t| ≤ 1) :
    m - h ≤ swarmW14StripSinh m A h t ∧ swarmW14StripSinh m A h t ≤ m + h := by
  have hB : 0 < Real.sinh (h / A) := swarmW14_sinh_pos_of_pos (div_pos hh hA)
  set x := swarmW14StripSinh m A h t
  have hinv : Real.sinh ((x - m) / A) / Real.sinh (h / A) = t :=
    swarmW14_stripSinh_left_inv hA hh t
  have hle1 : Real.sinh ((x - m) / A) ≤ Real.sinh (h / A) := by
    have ht2 := (abs_le.mp ht).2
    rw [← hinv, div_le_iff₀ hB] at ht2; linarith
  have hge1 : Real.sinh (-(h / A)) ≤ Real.sinh ((x - m) / A) := by
    rw [Real.sinh_neg]
    have ht1 := (abs_le.mp ht).1
    rw [← hinv, le_div_iff₀ hB] at ht1; linarith
  have h1 := swarmW14_sinh_strictMono.le_iff_le.mp hge1
  have h2 := swarmW14_sinh_strictMono.le_iff_le.mp hle1
  rw [div_le_div_iff_of_pos_right hA] at h2
  rw [show -(h / A) = (-h) / A by ring, div_le_div_iff_of_pos_right hA] at h1
  constructor <;> linarith

private lemma swarmW14_stripSinhInv_abs_lt_half {m A h : ℝ} (hA : 0 < A) (hh : 0 < h)
    {x : ℝ} (hx : |x - m| < h - A) : |swarmW14StripSinhInv m A h x| < 1 / 2 := by
  have hB : 0 < Real.sinh (h / A) := swarmW14_sinh_pos_of_pos (div_pos hh hA)
  unfold swarmW14StripSinhInv
  rw [abs_div, abs_of_pos hB, div_lt_iff₀ hB]
  have habs_s : |Real.sinh ((x - m) / A)| = Real.sinh (|x - m| / A) := by
    rcases le_total 0 (x - m) with h0 | h0
    · have hnn : 0 ≤ Real.sinh ((x - m) / A) := by
        simpa [Real.sinh_zero] using swarmW14_sinh_strictMono.monotone (div_nonneg h0 hA.le)
      rw [abs_of_nonneg h0, abs_of_nonneg hnn]
    · have hnp : Real.sinh ((x - m) / A) ≤ 0 := by
        simpa [Real.sinh_zero] using swarmW14_sinh_strictMono.monotone (div_nonpos_of_nonpos_of_nonneg h0 hA.le)
      rw [abs_of_nonpos h0, show -(x - m) / A = -((x - m) / A) by ring, Real.sinh_neg, abs_of_nonpos hnp]
  rw [habs_s]
  have hlt : |x - m| / A < h / A - 1 := by
    rw [show h / A - 1 = (h - A) / A by field_simp [hA.ne']]
    exact div_lt_div_of_pos_right hx hA
  have h1 : Real.sinh (|x - m| / A) < Real.sinh (h / A - 1) := swarmW14_sinh_strictMono hlt
  have h2 : 2 * Real.sinh (h / A - 1) < Real.sinh (h / A) := by
    simpa [sub_add_cancel] using swarmW14_two_mul_sinh_lt_sinh_add_one (h / A - 1)
  linarith

/-- Smooth strip-to-corner half-width profile `φ(x)`: equals `δ` for `x ≤ 1/4 - 3 * ε` and
equals `15 * ε` for `x ≥ 1/4 - (5/2) * ε`. -/
def swarmW14StripWidth (ε δ : ℝ) (x : ℝ) : ℝ :=
  δ + (15 * ε - δ) * Real.smoothTransition ((x - (1 / 4 - 3 * ε)) / (ε / 2))

private lemma swarmW14_contDiff_stripWidth (ε δ : ℝ) :
    ContDiff ℝ ∞ (swarmW14StripWidth ε δ) := by
  unfold swarmW14StripWidth
  exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

private lemma swarmW14_stripWidth_bounds {ε δ : ℝ} (hδ : δ ≤ 15 * ε) (x : ℝ) :
    δ ≤ swarmW14StripWidth ε δ x ∧ swarmW14StripWidth ε δ x ≤ 15 * ε := by
  unfold swarmW14StripWidth
  have h0 := Real.smoothTransition.nonneg ((x - (1 / 4 - 3 * ε)) / (ε / 2))
  have h1 := Real.smoothTransition.le_one ((x - (1 / 4 - 3 * ε)) / (ε / 2))
  constructor <;> nlinarith

private lemma swarmW14_stripWidth_eq_lo {ε δ : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ≤ 1 / 4 - 3 * ε) : swarmW14StripWidth ε δ x = δ := by
  unfold swarmW14StripWidth
  have hle : (x - (1 / 4 - 3 * ε)) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]

private lemma swarmW14_stripWidth_eq_hi {ε δ : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : 1 / 4 - (5 / 2 : ℝ) * ε ≤ x) : swarmW14StripWidth ε δ x = 15 * ε := by
  unfold swarmW14StripWidth
  have hge : 1 ≤ (x - (1 / 4 - 3 * ε)) / (ε / 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε / 2)]; linarith
  rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring

/-- Global `C^∞` 2D diffeomorphism `Θ(u) = (f(u 0), φ(f(u 0)) * u 1)` mapping the unit disc
`ClosedD2` onto a smooth strip-plus-corner region inside `[-(1/4 + δ), 1/4 + (5/2)ε] × [-15ε, 15ε]`. -/
def swarmW14StripCornerDiffeo {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ_le : δ ≤ 15 * ε) :
    Euc 2 ≃ₜ Euc 2 :=
  let m : ℝ := ((5 / 2 : ℝ) * ε - δ) / 2
  let h : ℝ := 1 / 4 + ((5 / 2 : ℝ) * ε + δ) / 2
  let A : ℝ := min (ε / 4) (δ / 3)
  have hA : 0 < A := lt_min (by positivity) (by positivity)
  have hh : 0 < h := by dsimp only [h]; linarith
  let fwd : Euc 2 → Euc 2 := fun u =>
    mkEuc2 (swarmW14StripSinh m A h (u 0))
      (swarmW14StripWidth ε δ (swarmW14StripSinh m A h (u 0)) * u 1)
  let bwd : Euc 2 → Euc 2 := fun w =>
    mkEuc2 (swarmW14StripSinhInv m A h (w 0))
      (w 1 / swarmW14StripWidth ε δ (w 0))
  have hfwd_cd : ContDiff ℝ ∞ fwd := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact (swarmW14_contDiff_stripSinh m A h).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact ((swarmW14_contDiff_stripWidth ε δ).comp
        ((swarmW14_contDiff_stripSinh m A h).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hbwd_cd : ContDiff ℝ ∞ bwd := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact (swarmW14_contDiff_stripSinhInv m A h).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div
        ((swarmW14_contDiff_stripWidth ε δ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
        fun w => (lt_of_lt_of_le hδ (swarmW14_stripWidth_bounds hδ_le _).1).ne'
  { toFun := fwd
    invFun := bwd
    left_inv := fun u => by
      ext j; fin_cases j
      · change swarmW14StripSinhInv m A h (swarmW14StripSinh m A h (u 0)) = u 0
        exact swarmW14_stripSinh_left_inv hA hh (u 0)
      · change (swarmW14StripWidth ε δ (swarmW14StripSinh m A h (u 0)) * u 1) /
            swarmW14StripWidth ε δ (swarmW14StripSinh m A h (u 0)) = u 1
        exact mul_div_cancel_left₀ _ (lt_of_lt_of_le hδ (swarmW14_stripWidth_bounds hδ_le _).1).ne'
    right_inv := fun w => by
      have h0 : swarmW14StripSinh m A h (swarmW14StripSinhInv m A h (w 0)) = w 0 :=
        swarmW14_stripSinh_right_inv hA hh (w 0)
      ext j; fin_cases j
      · exact h0
      · change swarmW14StripWidth ε δ (swarmW14StripSinh m A h (swarmW14StripSinhInv m A h (w 0))) *
            (w 1 / swarmW14StripWidth ε δ (w 0)) = w 1
        rw [h0]
        exact mul_div_cancel₀ _ (lt_of_lt_of_le hδ (swarmW14_stripWidth_bounds hδ_le _).1).ne'
    continuous_toFun := hfwd_cd.continuous
    continuous_invFun := hbwd_cd.continuous }

private lemma contDiff_swarmW14StripCornerDiffeo {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_le : δ ≤ 15 * ε) : ContDiff ℝ ∞ (swarmW14StripCornerDiffeo hε hδ hδ_le) := by
  let m : ℝ := ((5 / 2 : ℝ) * ε - δ) / 2
  let h : ℝ := 1 / 4 + ((5 / 2 : ℝ) * ε + δ) / 2
  let A : ℝ := min (ε / 4) (δ / 3)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact (swarmW14_contDiff_stripSinh m A h).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact ((swarmW14_contDiff_stripWidth ε δ).comp
      ((swarmW14_contDiff_stripSinh m A h).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_swarmW14StripCornerDiffeo_symm {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_le : δ ≤ 15 * ε) : ContDiff ℝ ∞ (swarmW14StripCornerDiffeo hε hδ hδ_le).symm := by
  let m : ℝ := ((5 / 2 : ℝ) * ε - δ) / 2
  let h : ℝ := 1 / 4 + ((5 / 2 : ℝ) * ε + δ) / 2
  let A : ℝ := min (ε / 4) (δ / 3)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact (swarmW14_contDiff_stripSinhInv m A h).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div
      ((swarmW14_contDiff_stripWidth ε δ).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
      fun w => (lt_of_lt_of_le hδ (swarmW14_stripWidth_bounds hδ_le _).1).ne'

private lemma swarmW14_stripCornerDiffeo_bounds {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_le : δ ≤ 15 * ε) {u : Euc 2} (hu : u ∈ ClosedD2) :
    -(1 / 4 + δ) ≤ (swarmW14StripCornerDiffeo hε hδ hδ_le u) 0 ∧
    (swarmW14StripCornerDiffeo hε hδ hδ_le u) 0 ≤ 1 / 4 + (5 / 2 : ℝ) * ε ∧
    |(swarmW14StripCornerDiffeo hε hδ hδ_le u) 1| ≤
      swarmW14StripWidth ε δ ((swarmW14StripCornerDiffeo hε hδ hδ_le u) 0) := by
  have hu0 : |u 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.mp hu)
  have hu1 : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans (mem_closedBall_zero_iff.mp hu)
  let m : ℝ := ((5 / 2 : ℝ) * ε - δ) / 2
  let h : ℝ := 1 / 4 + ((5 / 2 : ℝ) * ε + δ) / 2
  let A0 : ℝ := min (ε / 4) (δ / 3)
  have hA0 : 0 < A0 := lt_min (by linarith) (by linarith)
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hbd := swarmW14_stripSinh_bounds (m := m) hA0 hh0 hu0
  have h0_eq : (swarmW14StripCornerDiffeo hε hδ hδ_le u) 0 = swarmW14StripSinh m A0 h (u 0) := rfl
  have h1_eq : (swarmW14StripCornerDiffeo hε hδ hδ_le u) 1 =
      swarmW14StripWidth ε δ (swarmW14StripSinh m A0 h (u 0)) * u 1 := rfl
  rw [h0_eq, h1_eq]
  refine ⟨by dsimp only [m, h] at hbd; linarith [hbd.1],
    by dsimp only [m, h] at hbd; linarith [hbd.2], ?_⟩
  have hφ_pos := lt_of_lt_of_le hδ (swarmW14_stripWidth_bounds hδ_le (swarmW14StripSinh m A0 h (u 0))).1
  rw [abs_mul, abs_of_pos hφ_pos]; nlinarith

private lemma swarmW14_stripCornerDiffeo_symm_mem_closedD2 {ε δ r_e : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_le : δ ≤ 15 * ε) (hr_e : r_e ≤ δ / 2) {w : Euc 2}
    (hw_lo : -(1 / 4 + r_e) ≤ w 0) (hw_hi : w 0 ≤ 1 / 4 + 2 * ε)
    (hw1 : |w 1| ≤ (8 / 15 : ℝ) * swarmW14StripWidth ε δ (w 0)) :
    (swarmW14StripCornerDiffeo hε hδ hδ_le).symm w ∈ ClosedD2 := by
  let m : ℝ := ((5 / 2 : ℝ) * ε - δ) / 2
  let h : ℝ := 1 / 4 + ((5 / 2 : ℝ) * ε + δ) / 2
  let A0 : ℝ := min (ε / 4) (δ / 3)
  have hA0 : 0 < A0 := lt_min (by linarith) (by linarith)
  have hh0 : 0 < h := by dsimp only [h]; linarith
  have hA0_le1 : A0 ≤ ε / 4 := min_le_left _ _
  have hA0_le2 : A0 ≤ δ / 3 := min_le_right _ _
  have hwm_lt : |w 0 - m| < h - A0 := by
    rw [abs_lt]; constructor
    · dsimp only [m, h]; linarith
    · dsimp only [m, h]; linarith
  have ht_lt : |swarmW14StripSinhInv m A0 h (w 0)| < 1 / 2 :=
    swarmW14_stripSinhInv_abs_lt_half hA0 hh0 hwm_lt
  have hφ_pos := lt_of_lt_of_le hδ (swarmW14_stripWidth_bounds hδ_le (w 0)).1
  have h0_eq : ((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w) 0 = swarmW14StripSinhInv m A0 h (w 0) := rfl
  have h1_eq : ((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w) 1 = w 1 / swarmW14StripWidth ε δ (w 0) := rfl
  rw [mem_closedBall_zero_iff]
  have hc0 : |((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w) 0| < 1 / 2 := by rw [h0_eq]; exact ht_lt
  have hc1 : |((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w) 1| ≤ 8 / 15 := by
    rw [h1_eq, abs_div, abs_of_pos hφ_pos, div_le_iff₀ hφ_pos]; exact hw1
  have hsq : ‖(swarmW14StripCornerDiffeo hε hδ hδ_le).symm w‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w) 0),
      abs_nonneg (((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w) 1)]
  nlinarith [norm_nonneg ((swarmW14StripCornerDiffeo hε hδ hδ_le).symm w)]

private lemma swarmW14_ofGlobalDiffeoEllipse_unit_disc (Ψ : Euc 2 ≃ₜ Euc 2)
    (h1 : ContDiff ℝ ∞ Ψ) (h2 : ContDiff ℝ ∞ Ψ.symm) :
    (EmbeddedDisc2D.ofGlobalDiffeoEllipse Ψ h1 h2 0 zero_lt_one zero_lt_one).disc = Ψ '' ClosedD2 := by
  ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    change Ψ u = Ψ (0 + WithLp.toLp 2 ![1 * u 0, 1 * u 1])
    congr 1; rw [zero_add]; ext j; fin_cases j <;> simp
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    change Ψ (0 + WithLp.toLp 2 ![1 * u 0, 1 * u 1]) = Ψ u
    congr 1; rw [zero_add]; ext j; fin_cases j <;> simp

private lemma swarmW14_meridianNormal_lt_two (side : Bool) :
    (if side then swarmMeridianNormalB 1 else swarmMeridianNormalA 1) < 2 := by
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
      simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
    rw [h1]; nlinarith [Real.sin_le_one (1 / 16)]
  · simp only [↓reduceIte]
    have h1 : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
      simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
    rw [h1]; nlinarith [Real.sin_le_one (1 / 16)]

end StripCornerPure

section StripCornerCover

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW14_stripDiffeo_eq_of_D (col : SwarmW04HCollarData A)
    {D₂ : Stage3DiscWhitneyArcs_A4 A}
    (hD : col.D = D₂) (k : D₂.κ) (side : Bool) (w : Euc 2) :
    swarmW04HStripDiffeo col (hD ▸ k) side w =
      D₂.stripMap k side (mkEuc2 (w 0) (D₂.stripY k side + w 1)) := by
  rw [swarmW04HStripDiffeo_apply]; cases hD; rfl

private lemma swarmW14_pairArcIndex_eq_of_D (col : SwarmW04HCollarData A)
    {D₂ : Stage3DiscWhitneyArcs_A4 A}
    (hD : col.D = D₂) (k : D₂.κ) (side : Bool) :
    pairArcIndex A col.D.pair (hD ▸ k, side) = pairArcIndex A D₂.pair (k, side) := by
  cases hD; rfl

private lemma swarmW14_stripMargin_eq_of_D (col : SwarmW04HCollarData A)
    {D₂ : Stage3DiscWhitneyArcs_A4 A}
    (hD : col.D = D₂) (k : D₂.κ) (side : Bool) :
    col.D.stripMargin (hD ▸ k) side = D₂.stripMargin k side := by
  cases hD; rfl

private lemma swarmW14_cast_D_inj {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A}
    (hD : D₁ = D₂) {k₁ k₂ : D₂.κ} (hEq : (hD ▸ k₁ : D₁.κ) = (hD ▸ k₂ : D₁.κ)) : k₁ = k₂ := by
  cases hD; exact hEq

private lemma swarmW14_core_in_collar_mem_tight_rect (col : SwarmW04HCollarData A)
    (hre_m : ∀ k s, col.r_e k < col.D.stripMargin k s / 2)
    (i : ι) (u : ClosedD2) (k : col.D.κ)
    (hmem : (A.F i).core u ∈ Set.range (col.outerCollar k).collarMap) :
    ∃ side : Bool, pairArcIndex A col.D.pair (k, side) = i ∧
      |((swarmW04HStripDiffeo col k side).symm u.1) 0| ≤ 1 / 4 + col.r_e k ∧
      |((swarmW04HStripDiffeo col k side).symm u.1) 1| ≤ col.r_e k := by
  rcases hmem with ⟨p, hp⟩
  set x : Euc4 := handleToEuc4 p.1
  have hx_dom : x ∈ close2CollarDomain := outerCollarAnnulus_mem_close2CollarDomain p
  have hcol_eq : col.collarExt k x = (A.F i).core u := (col.collarExt_eq k p).trans hp
  have hobs : col.collarExt k x ∈ stage3WhitneyObstacle P A.F := by
    rw [hcol_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, u, rfl⟩)
  have hsh := (col.collarExt_obstacle_iff k x hx_dom).mp hobs
  obtain ⟨hy0, hy1, hy3⟩ := swarmW04H_thickening_parabLensBdry4D_coord_bounds
    (close2CollarEmbed_mem_thickening (col.hr_e_pos k) (col.hr_e_le k) hx_dom)
  have hresolve : ∀ (side₀ : Bool) (u' : ClosedD2) (w' : Euc 2),
      u'.1 = swarmW04HStripDiffeo col k side₀ w' →
      |w' 0| ≤ 1 / 4 + col.r_e k → |w' 1| ≤ col.r_e k →
      (A.F i).core u = (A.F (pairArcIndex A col.D.pair (k, side₀))).core u' →
      ∃ side : Bool, pairArcIndex A col.D.pair (k, side) = i ∧
        |((swarmW04HStripDiffeo col k side).symm u.1) 0| ≤ 1 / 4 + col.r_e k ∧
        |((swarmW04HStripDiffeo col k side).symm u.1) 1| ≤ col.r_e k := fun side₀ u' w' hu' hw0 hw1 hEq => by
    by_cases hsame : (i, u) = (pairArcIndex A col.D.pair (k, side₀), u')
    · have hi : pairArcIndex A col.D.pair (k, side₀) = i := (Prod.mk.inj hsame).1.symm
      have hu : u.1 = u'.1 := congrArg Subtype.val (Prod.mk.inj hsame).2
      refine ⟨side₀, hi, ?_, ?_⟩
      · rw [hu, hu', (swarmW04HStripDiffeo col k side₀).symm_apply_apply]; exact hw0
      · rw [hu, hu', (swarmW04HStripDiffeo col k side₀).symm_apply_apply]; exact hw1
    · obtain ⟨l, s, hcas⟩ := col.D.covers i (pairArcIndex A col.D.pair (k, side₀)) u u' hsame hEq
      have hloc : ∀ b' : Bool, (col.D.pair l).endpoint b' s = (pairArcIndex A col.D.pair (k, side₀), u') →
          (l, b') = (k, side₀) := fun b' hpt => by
        by_contra hne
        have hidx : pairArcIndex A col.D.pair (l, b') = pairArcIndex A col.D.pair (k, side₀) := by
          have := congrArg Prod.fst hpt; cases b' <;> exact this
        have hu'_end : u'.1 = col.D.stripMap l b' (WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), col.D.stripY l b']) := by
          rw [← congrArg (fun q : ι × ClosedD2 => q.2.1) hpt]
          cases s; exact (col.D.stripLo l b').symm; exact (col.D.stripHi l b').symm
        rw [hu', swarmW04HStripDiffeo_apply, col.D.stripMap_same k l side₀ b' hidx.symm] at hu'_end
        have hy := congrArg (fun q : Euc 2 => q 1) ((col.D.stripMap l b').injective hu'_end)
        change col.D.stripY k side₀ + w' 1 = col.D.stripY l b' at hy
        have hsep := col.D.stripSep k l side₀ b' (Ne.symm hne) hidx.symm
        have hdiff : |col.D.stripY k side₀ - col.D.stripY l b'| = |w' 1| := by
          rw [show col.D.stripY k side₀ - col.D.stripY l b' = -(w' 1) by linarith, abs_neg]
        linarith [hre_m k side₀, col.hr_e_pos k]
      have hend_rect : ∀ b₁ : Bool,
          |((swarmW04HStripDiffeo col k b₁).symm ((col.D.pair k).endpoint b₁ s).2.1) 0| ≤ 1 / 4 + col.r_e k ∧
          |((swarmW04HStripDiffeo col k b₁).symm ((col.D.pair k).endpoint b₁ s).2.1) 1| ≤ col.r_e k := fun b₁ => by
        let w_end : Euc 2 := mkEuc2 (if s then 1 / 4 else -(1 / 4)) 0
        have heq_end : swarmW04HStripDiffeo col k b₁ w_end = ((col.D.pair k).endpoint b₁ s).2.1 := by
          rw [swarmW04HStripDiffeo_apply]
          have : mkEuc2 (w_end 0) (col.D.stripY k b₁ + w_end 1) =
              WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), col.D.stripY k b₁] := by
            ext j; fin_cases j <;> simp [w_end, mkEuc2]
          rw [this]; cases s; exact col.D.stripLo k b₁; exact col.D.stripHi k b₁
        rw [← heq_end, (swarmW04HStripDiffeo col k b₁).symm_apply_apply]
        exact ⟨by cases s <;> simp [w_end, mkEuc2] <;> linarith [col.hr_e_pos k],
          by simp [w_end, mkEuc2]; exact (col.hr_e_pos k).le⟩
      rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hlk : l = k := (Prod.mk.inj (hloc false h2)).1; subst hlk
        exact ⟨true, (Prod.mk.inj h1).1, by rw [← (Prod.mk.inj h1).2]; exact (hend_rect true).1,
          by rw [← (Prod.mk.inj h1).2]; exact (hend_rect true).2⟩
      · have hlk : l = k := (Prod.mk.inj (hloc true h1)).1; subst hlk
        exact ⟨false, (Prod.mk.inj h2).1, by rw [← (Prod.mk.inj h2).2]; exact (hend_rect false).1,
          by rw [← (Prod.mk.inj h2).2]; exact (hend_rect false).2⟩
  rcases hsh with ⟨qF, hqF⟩ | ⟨qG, hqG⟩
  · set s := close2CollarEmbed (col.r_e k) x 1
    set t := close2CollarEmbed (col.r_e k) x 3
    let w : Euc 2 := mkEuc2 (s / 4) (if col.orient k then -t else t)
    have hw0 : |w 0| ≤ 1 / 4 + col.r_e k := by
      change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [col.hr_e_pos k]
    have hw1 : |w 1| ≤ col.r_e k := by
      change |if col.orient k then -t else t| ≤ _
      have : |if col.orient k then -t else t| = |t| := by cases col.orient k <;> simp
      rw [this]; linarith
    have hbox : swarmW04HStripDiffeo col k true w ∈ swarmW04HStripOpenBox col k true :=
      ⟨w, ⟨by linarith [hre_m k true, col.hr_e_pos k], by linarith [hre_m k true, col.hr_e_pos k]⟩, rfl⟩
    let u' : ClosedD2 := ⟨swarmW04HStripDiffeo col k true w,
      ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 col k true hbox)⟩
    have hcol_u' : col.collarExt k x = (A.F (pairArcIndex A col.D.pair (k, true))).core u' := by
      have hce_eq : close2CollarEmbed (col.r_e k) x = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        rw [← hqF]; congr 1; ext j; fin_cases j
        · have := congrArg (fun p : Euc4 => p 1) hqF; simpa [s, parabSheetF] using this
        · have := congrArg (fun p : Euc4 => p 3) hqF; simpa [t, parabSheetF] using this
      rw [col.collarExt_def k x, hce_eq, topTwistDiffeo_fixes_parabSheetF]
      have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
      have hw1_fl : (if col.orient k then -w 1 else w 1) = t := by
        change (if col.orient k then -(if col.orient k then -t else t) else (if col.orient k then -t else t)) = t
        cases col.orient k <;> simp
      have hEq := swarmW04H_strip_sheet_eq col k true (w := w)
        (by rw [h4w0]; linarith [col.hr_e_ρ k])
        (by have : |w 1| = |t| := by change |if col.orient k then -t else t| = |t|; cases col.orient k <;> simp
            rw [this]; linarith [col.hr_e_ρ k])
      simp only [↓reduceIte] at hEq; rw [h4w0, hw1_fl] at hEq; rw [hEq]
      exact (A.F (pairArcIndex A col.D.pair (k, true))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
    exact hresolve true u' w rfl hw0 hw1 (hcol_eq.symm.trans hcol_u')
  · set t := close2CollarEmbed (col.r_e k) x 0
    set s := close2CollarEmbed (col.r_e k) x 1
    let w : Euc 2 := mkEuc2 (s / 4) t
    have hw0 : |w 0| ≤ 1 / 4 + col.r_e k := by
      change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [col.hr_e_pos k]
    have hw1 : |w 1| ≤ col.r_e k := by change |t| ≤ _; linarith
    have hbox : swarmW04HStripDiffeo col k false w ∈ swarmW04HStripOpenBox col k false :=
      ⟨w, ⟨by linarith [hre_m k false, col.hr_e_pos k], by linarith [hre_m k false, col.hr_e_pos k]⟩, rfl⟩
    let u' : ClosedD2 := ⟨swarmW04HStripDiffeo col k false w,
      ball_subset_closedBall (swarmW04HStripOpenBox_subset_openD2 col k false hbox)⟩
    have hcol_u' : col.collarExt k x = (A.F (pairArcIndex A col.D.pair (k, false))).core u' := by
      have hce_eq : close2CollarEmbed (col.r_e k) x = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        rw [← hqG]; congr 1; ext j; fin_cases j
        · have := congrArg (fun p : Euc4 => p 0) hqG; simpa [t, parabSheetG] using this
        · have := congrArg (fun p : Euc4 => p 1) hqG; simpa [s, parabSheetG] using this
      rw [col.collarExt_def k x, hce_eq, topTwistDiffeo_fixes_parabSheetG]
      have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
      have hw1_eq : w 1 = t := rfl
      have hEq := swarmW04H_strip_sheet_eq col k false (w := w)
        (by rw [h4w0]; linarith [col.hr_e_ρ k])
        (by rw [hw1_eq]; linarith [col.hr_e_ρ k])
      simp only [Bool.false_eq_true, ↓reduceIte] at hEq; rw [h4w0, hw1_eq] at hEq; rw [hEq]
      exact (A.F (pairArcIndex A col.D.pair (k, false))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
    exact hresolve false u' w rfl hw0 hw1 (hcol_eq.symm.trans hcol_u')

private lemma swarmW14_stripCorner_hi_mem_B11_corner
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ) (side : Bool)
    {x : ClosedD2} {w : Euc 2}
    (hx : x.1 = swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side w)
    (hw0_lo : 1 / 4 - 3 * B0.ε_c k ≤ w 0)
    (hw0_hi : w 0 ≤ 1 / 4 + (5 / 2 : ℝ) * B0.ε_c k)
    (hw1 : |w 1| ≤ 15 * B0.ε_c k) :
    (A.F (pairArcIndex A B0.B11.F.D.pair (k, side))).core x ∈
      (B0.B11.cornerChart k).chart.imgBall := by
  let F := B0.B11.F
  have hε0 : 0 < B0.ε_c k := by rw [B0.hε_c_eq k]; exact mul_pos (B0.hs_c_pos k) (B0.B11.hε_c_pos k)
  have hε_le : B0.ε_c k ≤ 1 / 64 := by
    rw [B0.hε_c_eq k]; nlinarith [B0.hs_c_le k, B0.B11.hε_c_pos k, B0.B11.hε_c_le k]
  have hεB_pos : 0 < B0.B11.ε_c k := B0.B11.hε_c_pos k
  set s : ℝ := 4 * w 0
  have hs_lo : 1 - 12 * B0.ε_c k ≤ s := by dsimp only [s]; linarith
  have hs_hi : s ≤ 1 + 10 * B0.ε_c k := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_abs : |s| ≤ 1 + F.ρ_c k / 4 := by
    rw [abs_of_pos hs_pos]; linarith [B0.hε_c_ρc k]
  have hw1_lt : |w 1| < F.ρ_c k / 4 := lt_of_le_of_lt hw1 (by linarith [B0.hε_c_ρc k])
  have h1ms2 : |1 - s ^ 2| ≤ 26 * B0.ε_c k := by
    have hfac : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
    rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < 1 + s)]
    have h1ms : |1 - s| ≤ 12 * B0.ε_c k := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (1 - s)]
  have hx_eq : x.1 = F.D.stripMap k side (mkEuc2 (w 0) (F.D.stripY k side + w 1)) :=
    hx.trans (swarmW14_stripDiffeo_eq_of_D B0.col B0.hcol_D k side w)
  have hq1_le : |1 - s ^ 2| / B0.B11.ε_c k ≤ 26 / 16 := by
    rw [div_le_iff₀ hεB_pos]
    have hsc := B0.hs_c_le k
    have heq := B0.hε_c_eq k
    nlinarith [h1ms2]
  have hq2_le : |w 1| / B0.B11.ε_c k ≤ 15 / 16 := by
    rw [div_le_iff₀ hεB_pos]
    have hsc := B0.hs_c_le k
    have heq := B0.hε_c_eq k
    nlinarith [hw1]
  cases side
  · let t : ℝ := w 1
    let z : Euc4 := mkEuc4 0 0 ((1 - s ^ 2) / B0.B11.ε_c k) (t / B0.B11.ε_c k)
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 ≤ 4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [z, mkEuc4, Real.norm_eq_abs]
        have h1 : ((1 - s ^ 2) / B0.B11.ε_c k) ^ 2 ≤ (26 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hεB_pos]
          exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg (1 - s ^ 2)) hεB_pos.le]) hq1_le
        have h2 : (t / B0.B11.ε_c k) ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hεB_pos]
          exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg t) hεB_pos.le]) hq2_le
        have h1' : (|1 - s ^ 2| / |B0.B11.ε_c k|) ^ 2 = ((1 - s ^ 2) / B0.B11.ε_c k) ^ 2 := by
          rw [div_pow, div_pow, sq_abs, sq_abs]
        have h2' : (|t| / |B0.B11.ε_c k|) ^ 2 = (t / B0.B11.ε_c k) ^ 2 := by
          rw [div_pow, div_pow, sq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg z]
    have hcor : close2CornerEmbedUnit true (B0.B11.ε_c k • z) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
      apply euc4_ext
      · change B0.B11.ε_c k * (t / B0.B11.ε_c k) = t; exact mul_div_cancel₀ _ hεB_pos.ne'
      · change (1 : ℝ) * Real.sqrt (1 - (B0.B11.ε_c k * 0 + B0.B11.ε_c k * ((1 - s ^ 2) / B0.B11.ε_c k))) = s
        rw [mul_zero, zero_add, mul_div_cancel₀ _ hεB_pos.ne', one_mul, show 1 - (1 - s ^ 2) = s ^ 2 by ring,
          Real.sqrt_sq hs_pos.le]
      · change B0.B11.ε_c k * ((1 - s ^ 2) / B0.B11.ε_c k) - B0.B11.ε_c k * 0 = 1 - s ^ 2
        rw [mul_zero, sub_zero, mul_div_cancel₀ _ hεB_pos.ne']
      · change B0.B11.ε_c k * 0 = 0; ring
    have hEq_pt : (A.F (pairArcIndex A F.D.pair (k, false))).core x =
        (B0.B11.cornerChart k).chart.scaledEmbed z := by
      rw [B0.B11.corner_scaledEmbed_eq k z hz4, hcor, F.Φ_G k t s hs_abs hw1_lt]
      have hz4' : (WithLp.toLp 2 ![t, s, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![t, s], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
      rw [hz4']; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hbase : F.D.secondStripBase k (WithLp.toLp 2 ![t, s]) = x.1 := by
        rw [hx_eq]; apply congrArg (F.D.stripMap k false); ext j; fin_cases j
        · change s / 4 = w 0; dsimp only [s]; ring
        · change F.D.stripY k false + t = F.D.stripY k false + w 1; rfl
      rw [hbase]
      exact ((A.F (F.D.pair k).secondDisc).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [hEq_pt]
    exact (B0.B11.cornerChart k).chart.scaledEmbed_subset_imgBall (B0.B11.cornerChart k).scale_four.le ⟨z, hz4, rfl⟩
  · let t : ℝ := if F.orient k then -w 1 else w 1
    have ht_abs : |t| = |w 1| := by dsimp only [t]; cases F.orient k <;> simp
    let z : Euc4 := mkEuc4 ((1 - s ^ 2) / B0.B11.ε_c k) (t / B0.B11.ε_c k) 0 0
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 ≤ 4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [z, mkEuc4, Real.norm_eq_abs]
        have h1 : ((1 - s ^ 2) / B0.B11.ε_c k) ^ 2 ≤ (26 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hεB_pos]
          exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg (1 - s ^ 2)) hεB_pos.le]) hq1_le
        have h2 : (t / B0.B11.ε_c k) ^ 2 ≤ (15 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs, abs_div, abs_of_pos hεB_pos, ht_abs]
          exact sq_le_sq' (by linarith [div_nonneg (abs_nonneg (w 1)) hεB_pos.le]) hq2_le
        have h1' : (|1 - s ^ 2| / |B0.B11.ε_c k|) ^ 2 = ((1 - s ^ 2) / B0.B11.ε_c k) ^ 2 := by
          rw [div_pow, div_pow, sq_abs, sq_abs]
        have h2' : (|t| / |B0.B11.ε_c k|) ^ 2 = (t / B0.B11.ε_c k) ^ 2 := by
          rw [div_pow, div_pow, sq_abs, sq_abs]
        linarith
      nlinarith [norm_nonneg z]
    have hcor : close2CornerEmbedUnit true (B0.B11.ε_c k • z) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
      apply euc4_ext
      · change B0.B11.ε_c k * 0 = 0; ring
      · change (1 : ℝ) * Real.sqrt (1 - (B0.B11.ε_c k * ((1 - s ^ 2) / B0.B11.ε_c k) + B0.B11.ε_c k * 0)) = s
        rw [mul_zero, add_zero, mul_div_cancel₀ _ hεB_pos.ne', one_mul, show 1 - (1 - s ^ 2) = s ^ 2 by ring,
          Real.sqrt_sq hs_pos.le]
      · change B0.B11.ε_c k * 0 - B0.B11.ε_c k * ((1 - s ^ 2) / B0.B11.ε_c k) = s ^ 2 - 1
        rw [mul_zero, zero_sub, mul_div_cancel₀ _ hεB_pos.ne']; ring
      · change B0.B11.ε_c k * (t / B0.B11.ε_c k) = t; exact mul_div_cancel₀ _ hεB_pos.ne'
    have hEq_pt : (A.F (pairArcIndex A F.D.pair (k, true))).core x =
        (B0.B11.cornerChart k).chart.scaledEmbed z := by
      rw [B0.B11.corner_scaledEmbed_eq k z hz4, hcor, F.Φ_F k s t hs_abs (ht_abs ▸ hw1_lt)]
      have hz4' : (WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![s, t], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
      rw [hz4']; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![s, t])) = x.1 := by
        rw [hx_eq]; apply congrArg (F.D.stripMap k true); ext j; fin_cases j
        · cases ho : F.orient k <;> simp [stage3ArcAffine, flipEuc2, mkEuc2, s]
        · cases ho : F.orient k <;> simp [stage3ArcAffine, flipEuc2, mkEuc2, t, ho]
      rw [hbase]
      exact ((A.F (F.D.pair k).firstDisc).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [hEq_pt]
    exact (B0.B11.cornerChart k).chart.scaledEmbed_subset_imgBall (B0.B11.cornerChart k).scale_four.le ⟨z, hz4, rfl⟩

private lemma swarmW14_ε_c_pos (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ) :
    0 < B0.ε_c k := by
  rw [B0.hε_c_eq k]; exact mul_pos (B0.hs_c_pos k) (B0.B11.hε_c_pos k)

private lemma swarmW14_δ_s_le_15ε (B0 : SwarmW14PreCleanBundle η_fill P A)
    (k : B0.B11.F.D.κ) (side : Bool) : B0.δ_s (B0.hcol_D ▸ k) side ≤ 15 * B0.ε_c k := by
  have hε := swarmW14_ε_c_pos B0 k
  have hlt2 := swarmW14_meridianNormal_lt_two side
  cases side
  · have h1 := B0.hδ_s_lt_merA k
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt2; nlinarith
  · have h1 := B0.hδ_s_lt_merB k
    simp only [↓reduceIte] at hlt2; nlinarith

private def swarmW14StripCornerTheta (B0 : SwarmW14PreCleanBundle η_fill P A)
    (k : B0.B11.F.D.κ) (side : Bool) : Euc 2 ≃ₜ Euc 2 :=
  swarmW14StripCornerDiffeo (swarmW14_ε_c_pos B0 k) (B0.hδ_s_pos (B0.hcol_D ▸ k) side)
    (swarmW14_δ_s_le_15ε B0 k side)

private lemma contDiff_swarmW14StripCornerPsi (B0 : SwarmW14PreCleanBundle η_fill P A)
    (k : B0.B11.F.D.κ) (side : Bool) :
    ContDiff ℝ ∞ ⇑((swarmW14StripCornerTheta B0 k side).trans (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side)) :=
  (contDiff_swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).comp
    (contDiff_swarmW14StripCornerDiffeo (swarmW14_ε_c_pos B0 k) (B0.hδ_s_pos (B0.hcol_D ▸ k) side)
      (swarmW14_δ_s_le_15ε B0 k side))

private lemma contDiff_swarmW14StripCornerPsi_symm (B0 : SwarmW14PreCleanBundle η_fill P A)
    (k : B0.B11.F.D.κ) (side : Bool) :
    ContDiff ℝ ∞ ⇑((swarmW14StripCornerTheta B0 k side).trans (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side)).symm :=
  (contDiff_swarmW14StripCornerDiffeo_symm (swarmW14_ε_c_pos B0 k) (B0.hδ_s_pos (B0.hcol_D ▸ k) side)
    (swarmW14_δ_s_le_15ε B0 k side)).comp
    (contDiff_swarmW04HStripDiffeo_symm B0.col (B0.hcol_D ▸ k) side)

private def swarmW14StripCornerDisc (B0 : SwarmW14PreCleanBundle η_fill P A)
    (k : B0.B11.F.D.κ) (side : Bool) : EmbeddedDisc2D :=
  EmbeddedDisc2D.ofGlobalDiffeoEllipse
    ((swarmW14StripCornerTheta B0 k side).trans (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side))
    (contDiff_swarmW14StripCornerPsi B0 k side)
    (contDiff_swarmW14StripCornerPsi_symm B0 k side)
    0 zero_lt_one zero_lt_one

private lemma swarmW14_stripCornerDisc_eq_img (B0 : SwarmW14PreCleanBundle η_fill P A)
    (k : B0.B11.F.D.κ) (side : Bool) :
    (swarmW14StripCornerDisc B0 k side).disc =
      ((swarmW14StripCornerTheta B0 k side).trans (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side)) '' ClosedD2 :=
  swarmW14_ofGlobalDiffeoEllipse_unit_disc _ _ _

/-- **Finite Pairwise-Disjoint Strip+Corner `EmbeddedDisc2D` Cover on Casson Disc `A.F i`**:
Covers ALL points of `(⋃ k, outerCollar k) ∪ (⋃ k, slipChart k.imgBall)` on `A.F i` using
explicit `EmbeddedDisc2D.ofGlobalDiffeoEllipse` discs strictly inside `OpenD2`, while avoiding
BOTH `B0.B11.CF.x₀ i` AND ALL sub-lens hits `S_subHits`! -/
theorem swarmW14_stripCornerDiscs_on_disc
    (B0 : SwarmW14PreCleanBundle η_fill P A) (i : ι) :
    ∃ (N : ℕ) (E : Fin N → EmbeddedDisc2D),
      (∀ r : Fin N, (E r).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ : Fin N => Disjoint (E r₁).disc (E r₂).disc) ∧
      (∀ r : Fin N, (B0.B11.CF.x₀ i).1 ∉ (E r).disc) ∧
      (∀ (r : Fin N) (x : ClosedD2) (l : B0.B11.F.D.κ),
        (A.F i).core x ∈ (B0.B11.F.W l).wCore ''
          (lensInnerMap (B0.B11.ε_lens l) '' Metric.closedBall (0 : Euc 2) (1 + B0.B11.ε_lens l ^ 2 / 8)) →
        x.1 ∉ (E r).disc) ∧
      (∀ x : ClosedD2,
        (A.F i).core x ∈ (⋃ k : B0.B11.F.D.κ, Set.range (B0.col.outerCollar (B0.hcol_D ▸ k)).collarMap) ∪
          (⋃ k : B0.B11.F.D.κ, (B0.slipChart k).chart.imgBall) →
        ∃ r : Fin N, x.1 ∈ (E r).disc) := by
  classical
  let F := B0.B11.F
  have hε_pos : ∀ k : F.D.κ, 0 < B0.ε_c k := fun k => by
    rw [B0.hε_c_eq k]; exact mul_pos (B0.hs_c_pos k) (B0.B11.hε_c_pos k)
  have hδ_le_15ε : ∀ (k : F.D.κ) (side : Bool), B0.δ_s (B0.hcol_D ▸ k) side ≤ 15 * B0.ε_c k := fun k side => by
    have hlt2 := swarmW14_meridianNormal_lt_two side
    cases side
    · have h1 := B0.hδ_s_lt_merA k
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt2
      nlinarith [hε_pos k]
    · have h1 := B0.hδ_s_lt_merB k
      simp only [↓reduceIte] at hlt2
      nlinarith [hε_pos k]
  let S_arcs : Set (F.D.κ × Bool) := {a | pairArcIndex A F.D.pair a = i}
  have hS_fin : S_arcs.Finite := by
    have hcol_fin := swarmW04H_finite_arcs_on_disc B0.col i
    let f : F.D.κ × Bool → B0.col.D.κ × Bool := fun a => (B0.hcol_D ▸ a.1, a.2)
    have hf_inj : Function.Injective f := fun a b h => by
      have h1 : B0.hcol_D ▸ a.1 = B0.hcol_D ▸ b.1 := congrArg Prod.fst h
      have h2 : (f a).2 = (f b).2 := congrArg Prod.snd h
      have h1' : a.1 = b.1 := swarmW14_cast_D_inj B0.hcol_D h1
      exact Prod.ext h1' h2
    refine hcol_fin.preimage hf_inj.injOn |>.subset fun a ha => ?_
    change pairArcIndex A B0.col.D.pair (B0.hcol_D ▸ a.1, a.2) = i
    rw [swarmW14_pairArcIndex_eq_of_D B0.col B0.hcol_D a.1 a.2]; exact ha
  obtain ⟨N, ⟨e⟩⟩ : ∃ N : ℕ, Nonempty (Fin N ≃ S_arcs) := by
    let _ : Fintype S_arcs := hS_fin.fintype
    exact ⟨Fintype.card S_arcs, ⟨(Fintype.equivFin S_arcs).symm⟩⟩
  let E : Fin N → EmbeddedDisc2D := fun r => swarmW14StripCornerDisc B0 (e r).1.1 (e r).1.2
  have hE_strip_props : ∀ r {y : Euc 2}, y ∈ (E r).disc →
      let k := (e r).1.1;
      let side := (e r).1.2;
      let w := (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm y;
      -(1 / 4 + B0.δ_s (B0.hcol_D ▸ k) side) ≤ w 0 ∧
      w 0 ≤ 1 / 4 + (5 / 2 : ℝ) * B0.ε_c k ∧
      |w 1| ≤ swarmW14StripWidth (B0.ε_c k) (B0.δ_s (B0.hcol_D ▸ k) side) (w 0) := by
    intro r y hy
    change y ∈ (swarmW14StripCornerDisc B0 (e r).1.1 (e r).1.2).disc at hy
    rw [swarmW14_stripCornerDisc_eq_img] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    set k := (e r).1.1
    set side := (e r).1.2
    have hw_eq : (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm
        (((swarmW14StripCornerTheta B0 k side).trans (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side)) u) =
        swarmW14StripCornerTheta B0 k side u :=
      (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm_apply_apply _
    dsimp only
    rw [hw_eq]
    exact swarmW14_stripCornerDiffeo_bounds (hε_pos k) (B0.hδ_s_pos (B0.hcol_D ▸ k) side) (hδ_le_15ε k side) hu
  have hE_box : ∀ r, (E r).disc ⊆ swarmW04HStripOpenBox B0.col (B0.hcol_D ▸ (e r).1.1) (e r).1.2 := by
    intro r y hy
    have hp := hE_strip_props r hy
    dsimp only at hp
    set k := (e r).1.1
    set side := (e r).1.2
    set w := (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm y
    have hm_eq := swarmW14_stripMargin_eq_of_D B0.col B0.hcol_D k side
    refine ⟨w, ⟨?_, ?_⟩, (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply y⟩
    · rw [abs_lt]; constructor
      · linarith [hp.1, B0.hδ_s_lt (B0.hcol_D ▸ k) side]
      · linarith [hp.2.1, B0.hε_c_margin k side, hm_eq, hε_pos k]
    · have hφ_le := (swarmW14_stripWidth_bounds (hδ_le_15ε k side) (w 0)).2
      linarith [hp.2.2, hφ_le, B0.hε_c_margin k side, hm_eq, hε_pos k]
  have hE_sub_open : ∀ r, (E r).disc ⊆ OpenD2 := fun r =>
    (hE_box r).trans (swarmW04HStripOpenBox_subset_openD2 B0.col _ _)
  have hE_pw : Pairwise fun r₁ r₂ : Fin N => Disjoint (E r₁).disc (E r₂).disc := by
    intro r₁ r₂ hne
    have ha_ne : (B0.hcol_D ▸ (e r₁).1.1, (e r₁).1.2) ≠ (B0.hcol_D ▸ (e r₂).1.1, (e r₂).1.2) := by
      intro hEq
      have h1 : (e r₁).1.1 = (e r₂).1.1 := swarmW14_cast_D_inj B0.hcol_D (Prod.mk.inj hEq).1
      have h2 : (e r₁).1.2 = (e r₂).1.2 := (Prod.mk.inj hEq).2
      exact hne (e.injective (Subtype.ext (Prod.ext h1 h2)))
    have hidx : pairArcIndex A B0.col.D.pair (B0.hcol_D ▸ (e r₁).1.1, (e r₁).1.2) =
        pairArcIndex A B0.col.D.pair (B0.hcol_D ▸ (e r₂).1.1, (e r₂).1.2) := by
      rw [swarmW14_pairArcIndex_eq_of_D B0.col B0.hcol_D, swarmW14_pairArcIndex_eq_of_D B0.col B0.hcol_D]
      exact (e r₁).2.trans (e r₂).2.symm
    exact (swarmW04HStripOpenBox_disjoint B0.col ha_ne hidx).mono (hE_box r₁) (hE_box r₂)
  have hE_classify : ∀ (r : Fin N) (x : ClosedD2), x.1 ∈ (E r).disc →
      x.1 ∈ swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ (e r).1.1) (e r).1.2 ''
        {w : Euc 2 | |w 0| ≤ 1 / 4 + B0.δ_s (B0.hcol_D ▸ (e r).1.1) (e r).1.2 ∧
          |w 1| ≤ B0.δ_s (B0.hcol_D ▸ (e r).1.1) (e r).1.2} ∨
      (A.F i).core x ∈ (B0.B11.cornerChart (e r).1.1).chart.imgBall := by
    intro r x hx
    set k := (e r).1.1
    set side := (e r).1.2
    have hi : pairArcIndex A F.D.pair (k, side) = i := (e r).2
    have hp := hE_strip_props r hx
    set w := (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm x.1
    by_cases hw_lo : w 0 ≤ 1 / 4 - 3 * B0.ε_c k
    · left
      refine ⟨w, ⟨?_, ?_⟩, (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply x.1⟩
      · rw [abs_le]; exact ⟨hp.1, by linarith [hε_pos k, B0.hδ_s_pos (B0.hcol_D ▸ k) side]⟩
      · have hφ := swarmW14_stripWidth_eq_lo (δ := B0.δ_s (B0.hcol_D ▸ k) side) (hε_pos k) hw_lo
        linarith [hp.2.2]
    · right
      push Not at hw_lo
      rw [← hi]
      exact swarmW14_stripCorner_hi_mem_B11_corner B0 k side
        ((swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply x.1).symm
        hw_lo.le hp.2.1 (hp.2.2.trans (swarmW14_stripWidth_bounds (hδ_le_15ε k side) (w 0)).2)
  refine ⟨N, E, hE_sub_open, hE_pw, ?_, ?_, ?_⟩
  · intro r hmem
    rcases hE_classify r (B0.B11.CF.x₀ i) hmem with hstrip | hcor
    · have hi : pairArcIndex A B0.col.D.pair (B0.hcol_D ▸ (e r).1.1, (e r).1.2) = i := by
        rw [swarmW14_pairArcIndex_eq_of_D B0.col B0.hcol_D]; exact (e r).2
      rw [← hi] at hstrip
      exact B0.hδ_s_avoid_dual (B0.hcol_D ▸ (e r).1.1) (e r).1.2 hstrip
    · have hNk : (A.F i).core (B0.B11.CF.x₀ i) ∈ F.N (e r).1.1 :=
        interior_subset (B0.B11.corner_imgBall_sub_N _ hcor)
      exact Set.disjoint_left.mp (F.N_avoid _) hNk
        (Or.inr (mem_iUnion.mpr ⟨i, B0.B11.CF.u₀ i, (B0.B11.CF.diag_eq i).symm⟩))
  · intro r x l hxl hmem
    rcases hE_classify r x hmem with hstrip | hcor
    · have hi : pairArcIndex A B0.col.D.pair (B0.hcol_D ▸ (e r).1.1, (e r).1.2) = i := by
        rw [swarmW14_pairArcIndex_eq_of_D B0.col B0.hcol_D]; exact (e r).2
      exact B0.hδ_s_avoid_subHits (B0.hcol_D ▸ (e r).1.1) (e r).1.2 x l (by rwa [hi]) hstrip
    · by_cases hlk : (e r).1.1 = l
      · rw [hlk] at hcor
        exact Set.disjoint_left.mp (B0.B11.corner_disj_own_subLens l) hcor hxl
      · obtain ⟨p, hp_sub, hp_eq⟩ := hxl
        obtain ⟨v', hv', heq'⟩ := B0.B11.col_sub_lens_coreParam l hp_sub
        have hp_lens : p ∈ parabLens2D := by
          rw [← heq']
          exact parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (B0.B11.col.hr_e_pos _) (B0.B11.col.hr_e_le _)
              (by linarith [mem_ball_zero_iff.mp hv']))
        exact Set.disjoint_left.mp (B0.B11.corner_disj_foreign_W _ l hlk) hcor ⟨p, hp_lens, hp_eq⟩
  · intro x hmem
    have hmem_disc : ∀ (k : F.D.κ) (side : Bool) (hi : pairArcIndex A F.D.pair (k, side) = i)
        (w : Euc 2), x.1 = swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side w →
        -(1 / 4 + B0.col.r_e (B0.hcol_D ▸ k)) ≤ w 0 →
        w 0 ≤ 1 / 4 + 2 * B0.ε_c k →
        |w 1| ≤ (8 / 15 : ℝ) * swarmW14StripWidth (B0.ε_c k) (B0.δ_s (B0.hcol_D ▸ k) side) (w 0) →
        ∃ r : Fin N, x.1 ∈ (E r).disc := by
      intro k side hi w hxw hw_lo hw_hi hw1
      let r := e.symm ⟨(k, side), hi⟩
      refine ⟨r, ?_⟩
      change x.1 ∈ (swarmW14StripCornerDisc B0 (e r).1.1 (e r).1.2).disc
      have her1 : (e r).1.1 = k := congrArg (fun q : S_arcs => q.1.1) (e.apply_symm_apply _)
      have her2 : (e r).1.2 = side := congrArg (fun q : S_arcs => q.1.2) (e.apply_symm_apply _)
      rw [her1, her2, swarmW14_stripCornerDisc_eq_img]
      refine ⟨(swarmW14StripCornerTheta B0 k side).symm w,
        swarmW14_stripCornerDiffeo_symm_mem_closedD2 (hε_pos k) (B0.hδ_s_pos (B0.hcol_D ▸ k) side)
          (hδ_le_15ε k side) (B0.hδ_s_r1 (B0.hcol_D ▸ k) side) hw_lo hw_hi hw1, ?_⟩
      change swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side
        (swarmW14StripCornerTheta B0 k side ((swarmW14StripCornerTheta B0 k side).symm w)) = x.1
      rw [(swarmW14StripCornerTheta B0 k side).apply_symm_apply, ← hxw]
    rcases hmem with hcol | hslip
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hcol
      have hre_m : ∀ k' s', B0.col.r_e k' < B0.col.D.stripMargin k' s' / 2 := fun k' s' =>
        lt_of_le_of_lt (B0.hδ_s_r1 k' s') (by linarith [B0.hδ_s_lt k' s', B0.hδ_s_pos k' s'])
      obtain ⟨side, hside, hw0, hw1⟩ := swarmW14_core_in_collar_mem_tight_rect B0.col hre_m i x (B0.hcol_D ▸ k) hk
      have hi : pairArcIndex A F.D.pair (k, side) = i := by
        rwa [swarmW14_pairArcIndex_eq_of_D B0.col B0.hcol_D] at hside
      set w := (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm x.1
      have hφ_ge := (swarmW14_stripWidth_bounds (hδ_le_15ε k side) (w 0)).1
      exact hmem_disc k side hi w
        ((swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply x.1).symm
        (abs_le.mp hw0).1
        (by linarith [(abs_le.mp hw0).2, B0.hcol_r_e_lt_corner k, hε_pos k])
        (by linarith [hw1, B0.hδ_s_r1 (B0.hcol_D ▸ k) side, B0.hδ_s_pos (B0.hcol_D ▸ k) side])
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hslip
      rw [B0.slip_imgBall_eq k] at hk
      obtain ⟨z0, hz0, hz0_eq⟩ := hk
      let z : Euc4 := (2 * B0.s_c k)⁻¹ • z0
      have h2s_pos : 0 < 2 * B0.s_c k := by linarith [B0.hs_c_pos k]
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2s_pos,
          inv_mul_le_iff₀ h2s_pos]
        linarith [mem_closedBall_zero_iff.mp hz0]
      have hsm_eq : (2 * B0.s_c k) • z = z0 := smul_inv_smul₀ h2s_pos.ne' z0
      have h2ε : 2 * B0.s_c k * B0.B11.ε_c k = 2 * B0.ε_c k := by rw [B0.hε_c_eq k]; ring
      obtain ⟨side, hside, hlo, hhi, hw1⟩ := swarmW14_rescaledCorner_mem_stripRect B0.B11 k h2s_pos
        (by linarith [B0.hs_c_le k])
        (by rw [h2ε]; linarith [B0.hε_c_ρc k, hε_pos k])
        (fun s => by rw [h2ε]; linarith [B0.hε_c_margin k s, hε_pos k])
        hz4 (by rw [hsm_eq]; exact hz0_eq.symm)
      set w := (swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).symm x.1
      have hw_eq0 : w 0 = ((F.D.stripMap k side).symm x.1) 0 := by
        have h1 : x.1 = F.D.stripMap k side (mkEuc2 (w 0) (F.D.stripY k side + w 1)) :=
          ((swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply x.1).symm.trans
            (swarmW14_stripDiffeo_eq_of_D B0.col B0.hcol_D k side w)
        have h2 := congrArg (fun p : Euc 2 => p 0) ((F.D.stripMap k side).symm_apply_eq.mpr h1)
        exact h2.symm
      have hw_eq1 : w 1 = ((F.D.stripMap k side).symm x.1) 1 - F.D.stripY k side := by
        have h1 : x.1 = F.D.stripMap k side (mkEuc2 (w 0) (F.D.stripY k side + w 1)) :=
          ((swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply x.1).symm.trans
            (swarmW14_stripDiffeo_eq_of_D B0.col B0.hcol_D k side w)
        have h2 := congrArg (fun p : Euc 2 => p 1) ((F.D.stripMap k side).symm_apply_eq.mpr h1)
        change ((F.D.stripMap k side).symm x.1) 1 = F.D.stripY k side + w 1 at h2; linarith
      rw [h2ε] at hlo hhi hw1
      have hε_le : B0.ε_c k ≤ 1 / 64 := by
        rw [B0.hε_c_eq k]; nlinarith [B0.hs_c_le k, B0.B11.hε_c_pos k, B0.B11.hε_c_le k]
      have hφ_hi := swarmW14_stripWidth_eq_hi (δ := B0.δ_s (B0.hcol_D ▸ k) side) (x := w 0) (hε_pos k)
        (by rw [hw_eq0]; linarith)
      exact hmem_disc k side hside w
        ((swarmW04HStripDiffeo B0.col (B0.hcol_D ▸ k) side).apply_symm_apply x.1).symm
        (by rw [hw_eq0]; linarith [B0.col.hr_e_pos (B0.hcol_D ▸ k)])
        (by rw [hw_eq0]; exact hhi)
        (by rw [hw_eq1, hφ_hi]; linarith)

end StripCornerCover

/-! ## Section 2: Canonical Outer Rings, Sub-Lens Pullback, & Smooth Splice-Back -/

section SubLensPullbackAndSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW14_lensInnerMap_open_ball {ε R : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / 8)
    (hR_pos : 0 < R) (hR_le : R ≤ 1 + ε ^ 2 / 8) :
    IsOpen (lensInnerMap ε '' Metric.ball (0 : Euc 2) R) := by
  let S : Set (Euc 2) := {p : Euc 2 | p 0 ^ 2 < 1 ∧ (p 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2}
  have hS_open : IsOpen S :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.div_const (1 - ε)).pow 2)
        continuous_const)
  have hEq : lensInnerMap ε '' Metric.ball (0 : Euc 2) R = S ∩ lensInnerMapInv ε ⁻¹' Metric.ball (0 : Euc 2) R := by
    ext p; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu0 : |u 0| < R := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0) (mem_ball_zero_iff.mp hu)
      have hεsq : ε ^ 2 < 1 / 64 := by nlinarith
      have hu0_sq : u 0 ^ 2 < 1 + ε ^ 2 := by rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0)]
      have hp0_sq : ((1 - ε) * u 0) ^ 2 < 1 := by
        have h1 : |(1 - ε) * u 0| < 1 := by
          rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg (u 0)]
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * u 0)]
      refine ⟨⟨hp0_sq, ?_⟩, ?_⟩
      · change ((1 - ε) * u 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2
        rw [mul_div_cancel_left₀ _ (by linarith : (1 - ε : ℝ) ≠ 0)]; exact hu0_sq
      · change lensInnerMapInv ε (lensInnerMap ε u) ∈ Metric.ball (0 : Euc 2) R
        rw [lensInnerMapInv_lensInnerMap hε0 (by linarith) hu0_sq hp0_sq]; exact hu
    · rintro ⟨hpS, hpinv⟩
      exact ⟨lensInnerMapInv ε p, hpinv, lensInnerMap_lensInnerMapInv hε0 (by linarith) hpS.1 hpS.2⟩
  rw [hEq]
  exact (lensInnerMapInv_contDiffOn hε0 (by linarith)).continuousOn.isOpen_inter_preimage
    hS_open Metric.isOpen_ball

/-- Canonical outer ring of `B0.D₀ l` outside the inner sub-lens `ball 0 (1 - ε_lens l ^ 2 / 2)`. -/
def swarmW14OuterRing (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) : Set M :=
  (B0.D₀ l).core '' {u : ClosedD2 |
    swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ l)) u.1 ∉
      lensInnerMap (B0.B11.ε_lens l) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens l ^ 2 / 2)}

lemma swarmW14_isCompact_outerRing (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    IsCompact (swarmW14OuterRing B0 l) := by
  have hε0 := B0.B11.hε_lens_pos l
  have hε_lt := B0.B11.hε_lens_lt l
  have hopen := swarmW14_lensInnerMap_open_ball hε0 hε_lt
    (by nlinarith : 0 < 1 - B0.B11.ε_lens l ^ 2 / 2)
    (by nlinarith : 1 - B0.B11.ε_lens l ^ 2 / 2 ≤ 1 + B0.B11.ε_lens l ^ 2 / 8)
  have hcp_cont : Continuous (fun u : ClosedD2 => swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ l)) u.1) :=
    (swarmW04G_contDiff_coreParam (B0.col.hr_e_pos _) (B0.col.hr_e_le _)).continuous.comp continuous_subtype_val
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (hopen.isClosed_compl.preimage hcp_cont).isCompact.image (B0.D₀ l).core.continuous

lemma swarmW14_outerRing_lf (B0 : SwarmW14PreCleanBundle η_fill P A) :
    LocallyFinite (swarmW14OuterRing B0) :=
  B0.B11.F.W_lf.subset fun l =>
    (Set.image_subset_range _ _).trans (((B0.D₀ l).range_core_subset).trans (B0.D₀_range_sub_W l))

lemma swarmW14_isClosed_iUnion_outerRing (B0 : SwarmW14PreCleanBundle η_fill P A) :
    IsClosed (⋃ l : B0.B11.F.D.κ, swarmW14OuterRing B0 l) :=
  (swarmW14_outerRing_lf B0).isClosed_iUnion fun l => (swarmW14_isCompact_outerRing B0 l).isClosed

lemma swarmW14_outerRing_disj_F (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    Disjoint (swarmW14OuterRing B0 l) (⋃ i : ι, Set.range (A.F i).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hF
  have hin := B0.D₀_hits_in_subLens l u (Or.inr (Or.inl hF))
  exact hu (Set.image_mono (Metric.ball_subset_ball (by nlinarith [B0.B11.hε_lens_pos l])) hin)

lemma swarmW14_outerRing_disj_G (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    Disjoint (swarmW14OuterRing B0 l) (⋃ i : ι, Set.range (A.G i).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hG
  have hin := B0.D₀_hits_in_subLens l u (Or.inr (Or.inr (Or.inl hG)))
  exact hu (Set.image_mono (Metric.ball_subset_ball (by nlinarith [B0.B11.hε_lens_pos l])) hin)

lemma swarmW14_outerRing_disj_foreign_W (B0 : SwarmW14PreCleanBundle η_fill P A)
    {l m : B0.B11.F.D.κ} (hlm : l ≠ m) :
    Disjoint (swarmW14OuterRing B0 l) ((B0.B11.F.W m).wCore '' parabLens2D) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hW
  have hin := B0.D₀_hits_in_subLens l u (Or.inr (Or.inr (Or.inr ⟨m, hlm.symm, hW⟩)))
  exact hu (Set.image_mono (Metric.ball_subset_ball (by nlinarith [B0.B11.hε_lens_pos l])) hin)

lemma swarmW14_outerRing_disj_own_inner (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    Disjoint (swarmW14OuterRing B0 l)
      ((B0.B11.F.W l).wCore '' (lensInnerMap (B0.B11.ε_lens l) ''
        Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens l ^ 2 / 2))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨p, hp, hEq⟩
  have hp_cl : p ∈ lensInnerMap (B0.B11.ε_lens l) ''
      Metric.closedBall (0 : Euc 2) (1 + B0.B11.ε_lens l ^ 2 / 8) :=
    Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by nlinarith [B0.B11.hε_lens_pos l]))) hp
  obtain ⟨v, hv38, hvEq⟩ := B0.hcol_sub_lens_coreParam l hp_cl
  let vC : ClosedD2 := ⟨v, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hv38)⟩
  have hcore_eq : (B0.D₀ l).core u = (B0.D₀ l).core vC := by
    rw [B0.D₀_core_eq l vC, hvEq]; exact hEq.symm
  by_cases huv : u = vC
  · subst huv; exact hu (hvEq.symm ▸ hp)
  · have hin := B0.D₀_hits_in_subLens l u (Or.inl ⟨vC, Ne.symm huv, hcore_eq⟩)
    exact hu (Set.image_mono (Metric.ball_subset_ball (by nlinarith [B0.B11.hε_lens_pos l])) hin)

/-- Protected outer band `{7/16 ≤ ‖q.1‖}` of `B0.D₀ l`. -/
def swarmW14OuterBand (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) : Set M :=
  (B0.D₀ l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖}

lemma swarmW14_isCompact_outerBand (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    IsCompact (swarmW14OuterBand B0 l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
    (B0.D₀ l).framing.continuous

lemma swarmW14_outerBand_lf (B0 : SwarmW14PreCleanBundle η_fill P A) :
    LocallyFinite (swarmW14OuterBand B0) :=
  B0.B11.F.W_lf.subset fun l => (Set.image_subset_range _ _).trans (B0.D₀_range_sub_W l)

lemma swarmW14_isClosed_iUnion_outerBand (B0 : SwarmW14PreCleanBundle η_fill P A) :
    IsClosed (⋃ l : B0.B11.F.D.κ, swarmW14OuterBand B0 l) :=
  (swarmW14_outerBand_lf B0).isClosed_iUnion fun l => (swarmW14_isCompact_outerBand B0 l).isClosed

lemma swarmW14_outerBand_disj_obs (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    Disjoint (swarmW14OuterBand B0 l) (stage3WhitneyObstacle P A.F) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hobs
  change (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ at hq
  have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • (q.1 : Euc 2), (q.2 : Euc 2)) ∈ close2CollarDomain := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hq]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 q.1]
    · linarith [norm_le_one_of_closedD2 q.2]
  rw [B0.D₀_band_eq_collarExt l q hq, B0.col.collarExt_obstacle_iff (B0.hcol_D ▸ l) _ hdom] at hobs
  exact close2CollarEmbed_inner_disj_sheets (B0.col.hr_e_pos _) (B0.col.hr_e_le _) (by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [norm_le_one_of_closedD2 q.1]) hobs

lemma swarmW14_outerBand_disj_G (B0 : SwarmW14PreCleanBundle η_fill P A) (l : B0.B11.F.D.κ) :
    Disjoint (swarmW14OuterBand B0 l) (⋃ i : ι, Set.range (A.G i).core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ hG
  change (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ at hq
  have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • (q.1 : Euc 2), (q.2 : Euc 2)) ∈ close2CollarDomain := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [hq]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 q.1]
    · linarith [norm_le_one_of_closedD2 q.2]
  rw [B0.D₀_band_eq_collarExt l q hq] at hG
  have hNl : B0.col.collarExt (B0.hcol_D ▸ l) (euc2ProdToEuc4 ((1 / 2 : ℝ) • q.1.1, q.2.1)) ∈ B0.B11.F.N l := by
    have hsub := B0.col.collarExt_sub_N (B0.hcol_D ▸ l) ⟨_, hdom, rfl⟩
    rw [B0.hcol_N l] at hsub; exact interior_subset hsub
  exact Set.disjoint_left.mp (B0.B11.F.N_avoid l) hNl (Or.inr hG)

/-- Smooth sub-lens pullback data on `B0.D₀ k` for the inner disc `lensInnerMap (B0.B11.ε_lens k)`. -/
structure SwarmW14SubDiscData
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ) where
  ψ : Euc 2 → Euc 2
  ψ_inv : Euc 2 → Euc 2
  σ : ℝ
  hσ_pos : 0 < σ
  hσ_le : σ ≤ 1
  ψ_contDiff : ContDiff ℝ ∞ ψ
  ψ_mem_ball38 : ∀ x : Euc 2, ψ x ∈ Metric.ball (0 : Euc 2) (3 / 8)
  ψ_coreParam_eq : ∀ x : Euc 2, ‖x‖ ≤ 1 + B0.B11.ε_lens k ^ 2 / 16 →
    swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) (ψ x) = lensInnerMap (B0.B11.ε_lens k) x
  ψ_inv_contDiffOn : ContDiffOn ℝ ∞ ψ_inv (ψ '' Metric.ball (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 16))
  ψ_open_img : IsOpen (ψ '' Metric.ball (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 16))
  ψ_inv_left : ∀ x : Euc 2, ‖x‖ < 1 + B0.B11.ε_lens k ^ 2 / 16 → ψ_inv (ψ x) = x
  ψ_inv_right : ∀ u ∈ ψ '' Metric.ball (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 16), ψ (ψ_inv u) = u
  ψ_bij_fderiv : ∀ x : Euc 2, ‖x‖ < 1 + B0.B11.ε_lens k ^ 2 / 16 →
    Function.Bijective (fderiv ℝ ψ x)
  b_sub : FramedDiskBoundary M K
  D_sub : CInfFramedDisc b_sub
  D_sub_ext_eq : ∀ x v : Euc 2,
    D_sub.extMap (euc2ProdToEuc4 (x, v)) = (B0.D₀ k).extMap (euc2ProdToEuc4 (ψ x, σ • v))
  D_sub_core_eq : ∀ x : ClosedD2,
    D_sub.core x = (B0.B11.F.W k).wCore (lensInnerMap (B0.B11.ε_lens k) x.1)
  D_sub_core_D0 : ∀ x : ClosedD2,
    D_sub.core x = (B0.D₀ k).core ⟨ψ x.1, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num) (ψ_mem_ball38 x.1))⟩
  D_sub_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (D_sub.extMap (handleToEuc4 p)) ∘ D_sub.extMap) (handleToEuc4 p))
  D_sub_range_sub_D0 : Set.range D_sub.framing ⊆ Set.range (B0.D₀ k).framing
  D_sub_range_disj_outerCollar :
    Disjoint (Set.range D_sub.framing)
      (⋃ m : B0.B11.F.D.κ, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap)
  D_sub_range_disj_slipChart :
    Disjoint (Set.range D_sub.framing) (⋃ m : B0.B11.F.D.κ, (B0.slipChart m).chart.imgBall)
  D_sub_range_disj_outerBand :
    Disjoint (Set.range D_sub.framing) (⋃ m : B0.B11.F.D.κ, swarmW14OuterBand B0 m)
  D_sub_range_disj_foreign_outerRing : ∀ l : B0.B11.F.D.κ, l ≠ k →
    Disjoint (Set.range D_sub.framing) (swarmW14OuterRing B0 l)
  D_sub_core_inner_disj_own_outerRing : ∀ x : ClosedD2,
    ‖x.1‖ < 1 - B0.B11.ε_lens k ^ 2 / 2 → D_sub.core x ∉ swarmW14OuterRing B0 k
  D_sub_hits_in_ball : ∀ x : ClosedD2,
    ((∃ y : ClosedD2, y ≠ x ∧ D_sub.core x = D_sub.core y) ∨
     D_sub.core x ∈ (⋃ i, Set.range (A.F i).core) ∨
     D_sub.core x ∈ (⋃ i, Set.range (A.G i).core) ∨
     (∃ l : B0.B11.F.D.κ, l ≠ k ∧ D_sub.core x ∈ (B0.B11.F.W l).wCore '' parabLens2D)) →
    ‖x.1‖ < 1 - B0.B11.ε_lens k ^ 2
  D_sub_hitF_fin : {q : ClosedD2 × ι × ClosedD2 | D_sub.core q.1 = (A.F q.2.1).core q.2.2}.Finite
  D_sub_hitF_tr : ∀ (z : ClosedD2) (i : ι) (w : ClosedD2),
    D_sub.core z = (A.F i).core w →
    manifoldTransverseSign4D P.orient (discCoreMap4D D_sub) (discCoreMap4D (A.F i)) z.1 w.1 ≠ 0
  D_sub_avoid_F_dp : ∀ (z : ClosedD2) (a b : ι × ClosedD2), a ≠ b →
    (A.F a.1).core a.2 = (A.F b.1).core b.2 → D_sub.core z ≠ (A.F a.1).core a.2
  D_sub_avoid_bdy : Disjoint (Set.range D_sub.framing) (⋃ i : ι, Set.range (P.boundary i).map)

private lemma swarmW14_coreParam_global_inv {r_e : ℝ} (hr0 : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ∃ e_cp : Euc 2 → Euc 2,
      IsOpen (Set.range (swarmW04GCoreParam r_e)) ∧
      ContDiffOn ℝ ∞ e_cp (Set.range (swarmW04GCoreParam r_e)) ∧
      (∀ u : Euc 2, e_cp (swarmW04GCoreParam r_e u) = u) ∧
      (∀ p ∈ Set.range (swarmW04GCoreParam r_e), swarmW04GCoreParam r_e (e_cp p) = p) := by
  let G : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (swarmW04GCoreParam r_e (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hG_cd : ContDiff ℝ ∞ G :=
    euc4ProdCLE.symm.contDiff.comp (((swarmW04G_contDiff_coreParam hr0 hr4).comp
      (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk (contDiff_snd.comp euc4ProdCLE.contDiff))
  have hG_inj : Set.InjOn G Set.univ := fun z₁ _ z₂ _ hEq => by
    have h1 := congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).1) hEq
    have h2 := congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).2) hEq
    simp only [G, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hu := swarmW04G_injective_coreParam hr0 hr4 h1
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu h2)
  have hG_bij : ∀ z ∈ (Set.univ : Set Euc4),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z) := fun z _ => by
    have hch : chartAt Euc4 (G z) ∘ G = G := rfl
    rw [hch]
    obtain ⟨hd_cp, hb_cp⟩ := swarmW04G_bijective_fderiv_coreParam hr0 hr4 (euc4ToEuc2Prod z).1
    have hfd : HasFDerivAt G
        (euc4ProdCLE.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (swarmW04GCoreParam r_e) (euc4ToEuc2Prod z).1).prodMap
            (ContinuousLinearMap.id ℝ (Euc 2)) |>.comp euc4ProdCLE.toContinuousLinearMap)) z := by
      have h1 : HasFDerivAt (fun q : Euc4 => swarmW04GCoreParam r_e (euc4ToEuc2Prod q).1)
          ((fderiv ℝ (swarmW04GCoreParam r_e) (euc4ToEuc2Prod z).1).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)) z :=
        HasFDerivAt.comp (g := swarmW04GCoreParam r_e) z hd_cp.hasFDerivAt
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt
      have h2 : HasFDerivAt (fun q : Euc4 => (euc4ToEuc2Prod q).2)
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap) z :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt
      have hpr := h1.prodMk h2
      have heqL : ((fderiv ℝ (swarmW04GCoreParam r_e) (euc4ToEuc2Prod z).1).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)).prod
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap) =
          ((fderiv ℝ (swarmW04GCoreParam r_e) (euc4ToEuc2Prod z).1).prodMap
            (ContinuousLinearMap.id ℝ (Euc 2))).comp euc4ProdCLE.toContinuousLinearMap := by
        ext q <;> rfl
      rw [heqL] at hpr
      exact euc4ProdCLE.symm.hasFDerivAt.comp z hpr
    rw [hfd.fderiv]
    refine euc4ProdCLE.symm.bijective.comp ((Prod.map_bijective.mpr ⟨hb_cp, Function.bijective_id⟩).comp euc4ProdCLE.bijective)
  obtain ⟨e4, he4_atlas, he4_src, _, _, he4_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv (M := Euc4) isOpen_univ hG_cd.contMDiff.contMDiffOn hG_inj hG_bij
  let e_cp : Euc 2 → Euc 2 := fun p => (euc4ToEuc2Prod (e4 (euc2ProdToEuc4 (p, 0)))).1
  have hpre : Set.range (swarmW04GCoreParam r_e) = (fun p : Euc 2 => euc2ProdToEuc4 (p, 0)) ⁻¹' e4.source := by
    ext p; rw [Set.mem_preimage, he4_src]; constructor
    · rintro ⟨u, rfl⟩
      exact ⟨euc2ProdToEuc4 (u, 0), mem_univ _, by simp [G, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    · rintro ⟨z, _, hz⟩
      exact ⟨(euc4ToEuc2Prod z).1, by
        have h1 := congrArg (fun q : Euc4 => (euc4ToEuc2Prod q).1) hz
        simpa [G, euc4ToEuc2Prod_euc2ProdToEuc4] using h1⟩
  have hopen : IsOpen (Set.range (swarmW04GCoreParam r_e)) := by
    rw [hpre]
    exact e4.open_source.preimage (contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const))
  have he4_cd : ContDiffOn ℝ ∞ e4 e4.source :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he4_atlas)
  have hecp_cd : ContDiffOn ℝ ∞ e_cp (Set.range (swarmW04GCoreParam r_e)) :=
    (contDiff_fst.comp euc4ProdCLE.contDiff).comp_contDiffOn
      (he4_cd.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
        (fun p hp => by rwa [hpre] at hp))
  have hleft : ∀ u : Euc 2, e_cp (swarmW04GCoreParam r_e u) = u := fun u => by
    dsimp only [e_cp]
    have hgu : euc2ProdToEuc4 (swarmW04GCoreParam r_e u, (0 : Euc 2)) = G (euc2ProdToEuc4 (u, 0)) := by
      simp [G, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hgu, he4_apply _ (mem_univ _), euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨e_cp, hopen, hecp_cd, hleft, ?_⟩
  rintro _ ⟨u, rfl⟩; rw [hleft u]

set_option maxHeartbeats 1200000 in
/-- **Unconditional Construction of `SwarmW14SubDiscData B0 k`**. -/
theorem swarmW14_exists_subDiscData
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ) :
    Nonempty (SwarmW14SubDiscData B0 k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let F := B0.B11.F
  let ε := B0.B11.ε_lens k
  have hε0 : 0 < ε := B0.B11.hε_lens_pos k
  have hε_lt : ε < 1 / 8 := B0.B11.hε_lens_lt k
  have hεsq : ε ^ 2 < 1 / 64 := by nlinarith
  let r_e := B0.col.r_e (B0.hcol_D ▸ k)
  have hr0 : 0 < r_e := B0.col.hr_e_pos _
  have hr4 : r_e ≤ 1 / 4 := B0.col.hr_e_le _
  obtain ⟨e_cp, hcp_open, hecp_cd, hecp_left, hecp_right⟩ := swarmW14_coreParam_global_inv hr0 hr4
  let a_cl : ℝ := 1 + ε ^ 2 / 16
  let τ_cl : ℝ := ε ^ 2 / 16
  have ha_pos : 0 < a_cl := by dsimp only [a_cl]; positivity
  have hτ_pos : 0 < τ_cl := by dsimp only [τ_cl]; positivity
  have hcl_mem : ∀ x : Euc 2, swarmW04DSqR a_cl τ_cl x ∈ Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8) := fun x => by
    rw [mem_closedBall_zero_iff]
    have hsq := swarmW04D_sqR_normSq_le ha_pos hτ_pos x
    have hle : a_cl ^ 2 * (1 + τ_cl) ≤ (1 + ε ^ 2 / 8) ^ 2 := by
      dsimp only [a_cl, τ_cl]
      set t := ε ^ 2
      have ht0 : 0 < t := sq_pos_of_pos hε0
      have ht_lt : t < 1 / 64 := hεsq
      have ht2 : t ^ 2 < t := by nlinarith
      have ht3 : t ^ 3 < t ^ 2 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg (swarmW04DSqR a_cl τ_cl x)]
  have hdom_cl : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8), u 0 ^ 2 < 1 + ε ^ 2 := fun u hu => by
    have h0 : |u 0| ≤ 1 + ε ^ 2 / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.mp hu)
    rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε0]
  have hsub_rng : ∀ x : Euc 2, lensInnerMap ε (swarmW04DSqR a_cl τ_cl x) ∈
      swarmW04GCoreParam r_e '' Metric.ball (0 : Euc 2) (3 / 8) := fun x =>
    B0.hcol_sub_lens_coreParam k ⟨swarmW04DSqR a_cl τ_cl x, hcl_mem x, rfl⟩
  let ψ : Euc 2 → Euc 2 := fun x => e_cp (lensInnerMap ε (swarmW04DSqR a_cl τ_cl x))
  let ψ_inv : Euc 2 → Euc 2 := fun u => lensInnerMapInv ε (swarmW04GCoreParam r_e u)
  have hψ_mem38 : ∀ x : Euc 2, ψ x ∈ Metric.ball (0 : Euc 2) (3 / 8) := fun x => by
    obtain ⟨v, hv, hvEq⟩ := hsub_rng x
    dsimp only [ψ]; rw [← hvEq, hecp_left v]; exact hv
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hsq_cd : ContDiff ℝ ∞ (swarmW04DSqR a_cl τ_cl) := swarmW04D_contDiff_sqR hτ_pos
    have hl_cd : ContDiff ℝ ∞ (fun x => lensInnerMap ε (swarmW04DSqR a_cl τ_cl x)) :=
      (lensInnerMap_contDiffOn hε0).comp_contDiff hsq_cd fun x => hdom_cl _ (hcl_mem x)
    exact hecp_cd.comp_contDiff hl_cd fun x => by
      obtain ⟨v, _, hvEq⟩ := hsub_rng x; exact ⟨v, hvEq⟩
  have hψ_cp : ∀ x : Euc 2, ‖x‖ ≤ a_cl → swarmW04GCoreParam r_e (ψ x) = lensInnerMap ε x := fun x hx => by
    dsimp only [ψ]
    rw [swarmW04D_sqR_eq ha_pos hτ_pos hx]
    have hmem : lensInnerMap ε x ∈ Set.range (swarmW04GCoreParam r_e) := by
      obtain ⟨v, _, hvEq⟩ := B0.hcol_sub_lens_coreParam k ⟨x, by
        rw [mem_closedBall_zero_iff]; dsimp only [a_cl] at hx; linarith [sq_pos_of_pos hε0], rfl⟩
      exact ⟨v, hvEq⟩
    exact hecp_right _ hmem
  have hψ_img_eq : ψ '' Metric.ball (0 : Euc 2) a_cl =
      swarmW04GCoreParam r_e ⁻¹' (lensInnerMap ε '' Metric.ball (0 : Euc 2) a_cl) := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hψ_cp x (mem_ball_zero_iff.mp hx).le).symm⟩
    · rintro ⟨x, hx, hEq⟩
      refine ⟨x, hx, ?_⟩
      have h1 : swarmW04GCoreParam r_e (ψ x) = swarmW04GCoreParam r_e u :=
        (hψ_cp x (mem_ball_zero_iff.mp hx).le).trans hEq
      exact swarmW04G_injective_coreParam hr0 hr4 h1
  have hψ_open : IsOpen (ψ '' Metric.ball (0 : Euc 2) a_cl) := by
    rw [hψ_img_eq]
    exact (swarmW14_lensInnerMap_open_ball hε0 hε_lt ha_pos (by dsimp only [a_cl]; linarith [sq_pos_of_pos hε0])).preimage
      (swarmW04G_contDiff_coreParam hr0 hr4).continuous
  have hψ_inv_cd : ContDiffOn ℝ ∞ ψ_inv (ψ '' Metric.ball (0 : Euc 2) a_cl) := by
    refine (lensInnerMapInv_contDiffOn hε0 (by linarith)).comp
      (swarmW04G_contDiff_coreParam hr0 hr4).contDiffOn ?_
    rintro u hu
    rw [hψ_img_eq] at hu
    obtain ⟨x, hx, hEq⟩ := hu
    rw [← hEq]
    have hx0 : |x 0| < a_cl := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0) (mem_ball_zero_iff.mp hx)
    have hx0_sq : x 0 ^ 2 < 1 + ε ^ 2 := by rw [← sq_abs (x 0)]; dsimp only [a_cl] at hx0; nlinarith [abs_nonneg (x 0), sq_pos_of_pos hε0]
    have hp0_sq : ((1 - ε) * x 0) ^ 2 < 1 := by
      have h1 : |(1 - ε) * x 0| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith)]; dsimp only [a_cl] at hx0; nlinarith [abs_nonneg (x 0)]
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * x 0)]
    refine ⟨hp0_sq, ?_⟩
    change ((1 - ε) * x 0 / (1 - ε)) ^ 2 < 1 + ε ^ 2
    rw [mul_div_cancel_left₀ _ (by linarith : (1 - ε : ℝ) ≠ 0)]; exact hx0_sq
  have hψ_inv_left : ∀ x : Euc 2, ‖x‖ < a_cl → ψ_inv (ψ x) = x := fun x hx => by
    dsimp only [ψ_inv]
    rw [hψ_cp x hx.le]
    have hx0 : |x 0| < a_cl := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0) hx
    have hx0_sq : x 0 ^ 2 < 1 + ε ^ 2 := by rw [← sq_abs (x 0)]; dsimp only [a_cl] at hx0; nlinarith [abs_nonneg (x 0), sq_pos_of_pos hε0]
    have hp0_sq : ((1 - ε) * x 0) ^ 2 < 1 := by
      have h1 : |(1 - ε) * x 0| < 1 := by
        rw [abs_mul, abs_of_pos (by linarith)]; dsimp only [a_cl] at hx0; nlinarith [abs_nonneg (x 0)]
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * x 0)]
    exact lensInnerMapInv_lensInnerMap hε0 (by linarith) hx0_sq hp0_sq
  have hψ_inv_right : ∀ u ∈ ψ '' Metric.ball (0 : Euc 2) a_cl, ψ (ψ_inv u) = u := by
    rintro _ ⟨x, hx, rfl⟩; rw [hψ_inv_left x (mem_ball_zero_iff.mp hx)]
  have hψ_bij : ∀ x : Euc 2, ‖x‖ < a_cl → Function.Bijective (fderiv ℝ ψ x) := fun x hx => by
    have hd1 : DifferentiableAt ℝ ψ x := hψ_cd.differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ ψ_inv (ψ x) :=
      (hψ_inv_cd.contDiffAt (hψ_open.mem_nhds ⟨x, mem_ball_zero_iff.mpr hx, rfl⟩)).differentiableAt (by simp)
    have hev : ψ_inv ∘ ψ =ᶠ[𝓝 x] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      exact hψ_inv_left y (mem_ball_zero_iff.mp hy)
    have hcomp := (hd2.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    have hinj : Function.Injective (fderiv ℝ ψ x) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hcomp
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Choose thin normal radius `σ ∈ (0, 1]` avoiding `outerCollar`, `slipChart`, and foreign `OuterRing`!
  let Z_col : Set M := ⋃ m : F.D.κ, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap
  let Z_slip : Set M := ⋃ m : F.D.κ, (B0.slipChart m).chart.imgBall
  let Z_forRing : Set M := ⋃ l : {l : F.D.κ // l ≠ k}, swarmW14OuterRing B0 l.1
  have hcol_sub_N : ∀ m, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap ⊆ F.N m := fun m => by
    rintro _ ⟨q, rfl⟩
    rw [← B0.col.collarExt_eq (B0.hcol_D ▸ m) q]
    have hsub := B0.col.collarExt_sub_N (B0.hcol_D ▸ m)
      ⟨handleToEuc4 q.1, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩
    rw [B0.hcol_N m] at hsub; exact interior_subset hsub
  have hZ_col_cl : IsClosed Z_col :=
    (F.N_lf.subset hcol_sub_N).isClosed_iUnion fun m => (isCompact_range (B0.col.outerCollar _).isEmbedding.continuous).isClosed
  have hZ_slip_cl : IsClosed Z_slip :=
    (F.N_lf.subset fun m => (B0.slip_imgBall_sub_B11_img m).trans ((B0.B11.corner_imgBall_sub_N m).trans interior_subset)).isClosed_iUnion
      fun m => (B0.slipChart m).chart.isCompact_imgBall.isClosed
  have hZ_forRing_cl : IsClosed Z_forRing :=
    ((swarmW14_outerRing_lf B0).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (swarmW14_isCompact_outerRing B0 l.1).isClosed
  let Z_band : Set M := ⋃ m : F.D.κ, swarmW14OuterBand B0 m
  have hZ_band_cl : IsClosed Z_band := swarmW14_isClosed_iUnion_outerBand B0
  let Z_all : Set M := Z_col ∪ Z_slip ∪ Z_forRing ∪ Z_band
  have hZ_all_cl : IsClosed Z_all := ((hZ_col_cl.union hZ_slip_cl).union hZ_forRing_cl).union hZ_band_cl
  let C_img : Set ClosedD2 :=
    (fun x : ClosedD2 => (⟨ψ x.1, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩ : ClosedD2)) '' Set.univ
  have hC_cpt : IsCompact C_img :=
    isCompact_univ.image ((hψ_cd.continuous.comp continuous_subtype_val).subtype_mk _)
  have hC_disj : ∀ y ∈ C_img, (B0.D₀ k).core y ∉ Z_all := by
    rintro _ ⟨x, _, rfl⟩ hmem
    let y : ClosedD2 := ⟨ψ x.1, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩
    change (B0.D₀ k).core y ∈ Z_all at hmem
    have hcore_eq : (B0.D₀ k).core y = (F.W k).wCore (lensInnerMap ε x.1) := by
      rw [B0.D₀_core_eq k, hψ_cp x.1 (by linarith [norm_le_one_of_closedD2 x, sq_pos_of_pos hε0])]
    have hsub_mem : (B0.D₀ k).core y ∈ (F.W k).wCore ''
        (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8)) := by
      rw [hcore_eq]
      exact ⟨lensInnerMap ε x.1, ⟨x.1, Metric.closedBall_subset_closedBall (by linarith [sq_nonneg ε]) x.2, rfl⟩, rfl⟩
    have hpar_mem : (B0.D₀ k).core y ∈ (F.W k).wCore '' parabLens2D := by
      rw [B0.D₀_core_eq k]
      exact ⟨_, parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens hr0 hr4 (by linarith [mem_ball_zero_iff.mp (hψ_mem38 x.1)])), rfl⟩
    rcases hmem with ((hcol | hslip) | hring) | hband
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hcol
      by_cases hmk : m = k
      · subst hmk; exact Set.disjoint_left.mp (B0.hcol_disj_own_subLens m) hm hsub_mem
      · exact Set.disjoint_left.mp (B0.hcol_disj_foreign_W m k hmk) hm hpar_mem
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hslip
      have hm_B11 := B0.slip_imgBall_sub_B11_img m hm
      by_cases hmk : m = k
      · subst hmk; exact Set.disjoint_left.mp (B0.B11.corner_disj_own_subLens m) hm_B11 hsub_mem
      · exact Set.disjoint_left.mp (B0.B11.corner_disj_foreign_W m k hmk) hm_B11 hpar_mem
    · obtain ⟨⟨l, hlk⟩, hl⟩ := mem_iUnion.mp hring
      exact Set.disjoint_left.mp (swarmW14_outerRing_disj_foreign_W B0 hlk) hl hpar_mem
    · obtain ⟨m, q, hq, hqEq⟩ := mem_iUnion.mp hband
      by_cases hmk : m = k
      · subst hmk; exact B0.D₀_band_disj_own_subLens m q hq (hqEq ▸ hsub_mem)
      · exact B0.D₀_band_disj_foreign_W m k hmk q hq (hqEq ▸ hpar_mem)
  obtain ⟨σ, hσ_pos, hσ_le, hσ_avoid⟩ :=
    swarmW10_disc_exists_thin_avoid (B0.D₀ k) hC_cpt hZ_all_cl hC_disj
  -- Also ensure `σ` makes `D_sub.framing` injective on `attachingRegion` (`b_sub` needs `IsEmbedding`!):
  have hS1_inj : Set.InjOn (fun x : ClosedD2 => (B0.D₀ k).core ⟨ψ x.1,
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩)
      {x : ClosedD2 | ‖x.1‖ = 1} := by
    intro x₁ hx₁ x₂ hx₂ hEq
    by_contra hne
    let y₁ : ClosedD2 := ⟨ψ x₁.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x₁.1))⟩
    let y₂ : ClosedD2 := ⟨ψ x₂.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x₂.1))⟩
    have hψne : y₁ ≠ y₂ := fun h => hne (Subtype.ext (by
      have h1 : ψ x₁.1 = ψ x₂.1 := congrArg Subtype.val h
      have h2 := congrArg ψ_inv h1
      rwa [hψ_inv_left x₁.1 (by rw [hx₁]; dsimp only [a_cl]; linarith [sq_pos_of_pos hε0]),
        hψ_inv_left x₂.1 (by rw [hx₂]; dsimp only [a_cl]; linarith [sq_pos_of_pos hε0])] at h2))
    have hin := B0.D₀_hits_in_subLens k y₁ (Or.inl ⟨y₂, hψne.symm, hEq⟩)
    change swarmW04GCoreParam r_e (ψ x₁.1) ∈ _ at hin
    rw [hψ_cp x₁.1 (by rw [hx₁]; dsimp only [a_cl]; linarith [sq_pos_of_pos hε0])] at hin
    obtain ⟨w, hw, hwEq⟩ := hin
    have h1 := congrArg (lensInnerMapInv ε) hwEq
    have hx1_sq : x₁.1 0 ^ 2 < 1 + ε ^ 2 := by
      have := hdom_cl x₁.1 (Metric.closedBall_subset_closedBall (by linarith [sq_nonneg ε]) x₁.2); exact this
    have hw_sq : w 0 ^ 2 < 1 + ε ^ 2 :=
      hdom_cl w (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by nlinarith) hw))
    have hp1_sq : ((1 - ε) * x₁.1 0) ^ 2 < 1 := by
      have h0 : |x₁.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x₁.1 0).trans (norm_le_one_of_closedD2 x₁)
      have h1 : (1 - ε) * |x₁.1 0| < 1 := by nlinarith
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε) (abs_nonneg (x₁.1 0))]
    have hpw_sq : ((1 - ε) * w 0) ^ 2 < 1 := by
      have h0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans
        (le_of_lt (by linarith [mem_ball_zero_iff.mp hw, sq_pos_of_pos hε0]))
      have h1 : (1 - ε) * |w 0| < 1 := by nlinarith
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε) (abs_nonneg (w 0))]
    rw [lensInnerMapInv_lensInnerMap hε0 (by linarith) hw_sq hpw_sq,
      lensInnerMapInv_lensInnerMap hε0 (by linarith) hx1_sq hp1_sq] at h1
    have hlt : ‖x₁.1‖ < 1 - ε ^ 2 := h1 ▸ mem_ball_zero_iff.mp hw
    have : ‖x₁.1‖ = 1 := hx₁
    nlinarith [sq_pos_of_pos hε0]
  let C_bdy : Set ClosedD2 :=
    (fun x : ClosedD2 => (⟨ψ x.1, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩ : ClosedD2)) '' {x : ClosedD2 | ‖x.1‖ = 1}
  have hC_bdy_cpt : IsCompact C_bdy :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image
      ((hψ_cd.continuous.comp continuous_subtype_val).subtype_mk _)
  have hC_bdy_inj : Set.InjOn (B0.D₀ k).core C_bdy := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
    have := hS1_inj hx₁ hx₂ hEq; rw [this]
  obtain ⟨σ_inj, hσ_inj_pos, hσ_inj_le, hσ_inj⟩ :=
    swarmW10_disc_framing_injOn_compact_of_core_inj (B0.D₀ k) hC_bdy_cpt hC_bdy_inj
  let σ' := min σ σ_inj
  have hσ'_pos : 0 < σ' := lt_min hσ_pos hσ_inj_pos
  have hσ'_le : σ' ≤ 1 := (min_le_left _ _).trans hσ_le
  -- Build `D_sub` and `b_sub`:
  let S4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod z).1, σ' • (euc4ToEuc2Prod z).2)
  have hS4_cd : ContDiff ℝ ∞ S4 :=
    euc4ProdCLE.symm.contDiff.comp
      ((hψ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul σ'))
  have hS4_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ S4 (handleToEuc4 p)) := fun p => by
    have hp_lt : ‖(p.1 : Euc 2)‖ < a_cl := by
      dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 p.1, sq_pos_of_pos hε0]
    have hd_ψ : DifferentiableAt ℝ ψ (p.1 : Euc 2) := hψ_cd.differentiable (by simp) _
    have hfd : HasFDerivAt S4
        (euc4ProdCLE.symm.toContinuousLinearMap.comp
          (((fderiv ℝ ψ (p.1 : Euc 2)).prodMap (σ' • ContinuousLinearMap.id ℝ (Euc 2))).comp
            euc4ProdCLE.toContinuousLinearMap)) (handleToEuc4 p) := by
      have h1 : HasFDerivAt (fun q : Euc4 => ψ (euc4ToEuc2Prod q).1)
          ((fderiv ℝ ψ (p.1 : Euc 2)).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap))
          (handleToEuc4 p) := by
        have hp1 : (euc4ToEuc2Prod (handleToEuc4 p)).1 = (p.1 : Euc 2) := by rw [euc4ToEuc2Prod_handleToEuc4]
        have hf : HasFDerivAt ψ (fderiv ℝ ψ (p.1 : Euc 2)) (euc4ToEuc2Prod (handleToEuc4 p)).1 :=
          hp1.symm ▸ hd_ψ.hasFDerivAt
        exact HasFDerivAt.comp (g := ψ) (handleToEuc4 p) hf
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt
      have h2 : HasFDerivAt (fun q : Euc4 => σ' • (euc4ToEuc2Prod q).2)
          ((σ' • ContinuousLinearMap.id ℝ (Euc 2)).comp
            ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap))
          (handleToEuc4 p) :=
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt.const_smul σ'
      have hpr := h1.prodMk h2
      have heqL : ((fderiv ℝ ψ (p.1 : Euc 2)).comp
            ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)).prod
          ((σ' • ContinuousLinearMap.id ℝ (Euc 2)).comp
            ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)) =
          ((fderiv ℝ ψ (p.1 : Euc 2)).prodMap (σ' • ContinuousLinearMap.id ℝ (Euc 2))).comp
            euc4ProdCLE.toContinuousLinearMap := by ext q <;> rfl
      rw [heqL] at hpr
      exact euc4ProdCLE.symm.hasFDerivAt.comp (handleToEuc4 p) hpr
    rw [hfd.fderiv]
    have hsm_bij : Function.Bijective (σ' • ContinuousLinearMap.id ℝ (Euc 2)) :=
      ⟨fun v₁ v₂ hv => smul_right_injective (Euc 2) hσ'_pos.ne' hv,
       fun v => ⟨σ'⁻¹ • v, by
         change σ' • (σ'⁻¹ • v) = v
         rw [smul_smul, mul_inv_cancel₀ hσ'_pos.ne', one_smul]⟩⟩
    exact euc4ProdCLE.symm.bijective.comp ((Prod.map_bijective.mpr ⟨hψ_bij _ hp_lt, hsm_bij⟩).comp euc4ProdCLE.bijective)
  let ψH : StandardHandle → StandardHandle := fun p =>
    (⟨ψ p.1.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 p.1.1))⟩,
     ⟨σ' • p.2.1, by
       rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hσ'_pos.le]
       nlinarith [norm_le_one_of_closedD2 p.2]⟩)
  have hψH_cont : Continuous ψH :=
    ((hψ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul σ').subtype_mk _)
  have hψH_inj : Function.Injective ψH := fun p₁ p₂ hEq => by
    have h1 : ψ p₁.1.1 = ψ p₂.1.1 := congrArg (fun q : StandardHandle => q.1.1) hEq
    have h2 : σ' • p₁.2.1 = σ' • p₂.2.1 := congrArg (fun q : StandardHandle => q.2.1) hEq
    have hp1 : p₁.1 = p₂.1 := Subtype.ext (by
      have := congrArg ψ_inv h1
      rwa [hψ_inv_left _ (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 p₁.1, sq_pos_of_pos hε0]),
        hψ_inv_left _ (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 p₂.1, sq_pos_of_pos hε0])] at this)
    exact Prod.ext hp1 (Subtype.ext (smul_right_injective (Euc 2) hσ'_pos.ne' h2))
  have hS4_handle : ∀ p : StandardHandle, S4 (handleToEuc4 p) = handleToEuc4 (ψH p) := fun p => by
    dsimp only [S4, ψH, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hb_inj : Function.Injective (fun p : attachingRegion => (B0.D₀ k).framing (ψH p.1)) := fun p₁ p₂ hEq => by
    have h1 : (ψH p₁.1).1 ∈ C_bdy := ⟨p₁.1.1, mem_sphere_zero_iff_norm.mp p₁.2, rfl⟩
    have h2 : (ψH p₂.1).1 ∈ C_bdy := ⟨p₂.1.1, mem_sphere_zero_iff_norm.mp p₂.2, rfl⟩
    have hv1 : ‖((ψH p₁.1).2 : Euc 2)‖ ≤ σ_inj := by
      change ‖σ' • (p₁.1.2 : Euc 2)‖ ≤ σ_inj
      rw [norm_smul, Real.norm_of_nonneg hσ'_pos.le]
      nlinarith [norm_le_one_of_closedD2 p₁.1.2, min_le_right σ σ_inj]
    have hv2 : ‖((ψH p₂.1).2 : Euc 2)‖ ≤ σ_inj := by
      change ‖σ' • (p₂.1.2 : Euc 2)‖ ≤ σ_inj
      rw [norm_smul, Real.norm_of_nonneg hσ'_pos.le]
      nlinarith [norm_le_one_of_closedD2 p₂.1.2, min_le_right σ σ_inj]
    exact Subtype.ext (hψH_inj (hσ_inj _ _ h1 h2 hv1 hv2 hEq))
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_sub : FramedDiskBoundary M K := {
    map := fun p => (B0.D₀ k).framing (ψH p.1)
    isEmbedding := (((B0.D₀ k).framing.continuous.comp (hψH_cont.comp continuous_subtype_val)).isClosedEmbedding hb_inj).isEmbedding
    disjoint_obstacle := (B0.D₀ k).disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨ψH p.1, rfl⟩)
  }
  let D_sub : CInfFramedDisc b_sub := {
    framing := (B0.D₀ k).framing.comp ⟨ψH, hψH_cont⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := (B0.D₀ k).disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨ψH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := (B0.D₀ k).locally_injective (ψH p)
      exact ⟨ψH ⁻¹' U, hψH_cont.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => hψH_inj (hUinj hp₁ hp₂ hEq)⟩
    extMap := (B0.D₀ k).extMap ∘ S4
    contMDiff_extMap := (B0.D₀ k).contMDiff_extMap.comp hS4_cd.contMDiff
    extMap_eq := fun p => by
      change (B0.D₀ k).extMap (S4 (handleToEuc4 p)) = (B0.D₀ k).framing (ψH p)
      rw [hS4_handle, (B0.D₀ k).extMap_eq]
  }
  have hD_sub_core_D0 : ∀ x : ClosedD2, D_sub.core x = (B0.D₀ k).core ⟨ψ x.1,
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩ := fun x => by
    change (B0.D₀ k).framing (ψH (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      (B0.D₀ k).framing (⟨ψ x.1, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact congrArg (B0.D₀ k).framing (Prod.ext rfl (Subtype.ext (smul_zero σ')))
  have hD_sub_core_W : ∀ x : ClosedD2, D_sub.core x = (F.W k).wCore (lensInnerMap ε x.1) := fun x => by
    rw [hD_sub_core_D0 x, B0.D₀_core_eq k,
      hψ_cp x.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 x, sq_pos_of_pos hε0])]
  have hD_sub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_sub.extMap (handleToEuc4 p)) ∘ D_sub.extMap) (handleToEuc4 p)) := fun p =>
    swarmW04D_bij_comp (B0.D₀ k).contMDiff_extMap.contMDiffAt
      (by rw [hS4_handle p]; exact B0.D₀_bij k (ψH p))
      (hS4_cd.differentiable (by simp) _) (hS4_bij p)
  have hD_sub_avoid_Zall : Disjoint (Set.range D_sub.framing) Z_all := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hmem
    exact hσ_avoid _ ⟨p.1, mem_univ _, rfl⟩ _ (by
      change ‖σ' • (p.2 : Euc 2)‖ ≤ σ
      rw [norm_smul, Real.norm_of_nonneg hσ'_pos.le]
      nlinarith [norm_le_one_of_closedD2 p.2, min_le_left σ σ_inj]) hmem
  have hD_sub_hits : ∀ x : ClosedD2,
      ((∃ y : ClosedD2, y ≠ x ∧ D_sub.core x = D_sub.core y) ∨
       D_sub.core x ∈ (⋃ i, Set.range (A.F i).core) ∨
       D_sub.core x ∈ (⋃ i, Set.range (A.G i).core) ∨
       (∃ l : F.D.κ, l ≠ k ∧ D_sub.core x ∈ (F.W l).wCore '' parabLens2D)) →
      ‖x.1‖ < 1 - ε ^ 2 := by
    intro x hhit
    let x' : ClosedD2 := ⟨ψ x.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 x.1))⟩
    have hin : swarmW04GCoreParam r_e x'.1 ∈ lensInnerMap ε '' Metric.ball (0 : Euc 2) (1 - ε ^ 2) := by
      refine B0.D₀_hits_in_subLens k x' ?_
      rcases hhit with ⟨y, hyx, hyEq⟩ | hF | hG | ⟨l, hlk, hWl⟩
      · let y' : ClosedD2 := ⟨ψ y.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 y.1))⟩
        refine Or.inl ⟨y', fun h => hyx (Subtype.ext (by
          have h1 : ψ y.1 = ψ x.1 := congrArg Subtype.val h
          have h2 := congrArg ψ_inv h1
          rwa [hψ_inv_left y.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 y, sq_pos_of_pos hε0]),
            hψ_inv_left x.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 x, sq_pos_of_pos hε0])] at h2)),
          by rwa [← hD_sub_core_D0 x, ← hD_sub_core_D0 y]⟩
      · exact Or.inr (Or.inl (hD_sub_core_D0 x ▸ hF))
      · exact Or.inr (Or.inr (Or.inl (hD_sub_core_D0 x ▸ hG)))
      · exact Or.inr (Or.inr (Or.inr ⟨l, hlk, hD_sub_core_D0 x ▸ hWl⟩))
    change swarmW04GCoreParam r_e (ψ x.1) ∈ _ at hin
    rw [hψ_cp x.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 x, sq_pos_of_pos hε0])] at hin
    obtain ⟨w, hw, hwEq⟩ := hin
    have h1 := congrArg (lensInnerMapInv ε) hwEq
    have hx_sq : x.1 0 ^ 2 < 1 + ε ^ 2 :=
      hdom_cl x.1 (Metric.closedBall_subset_closedBall (by linarith [sq_nonneg ε]) x.2)
    have hw_sq : w 0 ^ 2 < 1 + ε ^ 2 :=
      hdom_cl w (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by nlinarith) hw))
    have hpx_sq : ((1 - ε) * x.1 0) ^ 2 < 1 := by
      have h0 : |x.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 0).trans (norm_le_one_of_closedD2 x)
      have h1 : (1 - ε) * |x.1 0| < 1 := by nlinarith
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε) (abs_nonneg (x.1 0))]
    have hpw_sq : ((1 - ε) * w 0) ^ 2 < 1 := by
      have h0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans
        (le_of_lt (by linarith [mem_ball_zero_iff.mp hw, sq_pos_of_pos hε0]))
      have h1 : (1 - ε) * |w 0| < 1 := by nlinarith
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith)]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε) (abs_nonneg (w 0))]
    rw [lensInnerMapInv_lensInnerMap hε0 (by linarith) hw_sq hpw_sq,
      lensInnerMapInv_lensInnerMap hε0 (by linarith) hx_sq hpx_sq] at h1
    exact h1 ▸ mem_ball_zero_iff.mp hw
  have hhitF_fin : {q : ClosedD2 × ι × ClosedD2 | D_sub.core q.1 = (A.F q.2.1).core q.2.2}.Finite := by
    let g : ClosedD2 × ι × ClosedD2 → ClosedD2 × ι × ClosedD2 :=
      fun q => (⟨ψ q.1.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 q.1.1))⟩, q.2)
    have hg_inj : Function.Injective g := fun a b h => by
      have h1 : ψ a.1.1 = ψ b.1.1 := congrArg (fun p : ClosedD2 × ι × ClosedD2 => p.1.1) h
      have h2 : a.2 = b.2 := by simpa [g] using congrArg Prod.snd h
      have hx : a.1 = b.1 := Subtype.ext (by
        have := congrArg ψ_inv h1
        rwa [hψ_inv_left a.1.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 a.1, sq_pos_of_pos hε0]),
          hψ_inv_left b.1.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 b.1, sq_pos_of_pos hε0])] at this)
      exact Prod.ext hx h2
    refine ((B0.D₀_GP0 k).hitF_fin.preimage hg_inj.injOn).subset fun q hq => ?_
    change (B0.D₀ k).core _ = (A.F q.2.1).core q.2.2; rw [← hD_sub_core_D0 q.1]; exact hq
  have hhitF_tr : ∀ (z : ClosedD2) (i : ι) (w : ClosedD2),
      D_sub.core z = (A.F i).core w →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_sub) (discCoreMap4D (A.F i)) z.1 w.1 ≠ 0 := by
    intro z i w hEq
    have hcomp : discCoreMap4D D_sub = discCoreMap4D (B0.D₀ k) ∘ ψ := by
      funext u; simp [discCoreMap4D, D_sub, S4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [hcomp]
    have hd_D0 : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D (B0.D₀ k) (ψ z.1)) ∘ discCoreMap4D (B0.D₀ k)) (ψ z.1) := by
      have hsm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (B0.D₀ k)) :=
        (B0.D₀ k).contMDiff_extMap.comp
          (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hch := (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (discCoreMap4D (B0.D₀ k) (ψ z.1))).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (ψ z.1) hsm.contMDiffAt)).differentiableAt (by simp)
    have hbij_z := hψ_bij z.1 (by dsimp only [a_cl]; linarith [norm_le_one_of_closedD2 z, sq_pos_of_pos hε0])
    rw [manifoldTransverseSign4D_comp_diffeo_left P.orient hd_D0
      (hψ_cd.differentiable (by simp) z.1) (det_ne_zero_of_bijective_euc2 hbij_z)]
    refine mul_ne_zero (by split_ifs <;> norm_num) ?_
    exact (B0.D₀_GP0 k).hitF_tr ⟨ψ z.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hψ_mem38 z.1))⟩
      i w (by rwa [← hD_sub_core_D0 z])
  exact ⟨{
    ψ := ψ
    ψ_inv := ψ_inv
    σ := σ'
    hσ_pos := hσ'_pos
    hσ_le := hσ'_le
    ψ_contDiff := hψ_cd
    ψ_mem_ball38 := hψ_mem38
    ψ_coreParam_eq := hψ_cp
    ψ_inv_contDiffOn := hψ_inv_cd
    ψ_open_img := hψ_open
    ψ_inv_left := hψ_inv_left
    ψ_inv_right := hψ_inv_right
    ψ_bij_fderiv := hψ_bij
    b_sub := b_sub
    D_sub := D_sub
    D_sub_ext_eq := fun x v => by change (B0.D₀ k).extMap (S4 (euc2ProdToEuc4 (x, v))) = _; simp [S4, euc4ToEuc2Prod_euc2ProdToEuc4]
    D_sub_core_eq := hD_sub_core_W
    D_sub_core_D0 := hD_sub_core_D0
    D_sub_bij := hD_sub_bij
    D_sub_range_sub_D0 := by rintro _ ⟨p, rfl⟩; exact ⟨ψH p, rfl⟩
    D_sub_range_disj_outerCollar := hD_sub_avoid_Zall.mono_right
      ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)
    D_sub_range_disj_slipChart := hD_sub_avoid_Zall.mono_right
      ((Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left)
    D_sub_range_disj_outerBand := hD_sub_avoid_Zall.mono_right Set.subset_union_right
    D_sub_range_disj_foreign_outerRing := fun l hlk =>
      hD_sub_avoid_Zall.mono_right (((Set.subset_iUnion (fun q : {q : F.D.κ // q ≠ k} => swarmW14OuterRing B0 q.1) ⟨l, hlk⟩).trans Set.subset_union_right).trans Set.subset_union_left)
    D_sub_core_inner_disj_own_outerRing := fun x hx => by
      rw [hD_sub_core_W x]
      exact Set.disjoint_right.mp (swarmW14_outerRing_disj_own_inner B0 k)
        ⟨lensInnerMap ε x.1, ⟨x.1, mem_ball_zero_iff.mpr hx, rfl⟩, rfl⟩
    D_sub_hits_in_ball := hD_sub_hits
    D_sub_hitF_fin := hhitF_fin
    D_sub_hitF_tr := hhitF_tr
    D_sub_avoid_F_dp := fun z a b hab hEq => by
      rw [hD_sub_core_D0 z]
      exact (B0.D₀_GP0 k).avoid_dp _ (Sum.inl a) (Sum.inl b) (fun h => hab (Sum.inl.inj h)) hEq
    D_sub_avoid_bdy := ((F.W k).disj_K.mono_right Set.subset_union_right).mono_left
      ((by rintro _ ⟨p, rfl⟩; exact ⟨ψH p, rfl⟩ : Set.range D_sub.framing ⊆ Set.range (B0.D₀ k).framing).trans
        (B0.D₀_range_sub_W k))
  }⟩

private lemma swarmW14_bij_fderiv_euc4_of_inv {f g : Euc4 → Euc4}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hinv : ∀ z, g (f z) = z) (z : Euc4) :
    Function.Bijective (fderiv ℝ f z) := by
  have hd1 := hf.differentiable (by simp) z
  have hd2 := hg.differentiable (by simp) (f z)
  have hcomp := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv
  have hid : g ∘ f = id := funext hinv
  rw [hid, fderiv_id] at hcomp
  have hinj : Function.Injective (fderiv ℝ f z) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, hv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 1200000 in
/-- **Smooth Sub-Disc Splice-Back (`swarmW14_splice_subDisc`)**:
Splices ANY regular `D_new : CInfFramedDisc S.b_sub` fixing `{1 - ε_lens k ^ 2 / 2 ≤ ‖p.1‖}`
verbatim back into `B0.D₀ k`, preserving `{7/16 ≤ ‖p.1‖}` verbatim (both `.framing` and `.extMap`),
full `bij_fderiv`, and exact core / range control! -/
theorem swarmW14_splice_subDisc
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ)
    (S : SwarmW14SubDiscData B0 k)
    (D_new : CInfFramedDisc S.b_sub)
    (hD_new_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_new.extMap (handleToEuc4 p)) ∘ D_new.extMap) (handleToEuc4 p)))
    (hD_new_collar : ∀ p : StandardHandle,
      1 - B0.B11.ε_lens k ^ 2 / 2 ≤ ‖(p.1 : Euc 2)‖ → D_new.framing p = S.D_sub.framing p) :
    ∃ Wd : CInfFramedDisc (B0.b₀ k),
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → Wd.framing p = (B0.D₀ k).framing p) ∧
      (∀ x v : Euc 2, (7 / 16 : ℝ) ≤ ‖x‖ →
        Wd.extMap (euc2ProdToEuc4 (x, v)) = (B0.D₀ k).extMap (euc2ProdToEuc4 (x, v))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Wd.extMap (handleToEuc4 p)) ∘ Wd.extMap) (handleToEuc4 p))) ∧
      (∀ x : ClosedD2,
        Wd.core ⟨S.ψ x.1, Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num) (S.ψ_mem_ball38 x.1))⟩ = D_new.core x) ∧
      (∀ y : ClosedD2,
        swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∉
          lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2 / 2) →
        Wd.core y = (B0.D₀ k).core y) ∧
      Set.range Wd.framing ⊆ Set.range (B0.D₀ k).framing ∪ Set.range D_new.framing := by
  classical
  let ε := B0.B11.ε_lens k
  have hε0 : 0 < ε := B0.B11.hε_lens_pos k
  have hε_lt : ε < 1 / 8 := B0.B11.hε_lens_lt k
  let R_sub : ℝ := 1 - ε ^ 2 / 2
  let R_mid : ℝ := 1 - ε ^ 2 / 4
  let R_hi : ℝ := 1 - ε ^ 2 / 8
  have hR_lt1 : R_sub < R_mid := by dsimp only [R_sub, R_mid]; nlinarith [sq_pos_of_pos hε0]
  have hR_lt2 : R_mid < R_hi := by dsimp only [R_mid, R_hi]; nlinarith [sq_pos_of_pos hε0]
  have hR_hi_lt : R_hi < 1 := by dsimp only [R_hi]; nlinarith [sq_pos_of_pos hε0]
  have hR_hi_a : R_hi < 1 + ε ^ 2 / 16 := by dsimp only [R_hi]; nlinarith [sq_pos_of_pos hε0]
  let q_sq : Euc 2 → Euc 2 := swarmW04DSqR (5 / 8) (1 / 4)
  have hq_cd : ContDiff ℝ ∞ q_sq := swarmW04D_contDiff_sqR (by norm_num)
  have hq_mem : ∀ w : Euc 2, q_sq w ∈ ClosedD2 := fun w => by
    rw [mem_closedBall_zero_iff]
    have hsq := swarmW04D_sqR_normSq_le (a := 5 / 8) (τ := 1 / 4) (by norm_num) (by norm_num) w
    nlinarith [norm_nonneg (q_sq w)]
  have hq_eq : ∀ v : Euc 2, ‖v‖ ≤ 5 / 4 → q_sq ((1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • v := fun v hv =>
    swarmW04D_sqR_eq (by norm_num) (by norm_num) (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith)
  let χ : Euc 2 → ℝ := fun u =>
    Real.smoothTransition ((‖u‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((7 / 16 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))
  have hnsq_cd : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hnsq_cd.sub contDiff_const).div_const _)
  have hχ_0 : ∀ u : Euc 2, ‖u‖ ≤ 3 / 8 → χ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [norm_nonneg u]) (by norm_num))
  have hχ_1 : ∀ u : Euc 2, 7 / 16 ≤ ‖u‖ → χ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (7 / 16) ^ 2 - (3 / 8) ^ 2)]; nlinarith)
  let θ : Euc 2 → Euc 2 → Euc 2 := fun u v =>
    (1 - χ u) • (S.σ • q_sq ((1 / 2 : ℝ) • v)) + χ u • v
  have hθ_cd : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => θ p.1 p.2) :=
    ((contDiff_const.sub (hχ_cd.comp contDiff_fst)).smul
      ((hq_cd.comp (contDiff_snd.const_smul (1 / 2 : ℝ))).const_smul S.σ)).add
      ((hχ_cd.comp contDiff_fst).smul contDiff_snd)
  let U_in : Set (Euc 2) := S.ψ '' Metric.ball (0 : Euc 2) R_hi
  let K_mid : Set (Euc 2) := S.ψ '' Metric.closedBall (0 : Euc 2) R_mid
  have hU_in_sub : U_in ⊆ S.ψ '' Metric.ball (0 : Euc 2) (1 + ε ^ 2 / 16) :=
    Set.image_mono (Metric.ball_subset_ball hR_hi_a.le)
  have hU_in_open : IsOpen U_in := by
    have hEq : U_in = (S.ψ '' Metric.ball (0 : Euc 2) (1 + ε ^ 2 / 16)) ∩ S.ψ_inv ⁻¹' Metric.ball (0 : Euc 2) R_hi := by
      ext u; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, Metric.ball_subset_ball hR_hi_a.le hx, rfl⟩,
          by change S.ψ_inv (S.ψ x) ∈ Metric.ball (0 : Euc 2) R_hi
             rw [S.ψ_inv_left x (lt_trans (mem_ball_zero_iff.mp hx) hR_hi_a)]; exact hx⟩
      · rintro ⟨hu, hinv⟩
        exact ⟨S.ψ_inv u, hinv, S.ψ_inv_right u hu⟩
    rw [hEq]
    exact S.ψ_inv_contDiffOn.continuousOn.isOpen_inter_preimage S.ψ_open_img Metric.isOpen_ball
  have hK_mid_cl : IsClosed K_mid :=
    ((isCompact_closedBall (0 : Euc 2) R_mid).image S.ψ_contDiff.continuous).isClosed
  let extIn : Euc4 → M := fun z =>
    D_new.extMap (euc2ProdToEuc4 (S.ψ_inv (euc4ToEuc2Prod z).1, q_sq ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).2)))
  let extOut : Euc4 → M := fun z =>
    (B0.D₀ k).extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, θ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2))
  let extM : Euc4 → M := fun z =>
    if (euc4ToEuc2Prod z).1 ∈ U_in then extIn z else extOut z
  have hoverlap : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_in → (euc4ToEuc2Prod z).1 ∉ S.ψ '' Metric.ball (0 : Euc 2) R_sub →
      extIn z = extOut z := by
    intro z hu_in hu_out
    obtain ⟨x, hx_hi, hx_eq⟩ := hu_in
    have hx_ge : R_sub ≤ ‖x‖ := by
      by_contra hlt; push Not at hlt
      exact hu_out ⟨x, mem_ball_zero_iff.mpr hlt, hx_eq⟩
    have hx_le1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx_hi).le.trans hR_hi_lt.le
    have hinv_eq : S.ψ_inv (euc4ToEuc2Prod z).1 = x := by
      rw [← hx_eq]; exact S.ψ_inv_left x (lt_trans (mem_ball_zero_iff.mp hx_hi) hR_hi_a)
    have hχ0 : χ (euc4ToEuc2Prod z).1 = 0 := hχ_0 _ (by rw [← hx_eq]; exact (mem_ball_zero_iff.mp (S.ψ_mem_ball38 x)).le)
    let p_new : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx_le1⟩,
      ⟨q_sq ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).2), hq_mem _⟩)
    dsimp only [extIn, extOut, θ]
    rw [hinv_eq, hχ0, sub_zero, one_smul, zero_smul, add_zero]
    change D_new.extMap (handleToEuc4 p_new) = _
    rw [D_new.extMap_eq p_new, hD_new_collar p_new hx_ge, ← S.D_sub.extMap_eq p_new]
    change S.D_sub.extMap (euc2ProdToEuc4 (x, q_sq ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).2))) = _
    rw [S.D_sub_ext_eq, hx_eq]
  have hextIn_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extIn {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_in} := by
    have h1 : ContDiffOn ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 (S.ψ_inv (euc4ToEuc2Prod z).1, q_sq ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).2)))
        {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_in} :=
      euc4ProdCLE.symm.contDiff.comp_contDiffOn
        (((S.ψ_inv_contDiffOn.mono hU_in_sub).comp (contDiff_fst.comp euc4ProdCLE.contDiff).contDiffOn fun _ h => h).prodMk
          (hq_cd.comp ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul (1 / 2 : ℝ))).contDiffOn)
    exact D_new.contMDiff_extMap.comp_contMDiffOn h1.contMDiffOn
  have hextOut_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extOut :=
    (B0.D₀ k).contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (hθ_cd.comp euc4ProdCLE.contDiff))).contMDiff
  have hextM_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z => by
    by_cases h1 : (euc4ToEuc2Prod z).1 ∈ U_in
    · have hO : IsOpen {q : Euc4 | (euc4ToEuc2Prod q).1 ∈ U_in} :=
        hU_in_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      exact (hextIn_sm.contMDiffAt (hO.mem_nhds h1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds h1) fun q hq => by
          change (if (euc4ToEuc2Prod q).1 ∈ U_in then extIn q else extOut q) = extIn q
          have hq' : (euc4ToEuc2Prod q).1 ∈ U_in := hq
          simp only [hq', ↓reduceIte])
    · have hnotK : (euc4ToEuc2Prod z).1 ∉ K_mid := fun hm =>
        h1 (Set.image_mono (Metric.closedBall_subset_ball hR_lt2) hm)
      have hO : IsOpen {q : Euc4 | (euc4ToEuc2Prod q).1 ∉ K_mid} :=
        hK_mid_cl.isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      exact hextOut_sm.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hnotK) fun q hq => by
          dsimp only [extM]
          by_cases hqin : (euc4ToEuc2Prod q).1 ∈ U_in
          · simp only [hqin, ↓reduceIte]
            exact hoverlap q hqin fun hsub => hq (Set.image_mono (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall hR_lt1.le)) hsub)
          · simp only [hqin, ↓reduceIte])
  have hextM_ge716 : ∀ x v : Euc 2, (7 / 16 : ℝ) ≤ ‖x‖ →
      extM (euc2ProdToEuc4 (x, v)) = (B0.D₀ k).extMap (euc2ProdToEuc4 (x, v)) := fun x v hx => by
    have hnotIn : x ∉ U_in := by
      rintro ⟨y, _, rfl⟩; linarith [mem_ball_zero_iff.mp (S.ψ_mem_ball38 y)]
    dsimp only [extM, extOut, θ]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simp only [hnotIn, ↓reduceIte]
    rw [hχ_1 x hx, sub_self, zero_smul, zero_add, one_smul]
  -- Compute `extM` on `StandardHandle` and verify `bij_fderiv` at EVERY `p : StandardHandle`!
  let α : Euc 2 → ℝ := fun u => (1 - χ u) * (S.σ / 2) + χ u
  have hα_cd : ContDiff ℝ ∞ α :=
    ((contDiff_const.sub hχ_cd).mul contDiff_const).add hχ_cd
  have hα_bd : ∀ u : Euc 2, S.σ / 2 ≤ α u ∧ α u ≤ 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((7 / 16 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - (3 / 8 : ℝ) ^ 2) / ((7 / 16 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))
    dsimp only [α, χ]; constructor <;> nlinarith [S.hσ_pos, S.hσ_le]
  have hα_pos : ∀ u : Euc 2, 0 < α u := fun u => lt_of_lt_of_le (by linarith [S.hσ_pos]) (hα_bd u).1
  have hθ_eq_α : ∀ u v : Euc 2, ‖v‖ ≤ 5 / 4 → θ u v = α u • v := fun u v hv => by
    dsimp only [θ, α]; rw [hq_eq v hv, smul_smul, smul_smul, ← add_smul]; ring_nf
  have hExt_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    by_cases h1 : (p.1 : Euc 2) ∈ U_in
    · have hO : IsOpen ({q : Euc4 | (euc4ToEuc2Prod q).1 ∈ U_in} ∩ {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ < 5 / 4}) :=
        (hU_in_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hpO : handleToEuc4 p ∈ {q : Euc4 | (euc4ToEuc2Prod q).1 ∈ U_in} ∩ {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ < 5 / 4} := by
        refine ⟨?_, ?_⟩
        · change (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_in; rw [euc4ToEuc2Prod_handleToEuc4]; exact h1
        · change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 5 / 4; rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.2]
      let L_in : Euc4 → Euc4 := fun q => euc2ProdToEuc4 (S.ψ_inv (euc4ToEuc2Prod q).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod q).2)
      have hev : extM =ᶠ[𝓝 (handleToEuc4 p)] D_new.extMap ∘ L_in := by
        filter_upwards [hO.mem_nhds hpO] with q ⟨hq1, hq2⟩
        dsimp only [extM, extIn, L_in, Function.comp_apply]
        have hq1' : (euc4ToEuc2Prod q).1 ∈ U_in := hq1
        have hq2' : ‖(euc4ToEuc2Prod q).2‖ < 5 / 4 := hq2
        simp only [hq1', ↓reduceIte]
        rw [hq_eq _ hq2'.le]
      have hval : extM (handleToEuc4 p) = D_new.extMap (L_in (handleToEuc4 p)) := hev.self_of_nhds
      rw [hval, (hev.fun_comp (chartAt Euc4 (D_new.extMap (L_in (handleToEuc4 p))))).fderiv_eq]
      obtain ⟨x, hx_hi, hx_eq⟩ := h1
      have hinv_p : S.ψ_inv (p.1 : Euc 2) = x := by
        rw [← hx_eq]; exact S.ψ_inv_left x (lt_trans (mem_ball_zero_iff.mp hx_hi) hR_hi_a)
      let p' : StandardHandle :=
        (⟨x, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hx_hi).le.trans hR_hi_lt.le)⟩,
         ⟨(1 / 2 : ℝ) • (p.2 : Euc 2), by
           rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
           linarith [norm_le_one_of_closedD2 p.2]⟩)
      have hL_p : L_in (handleToEuc4 p) = handleToEuc4 p' := by
        dsimp only [L_in, p', handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hinv_p]
      have hL_cd : ContDiffAt ℝ ∞ L_in (handleToEuc4 p) :=
        euc4ProdCLE.symm.contDiff.contDiffAt.comp _
          (((S.ψ_inv_contDiffOn.mono hU_in_sub).contDiffAt (hU_in_open.mem_nhds (by
            change (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ U_in; rw [euc4ToEuc2Prod_handleToEuc4]; exact ⟨x, hx_hi, hx_eq⟩))).comp _
            (contDiff_fst.comp euc4ProdCLE.contDiff).contDiffAt |>.prodMk
              ((contDiff_snd.comp euc4ProdCLE.contDiff).const_smul (1 / 2 : ℝ)).contDiffAt)
      have hψinv_bij : Function.Bijective (fderiv ℝ S.ψ_inv (p.1 : Euc 2)) := by
        have hd1 : DifferentiableAt ℝ S.ψ x := S.ψ_contDiff.differentiable (by simp) x
        have hd2 : DifferentiableAt ℝ S.ψ_inv (S.ψ x) :=
          ((S.ψ_inv_contDiffOn.mono hU_in_sub).contDiffAt (hU_in_open.mem_nhds ⟨x, hx_hi, rfl⟩)).differentiableAt (by simp)
        have hev_id : S.ψ_inv ∘ S.ψ =ᶠ[𝓝 x] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hR_hi_a.le hx_hi)] with y hy
          exact S.ψ_inv_left y (mem_ball_zero_iff.mp hy)
        have hcomp := (hd2.hasFDerivAt.comp x hd1.hasFDerivAt).fderiv
        rw [hev_id.fderiv_eq, fderiv_id, hx_eq] at hcomp
        have hsurj : Function.Surjective (fderiv ℝ S.ψ_inv (p.1 : Euc 2)) := fun v =>
          ⟨fderiv ℝ S.ψ x v, by
            have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hcomp
            simpa [ContinuousLinearMap.comp_apply] using this.symm⟩
        exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
      have hL_bij : Function.Bijective (fderiv ℝ L_in (handleToEuc4 p)) := by
        have hd_inv : DifferentiableAt ℝ S.ψ_inv (p.1 : Euc 2) :=
          ((S.ψ_inv_contDiffOn.mono hU_in_sub).contDiffAt (hU_in_open.mem_nhds ⟨x, hx_hi, hx_eq⟩)).differentiableAt (by simp)
        have hfd : HasFDerivAt L_in
            (euc4ProdCLE.symm.toContinuousLinearMap.comp
              (((fderiv ℝ S.ψ_inv (p.1 : Euc 2)).prodMap ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2))).comp
                euc4ProdCLE.toContinuousLinearMap)) (handleToEuc4 p) := by
          have hp1 : (euc4ToEuc2Prod (handleToEuc4 p)).1 = (p.1 : Euc 2) := by rw [euc4ToEuc2Prod_handleToEuc4]
          have ha' : HasFDerivAt (fun q : Euc4 => S.ψ_inv (euc4ToEuc2Prod q).1)
              ((fderiv ℝ S.ψ_inv (p.1 : Euc 2)).comp
                ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)) (handleToEuc4 p) := by
            have hf : HasFDerivAt S.ψ_inv (fderiv ℝ S.ψ_inv (p.1 : Euc 2)) (euc4ToEuc2Prod (handleToEuc4 p)).1 :=
              hp1.symm ▸ hd_inv.hasFDerivAt
            exact HasFDerivAt.comp (g := S.ψ_inv) (handleToEuc4 p) hf
              ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt
          have hb : HasFDerivAt (fun q : Euc4 => (1 / 2 : ℝ) • (euc4ToEuc2Prod q).2)
              (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)).comp
                ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap))
              (handleToEuc4 p) :=
            ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap).hasFDerivAt.const_smul (1 / 2 : ℝ)
          have hpr := ha'.prodMk hb
          have heqL : ((fderiv ℝ S.ψ_inv (p.1 : Euc 2)).comp
                ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)).prod
              (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)).comp
                ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp euc4ProdCLE.toContinuousLinearMap)) =
              ((fderiv ℝ S.ψ_inv (p.1 : Euc 2)).prodMap ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2))).comp
                euc4ProdCLE.toContinuousLinearMap := by ext q <;> rfl
          rw [heqL] at hpr; exact euc4ProdCLE.symm.hasFDerivAt.comp (handleToEuc4 p) hpr
        rw [hfd.fderiv]
        have hsm_bij : Function.Bijective ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) :=
          ⟨fun v₁ v₂ hv => smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hv,
           fun v => ⟨(2 : ℝ) • v, by change (1 / 2 : ℝ) • ((2 : ℝ) • v) = v; rw [smul_smul]; norm_num⟩⟩
        exact euc4ProdCLE.symm.bijective.comp ((Prod.map_bijective.mpr ⟨hψinv_bij, hsm_bij⟩).comp euc4ProdCLE.bijective)
      exact swarmW04D_bij_comp D_new.contMDiff_extMap.contMDiffAt
        (by rw [hL_p]; exact hD_new_bij p') (hL_cd.differentiableAt (by simp)) hL_bij
    · have hnotK : (p.1 : Euc 2) ∉ K_mid := fun hm =>
        h1 (Set.image_mono (Metric.closedBall_subset_ball hR_lt2) hm)
      have hO : IsOpen ({q : Euc4 | (euc4ToEuc2Prod q).1 ∉ K_mid} ∩ {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ < 5 / 4}) :=
        (hK_mid_cl.isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
          (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hpO : handleToEuc4 p ∈ {q : Euc4 | (euc4ToEuc2Prod q).1 ∉ K_mid} ∩ {q : Euc4 | ‖(euc4ToEuc2Prod q).2‖ < 5 / 4} := by
        refine ⟨?_, ?_⟩
        · change (euc4ToEuc2Prod (handleToEuc4 p)).1 ∉ K_mid; rw [euc4ToEuc2Prod_handleToEuc4]; exact hnotK
        · change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ < 5 / 4; rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.2]
      let L_out : Euc4 → Euc4 := fun q => euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, α (euc4ToEuc2Prod q).1 • (euc4ToEuc2Prod q).2)
      let L_out_inv : Euc4 → Euc4 := fun q => euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, (α (euc4ToEuc2Prod q).1)⁻¹ • (euc4ToEuc2Prod q).2)
      have hLo_cd : ContDiff ℝ ∞ L_out :=
        euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
          ((hα_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
      have hLoi_cd : ContDiff ℝ ∞ L_out_inv :=
        euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
          (((hα_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun _ => (hα_pos _).ne').smul
            (contDiff_snd.comp euc4ProdCLE.contDiff)))
      have hLo_linv : ∀ q, L_out_inv (L_out q) = q := fun q => by
        dsimp only [L_out, L_out_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [smul_smul, inv_mul_cancel₀ (hα_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hev : extM =ᶠ[𝓝 (handleToEuc4 p)] (B0.D₀ k).extMap ∘ L_out := by
        filter_upwards [hO.mem_nhds hpO] with q ⟨hq1, hq2⟩
        have hEq_o : extM q = extOut q := by
          dsimp only [extM]
          by_cases hqin : (euc4ToEuc2Prod q).1 ∈ U_in
          · simp only [hqin, ↓reduceIte]
            exact hoverlap q hqin fun hsub => hq1 (Set.image_mono (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall hR_lt1.le)) hsub)
          · simp only [hqin, ↓reduceIte]
        have hq2' : ‖(euc4ToEuc2Prod q).2‖ < 5 / 4 := hq2
        rw [hEq_o]; dsimp only [extOut, L_out, Function.comp_apply]; rw [hθ_eq_α _ _ hq2'.le]
      have hval : extM (handleToEuc4 p) = (B0.D₀ k).extMap (L_out (handleToEuc4 p)) := hev.self_of_nhds
      rw [hval, (hev.fun_comp (chartAt Euc4 ((B0.D₀ k).extMap (L_out (handleToEuc4 p))))).fderiv_eq]
      let p' : StandardHandle :=
        (p.1, ⟨α (p.1 : Euc 2) • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hα_pos _).le]
          nlinarith [(hα_bd (p.1 : Euc 2)).2, norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2), hα_pos (p.1 : Euc 2)]⟩)
      have hL_p : L_out (handleToEuc4 p) = handleToEuc4 p' := by
        dsimp only [L_out, p', handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact swarmW04D_bij_comp (B0.D₀ k).contMDiff_extMap.contMDiffAt
        (by rw [hL_p]; exact B0.D₀_bij k p')
        (hLo_cd.differentiable (by simp) _)
        (swarmW14_bij_fderiv_euc4_of_inv hLo_cd hLoi_cd hLo_linv _)
  have hExt_rng : ∀ p : StandardHandle, extM (handleToEuc4 p) ∈ Set.range (B0.D₀ k).framing ∪ Set.range D_new.framing := fun p => by
    dsimp only [extM]; rw [euc4ToEuc2Prod_handleToEuc4]
    by_cases h1 : (p.1 : Euc 2) ∈ U_in
    · simp only [h1, ↓reduceIte]; right
      obtain ⟨x, hx_hi, hx_eq⟩ := h1
      have hinv_p : S.ψ_inv (p.1 : Euc 2) = x := by
        rw [← hx_eq]; exact S.ψ_inv_left x (lt_trans (mem_ball_zero_iff.mp hx_hi) hR_hi_a)
      let p' : StandardHandle :=
        (⟨x, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hx_hi).le.trans hR_hi_lt.le)⟩,
         ⟨q_sq ((1 / 2 : ℝ) • (p.2 : Euc 2)), hq_mem _⟩)
      refine ⟨p', ?_⟩
      dsimp only [extIn]; rw [euc4ToEuc2Prod_handleToEuc4, hinv_p]
      exact (D_new.extMap_eq p').symm
    · simp only [h1, ↓reduceIte]; left
      dsimp only [extOut]; rw [euc4ToEuc2Prod_handleToEuc4, hθ_eq_α _ _ (by linarith [norm_le_one_of_closedD2 p.2])]
      let p' : StandardHandle :=
        (p.1, ⟨α (p.1 : Euc 2) • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hα_pos _).le]
          nlinarith [(hα_bd (p.1 : Euc 2)).2, norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2), hα_pos (p.1 : Euc 2)]⟩)
      exact ⟨p', ((B0.D₀ k).extMap_eq p').symm⟩
  let Wd : CInfFramedDisc (B0.b₀ k) := cinfFramedDisc_of_global_immersion_4d (B0.b₀ k) extM hextM_sm
    (fun p => by
      have h716 : (7 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
      exact (hextM_ge716 p.1.1 p.1.2 h716).trans (((B0.D₀ k).extMap_eq p.1).trans ((B0.D₀ k).agrees_boundary p)))
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hK
      rcases hExt_rng p with hD0 | hDn
      · exact Set.disjoint_left.mp (B0.D₀ k).disjoint_K hD0 hK
      · exact Set.disjoint_left.mp D_new.disjoint_K hDn hK)
    (fun p => ⟨chartAt Euc4 (extM (handleToEuc4 p)), IsManifold.chart_mem_maximalAtlas _,
      mem_chart_source Euc4 _, hExt_bij p⟩)
  refine ⟨Wd, fun p hp => ?_, hextM_ge716, hExt_bij, ?_, ?_, ?_⟩
  · change extM (handleToEuc4 p) = (B0.D₀ k).framing p
    exact (hextM_ge716 p.1.1 p.2.1 hp).trans ((B0.D₀ k).extMap_eq p)
  · intro x
    change extM (euc2ProdToEuc4 (S.ψ x.1, 0)) = D_new.core x
    by_cases hlt : ‖x.1‖ < R_hi
    · dsimp only [extM, extIn]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hin : S.ψ x.1 ∈ U_in := ⟨x.1, mem_ball_zero_iff.mpr hlt, rfl⟩
      simp only [hin, ↓reduceIte]
      rw [S.ψ_inv_left x.1 (lt_trans hlt hR_hi_a), hq_eq 0 (by simp; norm_num), smul_zero]
      exact D_new.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    · push Not at hlt
      have hnotIn : S.ψ x.1 ∉ U_in := by
        rintro ⟨y, hy, hyEq⟩
        have hxy : y = x.1 := by
          have := congrArg S.ψ_inv hyEq
          rwa [S.ψ_inv_left y (lt_trans (mem_ball_zero_iff.mp hy) hR_hi_a),
            S.ψ_inv_left x.1 (by linarith [norm_le_one_of_closedD2 x, sq_pos_of_pos hε0])] at this
        have hy' := mem_ball_zero_iff.mp hy; rw [hxy] at hy'; linarith
      dsimp only [extM, extOut]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      simp only [hnotIn, ↓reduceIte]
      rw [hθ_eq_α _ _ (by simp; norm_num), smul_zero]
      have hge : R_sub ≤ ‖x.1‖ := le_trans (le_trans hR_lt1.le hR_lt2.le) hlt
      have h1 := hD_new_collar (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      change D_new.core x = S.D_sub.core x at h1
      rw [h1, S.D_sub_core_D0 x]
      exact (B0.D₀ k).extMap_eq (⟨S.ψ x.1, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num) (S.ψ_mem_ball38 x.1))⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro y hy
    change extM (euc2ProdToEuc4 (y.1, 0)) = (B0.D₀ k).core y
    have hnot_sub : y.1 ∉ S.ψ '' Metric.ball (0 : Euc 2) R_sub := by
      rintro ⟨x, hx, hxEq⟩
      apply hy
      rw [← hxEq, S.ψ_coreParam_eq x (by linarith [mem_ball_zero_iff.mp hx, hR_lt1, hR_lt2, hR_hi_a])]
      exact ⟨x, hx, rfl⟩
    have hEq_o : extM (euc2ProdToEuc4 (y.1, 0)) = extOut (euc2ProdToEuc4 (y.1, 0)) := by
      dsimp only [extM]
      by_cases hqin : y.1 ∈ U_in
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hqin, ↓reduceIte]
        exact hoverlap _ (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4]) (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4])
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hqin, ↓reduceIte]
    rw [hEq_o]; dsimp only [extOut]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hθ_eq_α _ _ (by simp; norm_num), smul_zero]
    exact (B0.D₀ k).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  · rintro _ ⟨p, rfl⟩; exact hExt_rng p

end SubLensPullbackAndSplice

/-! ## Section 3: Single Sub-Disc Cleaning via Strip+Corner-Avoiding Piping -/

section SingleSubDiscClean

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW14_F_all_dp_finite (i : ι) :
    {x : Euc 2 | x ∈ OpenD2 ∧
      ((∃ y : ClosedD2, y.1 ≠ x ∧ (A.F i).core y = discCoreMap4D (A.F i) x) ∨
       (∃ j : ι, j ≠ i ∧ ∃ y : ClosedD2, (A.F j).core y = discCoreMap4D (A.F i) x))}.Finite := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let J_near : Set ι := {j : ι | (Set.range (A.F j).framing ∩ Set.range (A.F i).framing).Nonempty}
  have hJ_fin : J_near.Finite := by
    choose U hU_nhds hU_fin using fun y : M => A.FG_lf y
    obtain ⟨t, ht⟩ := (isCompact_range (A.F i).framing.continuous).elim_nhds_subcover U (fun y _ => hU_nhds y)
    refine (t.finite_toSet.biUnion fun y _ => hU_fin y).subset fun j ⟨m, hmFj, hmFi⟩ => ?_
    obtain ⟨y, hy, hmy⟩ := mem_iUnion₂.mp (ht.2 hmFi)
    exact mem_iUnion₂.mpr ⟨y, hy, m, Or.inl hmFj, hmy⟩
  have hself_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (A.F i).core p.1 = (A.F i).core p.2}.Finite :=
    (A.FF_self_balanced i).1
  have hcross_fin : ∀ j : ι, j ≠ i →
      {p : ClosedD2 × ClosedD2 | (A.F i).core p.1 = (A.F j).core p.2}.Finite := fun j hji =>
    (A.FF_ne_balanced i j hji.symm).1
  let S_j (j : ι) : Set (Euc 2) :=
    if hji : j ≠ i then (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
      {p : ClosedD2 × ClosedD2 | (A.F i).core p.1 = (A.F j).core p.2} else ∅
  have hSj_fin : ∀ j ∈ J_near, (S_j j).Finite := fun j _ => by
    dsimp only [S_j]
    split_ifs with hji
    · exact (hcross_fin j hji).image _
    · exact Set.finite_empty
  refine ((hself_fin.image fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)).union
    (hJ_fin.biUnion hSj_fin)).subset ?_
  rintro x ⟨hxO, hdp⟩
  let xC : ClosedD2 := ⟨x, Metric.ball_subset_closedBall hxO⟩
  have hx_eq : discCoreMap4D (A.F i) x = (A.F i).core xC :=
    (A.F i).extMap_eq (xC, ⟨0, mem_closedBall_self zero_le_one⟩)
  rcases hdp with ⟨y, hyne, hyEq⟩ | ⟨j, hji, y, hyEq⟩
  · left
    exact ⟨(xC, y), ⟨fun h => hyne (congrArg Subtype.val h).symm, (hx_eq ▸ hyEq).symm⟩, rfl⟩
  · right
    have hj_mem : j ∈ J_near := ⟨(A.F j).core y, (A.F j).range_core_subset ⟨y, rfl⟩,
      (A.F i).range_core_subset ⟨xC, hx_eq.symm.trans hyEq.symm⟩⟩
    refine mem_iUnion₂.mpr ⟨j, hj_mem, ?_⟩
    change x ∈ S_j j; dsimp only [S_j]; split_ifs
    exact ⟨(xC, y), (hx_eq ▸ hyEq).symm, rfl⟩

private lemma swarmW14_single_hit_pipeData
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ)
    (S : SwarmW14SubDiscData B0 k)
    (y_D : ClosedD2) (i : ι) (x_start : ClosedD2)
    (hHit : S.D_sub.core y_D = (A.F i).core x_start)
    {ρ_cap : ℝ} (hρ_cap : 0 < ρ_cap) :
    ∃ (D_loc : CInfFramedDisc S.b_sub) (g_m : CInfFramedSphere M K)
      (T_loc : SmoothPipeTubingData D_loc g_m) (r_supp : ℝ),
      T_loc.x₀ = y_D.1 ∧ T_loc.ρ₀ < r_supp ∧ r_supp < ρ_cap ∧ T_loc.η ≤ swarmW04CEtaTube ∧
      D_loc.core = S.D_sub.core ∧
      Set.range D_loc.framing ⊆ Set.range S.D_sub.framing ∧
      (∀ x w : Euc 2, r_supp ≤ ‖x - y_D.1‖ →
        D_loc.extMap (euc2ProdToEuc4 (x, w)) = S.D_sub.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_loc.extMap (handleToEuc4 p)) ∘ D_loc.extMap) (handleToEuc4 p))) ∧
      (∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_m.framing (y, v)) ∘ sphereLocalFramedMap4D g_m y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))) ∧
      T_loc.pipeChart.imgBall ⊆ (A.F i).framing '' handleInterior ∧
      Set.range g_m.framing ⊆ Set.range (A.G i).framing ∧
      Disjoint (T_loc.pipeChart.imgBall ∪ Set.range g_m.framing)
        ((⋃ m : B0.B11.F.D.κ, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap) ∪
         (⋃ m : B0.B11.F.D.κ, (B0.slipChart m).chart.imgBall) ∪
         (⋃ l : B0.B11.F.D.κ, swarmW14OuterRing B0 l) ∪
         (⋃ m : B0.B11.F.D.κ, swarmW14OuterBand B0 m) ∪
         (⋃ j : {j : ι // j ≠ i}, Set.range (A.F j.1).core)) ∧
      Set.range (A.F i).core ∩ T_loc.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
        T_loc.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) ∧
      (∀ y : SphereS2, y ≠ T_loc.u₀ → g_m.core y ∉ Set.range (A.F i).core) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let F := B0.B11.F
  let Z_col : Set M := ⋃ m : F.D.κ, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap
  let Z_slip : Set M := ⋃ m : F.D.κ, (B0.slipChart m).chart.imgBall
  let Z_ring : Set M := ⋃ l : F.D.κ, swarmW14OuterRing B0 l
  let Z_band : Set M := ⋃ m : F.D.κ, swarmW14OuterBand B0 m
  let Z_forF : Set M := ⋃ j : {j : ι // j ≠ i}, Set.range (A.F j.1).core
  let Z_obs : Set M := Z_col ∪ Z_slip ∪ Z_ring ∪ Z_band ∪ Z_forF
  have hcol_sub_N : ∀ m, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap ⊆ F.N m := fun m => by
    rintro _ ⟨q, rfl⟩
    rw [← B0.col.collarExt_eq (B0.hcol_D ▸ m) q]
    have hsub := B0.col.collarExt_sub_N (B0.hcol_D ▸ m)
      ⟨handleToEuc4 q.1, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩
    rw [B0.hcol_N m] at hsub; exact interior_subset hsub
  have hZ_col_cl : IsClosed Z_col :=
    (F.N_lf.subset hcol_sub_N).isClosed_iUnion fun m => (isCompact_range (B0.col.outerCollar _).isEmbedding.continuous).isClosed
  have hZ_slip_cl : IsClosed Z_slip :=
    (F.N_lf.subset fun m => (B0.slip_imgBall_sub_B11_img m).trans ((B0.B11.corner_imgBall_sub_N m).trans interior_subset)).isClosed_iUnion
      fun m => (B0.slipChart m).chart.isCompact_imgBall.isClosed
  have hZ_ring_cl : IsClosed Z_ring := swarmW14_isClosed_iUnion_outerRing B0
  have hZ_band_cl : IsClosed Z_band := swarmW14_isClosed_iUnion_outerBand B0
  have hZ_forF_cl : IsClosed Z_forF :=
    ((A.FG_lf.subset fun j => ((A.F j).range_core_subset).trans Set.subset_union_left).comp_injective
      Subtype.val_injective).isClosed_iUnion fun j => (isCompact_range (A.F j.1).core.continuous).isClosed
  have hZ_obs_cl : IsClosed Z_obs := (((hZ_col_cl.union hZ_slip_cl).union hZ_ring_cl).union hZ_band_cl).union hZ_forF_cl
  -- 1. Thin `A.G i` via `swarmW07_thin_sphere` to avoid `Z_obs` completely!
  have hG_disj_obs : ∀ u ∈ (Set.univ : Set SphereS2), (A.G i).core u ∉ Z_obs := fun u _ hmem => by
    rcases hmem with (((hcol | hslip) | hring) | hband) | hforF
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hcol
      exact Set.disjoint_left.mp (F.N_avoid m) (hcol_sub_N m hm) (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hslip
      have hNm : (A.G i).core u ∈ F.N m :=
        interior_subset (B0.B11.corner_imgBall_sub_N m (B0.slip_imgBall_sub_B11_img m hm))
      exact Set.disjoint_left.mp (F.N_avoid m) hNm (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hring
      exact Set.disjoint_left.mp (swarmW14_outerRing_disj_G B0 l) hl (mem_iUnion.mpr ⟨i, u, rfl⟩)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hband
      exact Set.disjoint_left.mp (swarmW14_outerBand_disj_G B0 m) hm (mem_iUnion.mpr ⟨i, u, rfl⟩)
    · obtain ⟨⟨j, hji⟩, hj⟩ := mem_iUnion.mp hforF
      exact Set.disjoint_left.mp (A.off_diag j i hji) hj ⟨u, rfl⟩
  obtain ⟨ε_g, hεg_pos, hεg_le, hεg_av⟩ :=
    swarmW10_sphere_exists_thin_avoid (A.G i) isCompact_univ hZ_obs_cl hG_disj_obs
  obtain ⟨G_thin, hGt_core, hGt_ext, hGt_bij, hGt_rng⟩ :=
    swarmW07_thin_sphere (A.G i) (A.G_bij i) hεg_pos hεg_le
  have hGt_disj_obs : Disjoint (Set.range G_thin.framing) Z_obs := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u, v⟩, rfl⟩ hmem
    have hv_eq : G_thin.framing (u, v) = (A.G i).framing (u, ⟨ε_g • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hεg_pos.le]
        nlinarith [norm_le_one_of_closedD2 v]⟩) := by
      rw [← G_thin.extMap_eq u v, hGt_ext]
      exact (A.G i).extMap_eq u ⟨ε_g • v.1, _⟩
    rw [hv_eq] at hmem
    exact hεg_av u (mem_univ u) _ (by
      change ‖ε_g • v.1‖ ≤ ε_g; rw [norm_smul, Real.norm_of_nonneg hεg_pos.le]; nlinarith [norm_le_one_of_closedD2 v]) hmem
  -- 2. Strip+corner obstacles `E_obs` and double-point set `Z_dp` on `A.F i`:
  obtain ⟨N_obs, E_obs, hE_sub, hE_pw, hE_x0, hE_subHits, hE_cov⟩ :=
    swarmW14_stripCornerDiscs_on_disc B0 i
  let Z_dp : Set (Euc 2) := {x : Euc 2 | x ∈ OpenD2 ∧
    ((∃ y : ClosedD2, y.1 ≠ x ∧ (A.F i).core y = discCoreMap4D (A.F i) x) ∨
     (∃ j : ι, j ≠ i ∧ ∃ y : ClosedD2, (A.F j).core y = discCoreMap4D (A.F i) x))}
  have hZ_dp_fin : Z_dp.Finite := swarmW14_F_all_dp_finite i
  have hx_start_open : x_start.1 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    by_contra hge; push Not at hge
    have h1 : ‖x_start.1‖ = 1 := le_antisymm (norm_le_one_of_closedD2 x_start) hge
    have hbdy : (A.F i).core x_start ∈ Set.range (P.boundary i).map := by
      refine ⟨⟨(x_start, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩, ?_⟩
      exact ((A.F i).agrees_boundary _).symm
    exact Set.disjoint_left.mp S.D_sub_avoid_bdy
      (S.D_sub.range_core_subset ⟨y_D, rfl⟩) (hHit ▸ mem_iUnion.mpr ⟨i, hbdy⟩)
  have hx_start_not_Z : x_start.1 ∉ Z_dp := by
    rintro ⟨_, ⟨y, hyne, hyEq⟩ | ⟨j, hji, y, hyEq⟩⟩
    · have hEq' : (A.F i).core y = (A.F i).core x_start :=
        hyEq.trans ((A.F i).extMap_eq (x_start, ⟨0, mem_closedBall_self zero_le_one⟩))
      exact S.D_sub_avoid_F_dp y_D (i, x_start) (i, y) (fun h => hyne (congrArg (fun p : ι × ClosedD2 => p.2.1) h).symm)
        hEq'.symm hHit
    · have hEq' : (A.F j).core y = (A.F i).core x_start :=
        hyEq.trans ((A.F i).extMap_eq (x_start, ⟨0, mem_closedBall_self zero_le_one⟩))
      exact S.D_sub_avoid_F_dp y_D (i, x_start) (j, y) (fun h => hji (congrArg Prod.fst h).symm)
        hEq'.symm hHit
  have hx_start_not_E : ∀ r : Fin N_obs, x_start.1 ∉ (E_obs r).disc := fun r => by
    refine hE_subHits r x_start k ?_
    rw [← hHit, S.D_sub_core_eq y_D]
    exact ⟨lensInnerMap (B0.B11.ε_lens k) y_D.1,
      ⟨y_D.1, Metric.closedBall_subset_closedBall (by nlinarith [sq_pos_of_pos (B0.B11.hε_lens_pos k)]) y_D.2, rfl⟩, rfl⟩
  -- 3. Choose a tiny nonzero constant pushoff `g = normalShearSphere G_thin (const v)` via `09C_Part3`:
  let x₀ := B0.B11.CF.x₀ i
  let u₀ := B0.B11.CF.u₀ i
  have hx₀_int : ‖(x₀ : Euc 2)‖ < 1 := by
    by_contra hge; push Not at hge
    have h1 : ‖(x₀ : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 x₀) hge
    have hbdy : (A.F i).core x₀ ∈ Set.range (P.boundary i).map :=
      ⟨⟨(x₀, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩,
        ((A.F i).agrees_boundary _).symm⟩
    exact Set.disjoint_left.mp (A.G_disj_bdy i i)
      ((A.G i).range_core_subset ⟨u₀, rfl⟩) ((B0.B11.CF.diag_eq i) ▸ hbdy)
  have hx₀_not_Z : x₀.1 ∉ Z_dp := by
    rintro ⟨_, ⟨y, hyne, hyEq⟩ | ⟨j, hji, y, hyEq⟩⟩
    · have hEq' : (A.F i).core y = (A.F i).core x₀ :=
        hyEq.trans ((A.F i).extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩))
      exact A.no_triple (Sum.inl (i, x₀)) (Sum.inl (i, y)) (Sum.inr (i, u₀))
        (fun h => hyne (congrArg Subtype.val (Prod.mk.inj (Sum.inl_injective h)).2).symm)
        (by simp) (by simp) hEq'.symm (B0.B11.CF.diag_eq i)
    · have hEq' : (A.F j).core y = (A.F i).core x₀ :=
        hyEq.trans ((A.F i).extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩))
      exact A.no_triple (Sum.inl (i, x₀)) (Sum.inl (j, y)) (Sum.inr (i, u₀))
        (fun h => hji (Prod.mk.inj (Sum.inl_injective h)).1.symm)
        (by simp) (by simp) hEq'.symm (B0.B11.CF.diag_eq i)
  let Bad_x0 : Set (Euc 2) := (Z_dp ∪ ⋃ r : Fin N_obs, (E_obs r).disc) ∪ (if x_start = x₀ then ∅ else {x_start.1})
  have hBad_cl : IsClosed Bad_x0 := by
    have hE_cpt : ∀ r : Fin N_obs, IsCompact (E_obs r).disc := fun r =>
      (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
        ((E_obs r).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
    have h1 : IsClosed (Z_dp ∪ ⋃ r : Fin N_obs, (E_obs r).disc) :=
      hZ_dp_fin.isClosed.union (isClosed_iUnion_of_finite fun r => (hE_cpt r).isClosed)
    refine h1.union ?_
    split_ifs
    · exact isClosed_empty
    · exact isClosed_singleton
  have hx₀_not_Bad : x₀.1 ∉ Bad_x0 := by
    rintro ((hZ | hE) | hst)
    · exact hx₀_not_Z hZ
    · obtain ⟨r, hr⟩ := mem_iUnion.mp hE; exact hE_x0 r hr
    · split_ifs at hst with hEq
      · exact hst
      · exact hEq (Subtype.ext (Set.mem_singleton_iff.mp hst).symm)
  obtain ⟨δ_bad, hδ_bad_pos, hδ_bad_sub⟩ := Metric.isOpen_iff.mp hBad_cl.isOpen_compl x₀.1 hx₀_not_Bad
  obtain ⟨U_loc, hU_loc, hU_loc_inj⟩ := G_thin.locally_injective (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨ρ_loc, hρ_loc_pos, hρ_loc_sub⟩ := Metric.mem_nhds_iff.mp hU_loc
  let δ_prox := min δ_bad ρ_loc
  have hδ_prox_pos : 0 < δ_prox := lt_min hδ_bad_pos hρ_loc_pos
  have hGt_localCore : sphereLocalCoreMap4D G_thin u₀ = sphereLocalCoreMap4D (A.G i) u₀ := by
    funext w; change G_thin.extMap (_, 0) = (A.G i).extMap (_, 0); rw [hGt_ext, smul_zero]
  obtain ⟨ε_st, hεst_pos, hεst_le, hstab⟩ := swarmW09C_disc_constPushoff_stability_prox
    P.orient P.orient.chartSign_locallyConstant (A.F i) G_thin hGt_bij x₀ hx₀_int u₀
    (by rw [hGt_core]; exact B0.B11.CF.diag_eq i)
    (fun x u hEq => by
      rw [hGt_core] at hEq; exact A.diag_unique i x x₀ u u₀ hEq (B0.B11.CF.diag_eq i))
    (by rw [hGt_localCore]; exact A.FG_transv i i x₀ u₀ (B0.B11.CF.diag_eq i))
    hδ_prox_pos
  let t_v := min (ε_st / 2) (ρ_loc / 2)
  have ht_v_pos : 0 < t_v := lt_min (by positivity) (by positivity)
  let v_push : Euc 2 := mkEuc2 t_v 0
  have hv_norm : ‖v_push‖ = t_v := by
    have hsq : ‖v_push‖ ^ 2 = t_v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_push, mkEuc2, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg v_push]
  have hv_lt : ‖v_push‖ < ε_st := by rw [hv_norm]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hv_lt_loc : ‖v_push‖ < ρ_loc := by rw [hv_norm]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let g_push : CInfFramedSphere M K :=
    normalShearSphere G_thin (fun _ => v_push) contDiff_const (fun _ => by linarith [hv_lt, hεst_le]) hGt_bij
  obtain ⟨x_end, u_g, hx_end_int, hx_end_dist, hu_g_dist, hEq_end, hsgn_end, huniq_end⟩ :=
    hstab v_push hv_lt
  have hx_end_ne_start : x_start.1 ≠ x_end.1 := by
    intro hEq_st
    by_cases h0 : x_start = x₀
    · have hx_end_0 : x_end = x₀ := Subtype.ext (hEq_st.symm.trans (congrArg Subtype.val h0))
      have hG_eq : G_thin.framing (u_g, ⟨v_push, mem_closedBall_zero_iff.mpr (by linarith [hv_lt, hεst_le])⟩) =
          G_thin.framing (u₀, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [← G_thin.extMap_eq]
        have h1 : g_push.core u_g = G_thin.extMap (u_g.1, v_push) :=
          normalShearSphere_core G_thin (fun _ => v_push) contDiff_const (fun _ => by linarith [hv_lt, hεst_le]) hGt_bij u_g
        rw [← h1, ← hEq_end, hx_end_0]
        change (A.F i).core x₀ = G_thin.core u₀
        rw [hGt_core]; exact B0.B11.CF.diag_eq i
      have hmem1 : (u_g, (⟨v_push, mem_closedBall_zero_iff.mpr (by linarith [hv_lt, hεst_le])⟩ : ClosedD2)) ∈ U_loc :=
        hρ_loc_sub (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨lt_of_lt_of_le hu_g_dist (min_le_right _ _), by simpa [Subtype.dist_eq, dist_zero_right] using hv_lt_loc⟩)
      have hmem2 : (u₀, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ U_loc :=
        hρ_loc_sub (Metric.mem_ball_self hρ_loc_pos)
      have hpair := hU_loc_inj hmem1 hmem2 hG_eq
      have hv0 : v_push = 0 := congrArg (fun q : SphereS2 × ClosedD2 => q.2.1) hpair
      have : t_v = 0 := by simpa [v_push, mkEuc2] using congrArg (fun w : Euc 2 => w 0) hv0
      linarith
    · have hnotBad := hδ_bad_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hx_end_dist (min_le_left _ _)))
      exact hnotBad (Or.inr (by simp only [h0, ↓reduceIte]; exact Set.mem_singleton_iff.mpr hEq_st.symm))
  have hx_end_not_Z : x_end.1 ∉ Z_dp := fun hZ =>
    hδ_bad_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hx_end_dist (min_le_left _ _))) (Or.inl (Or.inl hZ))
  have hx_end_not_E : ∀ r : Fin N_obs, x_end.1 ∉ (E_obs r).disc := fun r hr =>
    hδ_bad_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hx_end_dist (min_le_left _ _)))
      (Or.inl (Or.inr (mem_iUnion.mpr ⟨r, hr⟩)))
  -- 4. Run `swarmW10_exists_pipeData_avoiding_discs` with compact `C_avoid := Z_obs ∩ Set.range (A.F i).framing`!
  let C_avoid : Set M := Z_obs ∩ Set.range (A.F i).framing
  have hC_cpt : IsCompact C_avoid :=
    (isCompact_range (A.F i).framing.continuous).inter_left hZ_obs_cl
  have hC_disj : Disjoint (discCoreMap4D (A.F i) '' (OpenD2 \ (Z_dp ∪ ⋃ r : Fin N_obs, (E_obs r).disc))) C_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hxO, hxNot⟩, rfl⟩ ⟨hZobs, _⟩
    let xC : ClosedD2 := ⟨x, Metric.ball_subset_closedBall hxO⟩
    have hxEq : discCoreMap4D (A.F i) x = (A.F i).core xC :=
      (A.F i).extMap_eq (xC, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hxEq] at hZobs
    rcases hZobs with (((hcol | hslip) | hring) | hband) | hforF
    · obtain ⟨r, hr⟩ := hE_cov xC (Or.inl hcol)
      exact hxNot (Or.inr (mem_iUnion.mpr ⟨r, hr⟩))
    · obtain ⟨r, hr⟩ := hE_cov xC (Or.inr hslip)
      exact hxNot (Or.inr (mem_iUnion.mpr ⟨r, hr⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hring
      exact Set.disjoint_left.mp (swarmW14_outerRing_disj_F B0 l) hl (mem_iUnion.mpr ⟨i, xC, rfl⟩)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hband
      exact Set.disjoint_left.mp (swarmW14_outerBand_disj_obs B0 m) hm (Or.inr (mem_iUnion.mpr ⟨i, xC, rfl⟩))
    · obtain ⟨⟨j, hji⟩, ⟨y, hyEq⟩⟩ := mem_iUnion.mp hforF
      exact hxNot (Or.inl ⟨hxO, Or.inr ⟨j, hji, y, hyEq.trans hxEq.symm⟩⟩)
  have hy_D_open : y_D.1 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    have := S.D_sub_hits_in_ball y_D (Or.inr (Or.inl (mem_iUnion.mpr ⟨i, x_start, hHit.symm⟩)))
    nlinarith [B0.B11.hε_lens_pos k]
  have hF_no_dp : ∀ x₁ ∈ OpenD2 \ Z_dp, ∀ x₂ : ClosedD2, (A.F i).core x₂ = discCoreMap4D (A.F i) x₁ → x₂.1 = x₁ := by
    intro x₁ ⟨hx1O, hx1Z⟩ x₂ hEq
    by_contra hne
    exact hx1Z ⟨hx1O, Or.inl ⟨x₂, hne, hEq⟩⟩
  have hgp_bij := normalShearSphere_bijective_fderiv G_thin (fun _ => v_push) contDiff_const
    (fun _ => by linarith [hv_lt, hεst_le]) hGt_bij
  have hgp_sub := normalShearSphere_range_subset G_thin (fun _ => v_push) contDiff_const
    (fun _ => by linarith [hv_lt, hεst_le]) hGt_bij
  obtain ⟨D_loc, g_m, T_loc, r_supp, r_out, K_arc, _, hTx0, hTρ_lt, hrsupp_lt, hTu0, _, hTη,
      hD_core, hD_rng, _, hD_out, _, hD_bij, _, hgm_core, hgm_rng, hgm_bij, _, hK_sub, hE_subO,
      _, _, _, _, _, _, hr_out_le, hT_sub_F, hT_disj_C, hT_planeA⟩ :=
    swarmW10_exists_pipeData_avoiding_discs P.orient (A.F i) (A.F_bij i) S.D_sub S.D_sub_bij g_push hgp_bij
      hx_start_open (mem_ball_zero_iff.mpr hx_end_int) hx_end_ne_start
      hZ_dp_fin Set.finite_empty hx_start_not_Z hx_end_not_Z (notMem_empty _) (notMem_empty _)
      E_obs hE_sub hE_pw (fun r => ⟨hx_start_not_E r, hx_end_not_E r⟩)
      hy_D_open
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHit)
      (S.D_sub_hitF_tr y_D i x_start hHit)
      u_g
      (by rw [discCoreMap4D_eq_core]; exact hEq_end.symm)
      (by rw [hsgn_end, hGt_localCore]; exact A.FG_transv i i x₀ u₀ (B0.B11.CF.diag_eq i))
      hF_no_dp hC_cpt hC_disj (by norm_num : (0 : ℝ) < 1 / 2) hρ_cap
  have hT_in_Fint : T_loc.pipeChart.imgBall ⊆ (A.F i).framing '' handleInterior := by
    intro y hy
    obtain ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ := hT_sub_F hy
    have huO : u ∈ OpenD2 := hE_subO (hK_sub hu)
    have hvO : v ∈ OpenD2 := Metric.ball_subset_ball (hr_out_le.trans ((min_le_right _ _).trans (by norm_num))) hv
    refine ⟨(⟨u, Metric.ball_subset_closedBall huO⟩, ⟨v, Metric.ball_subset_closedBall hvO⟩),
      ⟨huO, hvO⟩, ((A.F i).extMap_eq (⟨u, Metric.ball_subset_closedBall huO⟩, ⟨v, Metric.ball_subset_closedBall hvO⟩)).symm⟩
  have hT_in_F : T_loc.pipeChart.imgBall ⊆ Set.range (A.F i).framing :=
    hT_in_Fint.trans (Set.image_subset_range _ _)
  refine ⟨D_loc, g_m, T_loc, r_supp, hTx0, hTρ_lt, hrsupp_lt, hTη, hD_core, hD_rng, hD_out,
    hD_bij, hgm_bij, hT_in_Fint, hgm_rng.trans (hgp_sub.trans hGt_rng), ?_, hT_planeA, ?_⟩
  · rw [Set.disjoint_left]
    rintro y (hyT | hyG) hyObs
    · exact Set.disjoint_left.mp hT_disj_C (hT_sub_F hyT) ⟨hyObs, hT_in_F hyT⟩
    · exact Set.disjoint_left.mp hGt_disj_obs (hgp_sub (hgm_rng hyG)) hyObs
  · intro y hy_ne ⟨x, hxEq⟩
    obtain ⟨y', hy'_iff, hy'_eq⟩ := hgm_core y
    have hy'_ne : y' ≠ u_g := fun h => hy_ne (hTu0.symm ▸ hy'_iff.mp h)
    exact hy'_ne (huniq_end x y' (hxEq.trans hy'_eq)).2

set_option maxHeartbeats 1200000 in
/-- **Single Sub-Disc Clean Engine (`swarmW14_clean_single_subDisc`)**:
Eliminates ALL `A.F`-hits of `S.D_sub` while fixing `{1 - B0.B11.ε_lens k ^ 2 / 2 ≤ ‖p.1‖}`
verbatim, preserving full `bij_fderiv`, avoiding `stage3WhitneyObstacle`, `outerCollar`,
`slipChart`, and `swarmW14OuterRing`, with fine-scale control diameter
`p1aFineStage3Radius (stage4PieceRadius_A3 η_fill)`. -/
theorem swarmW14_clean_single_subDisc
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ)
    (S : SwarmW14SubDiscData B0 k) :
    ∃ D_clean : CInfFramedDisc S.b_sub,
      (∀ p : StandardHandle, 1 - B0.B11.ε_lens k ^ 2 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        D_clean.framing p = S.D_sub.framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_clean.extMap (handleToEuc4 p)) ∘ D_clean.extMap) (handleToEuc4 p))) ∧
      Disjoint (Set.range D_clean.core) (stage3WhitneyObstacle P A.F) ∧
      Disjoint (Set.range D_clean.framing)
        (⋃ m : B0.B11.F.D.κ, Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap) ∧
      Disjoint (Set.range D_clean.framing)
        (⋃ m : B0.B11.F.D.κ, (B0.slipChart m).chart.imgBall) ∧
      Disjoint (Set.range D_clean.framing)
        (⋃ m : B0.B11.F.D.κ, swarmW14OuterBand B0 m) ∧
      (∀ l : B0.B11.F.D.κ, l ≠ k → Disjoint (Set.range D_clean.framing) (swarmW14OuterRing B0 l)) ∧
      (∀ x : ClosedD2, ‖x.1‖ < 1 - B0.B11.ε_lens k ^ 2 / 2 →
        D_clean.core x ∉ swarmW14OuterRing B0 k) ∧
      (∀ x y : ClosedD2, x ≠ y → D_clean.core x = D_clean.core y →
        ‖x.1‖ < 1 - B0.B11.ε_lens k ^ 2 / 2 ∧ ‖y.1‖ < 1 - B0.B11.ε_lens k ^ 2 / 2) ∧
      HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
        (Set.range (B0.D₀ k).framing ∪ Set.range D_clean.framing) := by
  classical
  let ε := B0.B11.ε_lens k
  have hε0 : 0 < ε := B0.B11.hε_lens_pos k
  let R_sub : ℝ := 1 - ε ^ 2 / 2
  let Hits : Set (ClosedD2 × ι × ClosedD2) := {q | S.D_sub.core q.1 = (A.F q.2.1).core q.2.2}
  let : Fintype Hits := S.D_sub_hitF_fin.fintype
  let n := Fintype.card Hits
  let eH : Fin n ≃ Hits := (Fintype.equivFin Hits).symm
  let y_hit : Fin n → ClosedD2 := fun j => (eH j).1.1
  let i_hit : Fin n → ι := fun j => (eH j).1.2.1
  let x_hit : Fin n → ClosedD2 := fun j => (eH j).1.2.2
  have hHit_eq : ∀ j : Fin n, S.D_sub.core (y_hit j) = (A.F (i_hit j)).core (x_hit j) :=
    fun j => (eH j).2
  have hy_inj : Function.Injective y_hit := fun j₁ j₂ hEq => by
    by_contra hne
    have h12 : (eH j₁).1 ≠ (eH j₂).1 := fun h => hne (eH.injective (Subtype.ext h))
    have h2 : (i_hit j₁, x_hit j₁) ≠ (i_hit j₂, x_hit j₂) := fun h => h12 (Prod.ext hEq h)
    have hFeq : (A.F (i_hit j₁)).core (x_hit j₁) = (A.F (i_hit j₂)).core (x_hit j₂) := by
      rw [← hHit_eq j₁, ← hHit_eq j₂, hEq]
    exact S.D_sub_avoid_F_dp (y_hit j₁) (i_hit j₁, x_hit j₁) (i_hit j₂, x_hit j₂) h2 hFeq (hHit_eq j₁)
  have hy_lt_R : ∀ j : Fin n, ‖(y_hit j).1‖ < R_sub := fun j => by
    have := S.D_sub_hits_in_ball (y_hit j) (Or.inr (Or.inl (mem_iUnion.mpr ⟨i_hit j, x_hit j, (hHit_eq j).symm⟩)))
    dsimp only [R_sub]; nlinarith [sq_pos_of_pos hε0]
  -- Choose pairwise-disjoint ball caps `ρ_cap j > 0` inside `ball 0 R_sub`!
  have hρ_ex : ∀ j : Fin n, ∃ ρ : ℝ, 0 < ρ ∧ ρ < R_sub - ‖(y_hit j).1‖ ∧
      ∀ l : Fin n, l ≠ j → 3 * ρ < dist (y_hit j).1 (y_hit l).1 := fun j => by
    let S_oth : Finset (Fin n) := Finset.univ.filter (· ≠ j)
    have hsep_ex : ∃ d > 0, ∀ l ∈ S_oth, 3 * d < dist (y_hit j).1 (y_hit l).1 := by
      by_cases hne : S_oth.Nonempty
      · obtain ⟨l0, hl0, hmin⟩ := S_oth.exists_min_image (fun l => dist (y_hit j).1 (y_hit l).1) hne
        have hpos : 0 < dist (y_hit j).1 (y_hit l0).1 :=
          dist_pos.mpr fun h => (Finset.mem_filter.mp hl0).2 (hy_inj (Subtype.ext h.symm))
        exact ⟨dist (y_hit j).1 (y_hit l0).1 / 4, by positivity, fun l hl => by linarith [hmin l hl]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun l hl => by rw [hne] at hl; exact absurd hl (Finset.notMem_empty l)⟩
    obtain ⟨d, hd_pos, hd_spec⟩ := hsep_ex
    refine ⟨min ((R_sub - ‖(y_hit j).1‖) / 2) d, lt_min (by linarith [hy_lt_R j]) hd_pos,
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hy_lt_R j]),
      fun l hlj => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
        (hd_spec l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlj⟩))⟩
  choose ρ_cap hρ_pos hρ_R hρ_sep using hρ_ex
  have hdisj_cap : Pairwise fun j₁ j₂ : Fin n =>
      Disjoint (Metric.closedBall (y_hit j₁).1 (ρ_cap j₁)) (Metric.closedBall (y_hit j₂).1 (ρ_cap j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    have htri : dist (y_hit j₁).1 (y_hit j₂).1 ≤ dist (y_hit j₁).1 x + dist x (y_hit j₂).1 := dist_triangle _ _ _
    rw [dist_comm (y_hit j₁).1 x] at htri
    have hd1 : dist x (y_hit j₁).1 ≤ ρ_cap j₁ := Metric.mem_closedBall.mp h1
    have hd2 : dist x (y_hit j₂).1 ≤ ρ_cap j₂ := Metric.mem_closedBall.mp h2
    have hs1 := hρ_sep j₁ j₂ hne.symm
    have hs2 := hρ_sep j₂ j₁ hne
    rw [dist_comm] at hs2
    linarith [hρ_pos j₁, hρ_pos j₂]
  -- Build local pipe data independently for each `j : Fin n`, glue via `07B`, and run `07B` multi-tube!
  choose D_loc g_m T_loc r_supp hTx0 hTρ_lt hrsupp_lt hTη hD_core hD_rng hD_out hD_bij hgm_bij
      hT_in_F hgm_in_G hTG_disj hT_planeA hgm_ne using
    fun j : Fin n => swarmW14_single_hit_pipeData B0 k S (y_hit j) (i_hit j) (x_hit j) (hHit_eq j) (hρ_pos j)
  obtain ⟨D_all, T_all, hDall_core, hDall_rng, hDall_out, hDall_bij, hT_disj, hT_eq⟩ :=
    swarmW07_glue_disjoint_pipeData S.D_sub n (fun j => (y_hit j).1) ρ_cap hdisj_cap S.D_sub_bij
      D_loc g_m T_loc hTx0 (fun j => lt_trans (hTρ_lt j) (hrsupp_lt j)) hD_core hD_bij
      (fun j => ⟨r_supp j, hTρ_lt j, hrsupp_lt j, hD_out j⟩) hD_rng
  have hT_η : ∀ j : Fin n, (T_all j).η ≤ swarmW04CEtaTube := fun j => (hT_eq j).2.2.2.2.1 ▸ hTη j
  obtain ⟨D_seq, hDseq0, hDseq_fr, hDseq_bij, _, hDseq_rng, hDseq_out⟩ :=
    swarmW07_iterated_pipe_chain_of_disjoint D_all n g_m hDall_bij hgm_bij T_all hT_disj hT_η
  let D_clean : CInfFramedDisc S.b_sub := D_seq n
  have hR_out_balls : ∀ x : Euc 2, R_sub ≤ ‖x‖ → ∀ j : Fin n, ρ_cap j ≤ ‖x - (y_hit j).1‖ := fun x hx j => by
    have htri : ‖x‖ ≤ ‖x - (y_hit j).1‖ + ‖(y_hit j).1‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - (y_hit j).1) (y_hit j).1
    linarith [hρ_R j]
  have hT_ρ_lt_cap : ∀ j : Fin n, (T_all j).ρ₀ < ρ_cap j := fun j => by
    rw [(hT_eq j).2.1]; exact lt_trans (hTρ_lt j) (hrsupp_lt j)
  have hD_clean_collar : ∀ p : StandardHandle, R_sub ≤ ‖(p.1 : Euc 2)‖ →
      D_clean.framing p = S.D_sub.framing p := fun p hp => by
    have hge : ∀ j : Fin n, (T_all j).ρ₀ ≤ ‖(p.1 : Euc 2) - (T_all j).x₀‖ := fun j => by
      rw [(hT_eq j).1, hTx0 j]; exact (hT_ρ_lt_cap j).le.trans (hR_out_balls p.1.1 hp j)
    exact (hDseq_out p hge).trans (hDall_out p (hR_out_balls p.1.1 hp))
  have hD_clean_rng_sub : Set.range D_clean.framing ⊆
      Set.range S.D_sub.framing ∪ ⋃ j : Fin n, ((T_loc j).pipeChart.imgBall ∪ Set.range (g_m j).framing) := by
    intro y hy
    rcases hDseq_rng hy with h1 | h2
    · exact Or.inl (hDall_rng h1)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h2
      rw [(hT_eq j).2.2.2.2.2] at hj
      exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
  -- Core avoidance of `stage3WhitneyObstacle P A.F`:
  have hD_clean_avoid_bdy : Disjoint (Set.range D_clean.framing) (⋃ i : ι, Set.range (P.boundary i).map) := by
    rw [Set.disjoint_left]
    intro y hy hBdy
    obtain ⟨i_b, hi_b⟩ := mem_iUnion.mp hBdy
    rcases hD_clean_rng_sub hy with hDs | hTG
    · exact Set.disjoint_left.mp S.D_sub_avoid_bdy hDs (mem_iUnion.mpr ⟨i_b, hi_b⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hTG
      rcases hj with hT | hG
      · by_cases hEq : i_hit j = i_b
        · subst hEq; exact Set.disjoint_left.mp (A.F_int_disj_bdy (i_hit j)) (hT_in_F j hT) hi_b
        · exact Set.disjoint_left.mp (A.F_disj_bdy_ne (i_hit j) i_b hEq) (Set.image_subset_range _ _ (hT_in_F j hT)) hi_b
      · exact Set.disjoint_left.mp (A.G_disj_bdy (i_hit j) i_b) (hgm_in_G j hG) hi_b
  have hD_clean_avoid_obs : Disjoint (Set.range D_clean.core) (stage3WhitneyObstacle P A.F) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ((hK | hBdy) | hF)
    · exact Set.disjoint_left.mp D_clean.disjoint_K (D_clean.range_core_subset ⟨x, rfl⟩) hK
    · exact Set.disjoint_left.mp hD_clean_avoid_bdy (D_clean.range_core_subset ⟨x, rfl⟩) hBdy
    · obtain ⟨i, w, hEqF⟩ := mem_iUnion.mp hF
      have hcore_eq : D_clean.core x = (swarmW04CMultiTube T_all hT_disj hT_η).core x :=
        congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) hDseq_fr
      rw [hcore_eq] at hEqF
      by_cases hex : ∃ j : Fin n, ‖x.1 - (T_all j).x₀‖ ≤ (T_all j).ρ₀
      · obtain ⟨j, hj⟩ := hex
        by_cases hd : ‖x.1 - (T_all j).x₀‖ ≤ 1 / 2 * (T_all j).ρ₀
        · have hdual := swarmW04CMultiTube_framing_dual (T := T_all) (hdisj := hT_disj) (hη := hT_η)
            (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) j hd
          change (swarmW04CMultiTube T_all hT_disj hT_η).core x = _ at hdual
          rw [hdual] at hEqF
          have hflip0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext s; fin_cases s <;> simp [swarmW04CFlip]
          let yS : SphereS2 := ⟨swarmW04CSpherePt (T_all j) x.1, swarmW04C_spherePt_mem (T_all j) x.1⟩
          have hEqG : (g_m j).core yS = (A.F i).core w := by
            change (g_m j).framing (yS, ⟨0, mem_closedBall_self zero_le_one⟩) = (A.F i).core w
            rw [← (g_m j).extMap_eq yS ⟨0, mem_closedBall_self zero_le_one⟩]
            change (g_m j).extMap (yS.1, (0 : Euc 2)) = _
            rw [← hflip0]; exact hEqF.symm
          by_cases hii : i = i_hit j
          · subst hii
            have hy_ne : yS ≠ (T_loc j).u₀ := by
              intro hEqU
              have hu_eq : (T_all j).u₀ = (T_loc j).u₀ := (hT_eq j).2.2.1
              have h1 : sphereReflectTo (T_all j).u₀
                  (sphereS2HemisphereMinus ((2 * (T_all j).latR)⁻¹ • ((T_all j).ρ₀⁻¹ • (x.1 - (T_all j).x₀)))) =
                  ((T_all j).u₀ : Euc 3) := (congrArg Subtype.val hEqU).trans (congrArg Subtype.val hu_eq.symm)
              have h2 := congrArg (sphereReflectTo (T_all j).u₀) h1
              rw [sphereReflectTo_involutive, ← sphereReflectTo_northPole (T_all j).u₀, sphereReflectTo_involutive] at h2
              exact swarmW10_sphereS2HemisphereMinus_ne_northPole _ h2
            exact hgm_ne j yS hy_ne ⟨w, hEqG.symm⟩
          · exact Set.disjoint_left.mp (hTG_disj j) (Or.inr ((g_m j).range_core_subset ⟨yS, rfl⟩))
              (Or.inr (mem_iUnion.mpr ⟨⟨i, hii⟩, w, hEqG.symm⟩))
        · push Not at hd
          have htube := swarmW04CMultiTube_framing_tube (T := T_all) (hdisj := hT_disj) (hη := hT_η)
            (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) j hd.le hj
          change (swarmW04CMultiTube T_all hT_disj hT_η).core x = _ at htube
          rw [htube] at hEqF
          have hmem := swarmW04C_tube_handle_mem (T_all j) (q := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) hd.le hj
          have hpc : (T_all j).pipeChart = (T_loc j).pipeChart := (hT_eq j).2.2.2.2.2
          by_cases hii : i = i_hit j
          · subst hii
            have hA : (A.F (i_hit j)).core w ∈ (T_loc j).pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) :=
              hT_planeA j ⟨⟨w, rfl⟩, hpc ▸ ⟨_, hmem.1, hEqF.symm⟩⟩
            obtain ⟨a, ⟨haA, ha2⟩, hae⟩ := hA
            have hinj := (T_loc j).pipeChart.scaledEmbed_injOn (hpc ▸ (T_all j).pipe_scale.le) ha2 hmem.1
              (hae.trans (hpc ▸ hEqF))
            exact hmem.2 (hinj ▸ haA)
          · have hImg : (A.F i).core w ∈ (T_loc j).pipeChart.imgBall := by
              rw [hEqF, hpc]
              exact (T_loc j).pipeChart.scaledEmbed_subset_imgBall (hpc ▸ (T_all j).pipe_scale.le) ⟨_, hmem.1, rfl⟩
            exact Set.disjoint_left.mp (hTG_disj j) (Or.inl hImg)
              (Or.inr (mem_iUnion.mpr ⟨⟨i, hii⟩, w, rfl⟩))
      · push Not at hex
        have hout := swarmW04CMultiTube_framing_outside (T := T_all) (hdisj := hT_disj) (hη := hT_η)
          (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) (fun l => (hex l).le)
        change (swarmW04CMultiTube T_all hT_disj hT_η).core x = D_all.core x at hout
        rw [hout, hDall_core] at hEqF
        let j0 : Fin n := eH.symm ⟨(x, i, w), hEqF.symm⟩
        have hx_eq : (T_all j0).x₀ = x.1 := by
          rw [(hT_eq j0).1, hTx0 j0]
          change (eH (eH.symm ⟨(x, i, w), hEqF.symm⟩)).1.1.1 = x.1
          rw [eH.apply_symm_apply]
        have hlt := hex j0
        rw [hx_eq, sub_self, norm_zero] at hlt
        linarith [(T_all j0).ρ₀_pos]
  -- Control diameter via `swarmW14_fineStage3_star_union`!
  have hCD : HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
      (Set.range (B0.D₀ k).framing ∪ Set.range D_clean.framing) := by
    let S_0 : Set M := (B0.B11.F.W k).Ψ_W '' Metric.thickening (B0.B11.F.W k).r_W parabLens4D
    have hS0_small : HasControlDiameter r (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)) S_0 :=
      (B0.B11.F.W k).small
    let J_set : Set ι := Set.range i_hit
    refine swarmW14_fineStage3_star_union A hS0_small (I := J_set) (fun i hi => by
      obtain ⟨j, rfl⟩ := hi
      exact ⟨S.D_sub.core (y_hit j),
        (hHit_eq j).symm ▸ (A.F (i_hit j)).range_core_subset ⟨x_hit j, rfl⟩,
        B0.D₀_range_sub_W k (S.D_sub_range_sub_D0 (S.D_sub.range_core_subset ⟨y_hit j, rfl⟩))⟩) ?_
    rintro y (hD0 | hDc)
    · exact Or.inl (B0.D₀_range_sub_W k hD0)
    · rcases hD_clean_rng_sub hDc with hDs | hTG
      · exact Or.inl (B0.D₀_range_sub_W k (S.D_sub_range_sub_D0 hDs))
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hTG
        refine Or.inr (mem_iUnion₂.mpr ⟨i_hit j, ⟨j, rfl⟩, ?_⟩)
        rcases hj with hT | hG
        · exact Or.inl (Set.image_subset_range _ _ (hT_in_F j hT))
        · exact Or.inr (hgm_in_G j hG)
  -- Helper: `D_clean.core x ∈ swarmW14OuterRing B0 k` is impossible for `‖x.1‖ < R_sub`!
  have hD_clean_inner_disj_ownRing : ∀ x : ClosedD2, ‖x.1‖ < R_sub →
      D_clean.core x ∉ swarmW14OuterRing B0 k := fun x hx hring => by
    have hcore_eq : D_clean.core x = (swarmW04CMultiTube T_all hT_disj hT_η).core x :=
      congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) hDseq_fr
    rw [hcore_eq] at hring
    by_cases hex : ∃ j : Fin n, ‖x.1 - (T_all j).x₀‖ ≤ (T_all j).ρ₀
    · obtain ⟨j, hj⟩ := hex
      by_cases hd : ‖x.1 - (T_all j).x₀‖ ≤ 1 / 2 * (T_all j).ρ₀
      · have hdual := swarmW04CMultiTube_framing_dual (T := T_all) (hdisj := hT_disj) (hη := hT_η)
          (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) j hd
        change (swarmW04CMultiTube T_all hT_disj hT_η).core x = _ at hdual
        rw [hdual] at hring
        have hmemG := swarmW04C_dual_mem_range (T_all j) (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact Set.disjoint_left.mp (hTG_disj j) (Or.inr hmemG)
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hring⟩))))
      · push Not at hd
        have htube := swarmW04CMultiTube_framing_tube (T := T_all) (hdisj := hT_disj) (hη := hT_η)
          (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) j hd.le hj
        change (swarmW04CMultiTube T_all hT_disj hT_η).core x = _ at htube
        rw [htube] at hring
        have hmem := swarmW04C_tube_handle_mem (T_all j) (q := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) hd.le hj
        have hpc : (T_all j).pipeChart = (T_loc j).pipeChart := (hT_eq j).2.2.2.2.2
        have hImg : (T_all j).pipeChart.scaledEmbed (modelFramedTube4D (T_all j).η
            (euc2ProdToEuc4 ((T_all j).ρ₀⁻¹ • (x.1 - (T_all j).x₀), (0 : Euc 2)))) ∈ (T_loc j).pipeChart.imgBall := by
          rw [hpc]; exact (T_loc j).pipeChart.scaledEmbed_subset_imgBall (hpc ▸ (T_all j).pipe_scale.le) ⟨_, hmem.1, rfl⟩
        exact Set.disjoint_left.mp (hTG_disj j) (Or.inl hImg)
          (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hring⟩))))
    · push Not at hex
      have hout := swarmW04CMultiTube_framing_outside (T := T_all) (hdisj := hT_disj) (hη := hT_η)
        (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩)) (fun l => (hex l).le)
      change (swarmW04CMultiTube T_all hT_disj hT_η).core x = D_all.core x at hout
      rw [hout, hDall_core] at hring
      exact S.D_sub_core_inner_disj_own_outerRing x hx hring
  refine ⟨D_clean, hD_clean_collar, hDseq_bij n le_rfl, hD_clean_avoid_obs, ?_, ?_, ?_, ?_,
    hD_clean_inner_disj_ownRing, ?_, hCD⟩
  · rw [Set.disjoint_left]
    intro y hy hcol
    rcases hD_clean_rng_sub hy with hDs | hTG
    · exact Set.disjoint_left.mp S.D_sub_range_disj_outerCollar hDs hcol
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hTG
      exact Set.disjoint_left.mp (hTG_disj j) hj (Or.inl (Or.inl (Or.inl (Or.inl hcol))))
  · rw [Set.disjoint_left]
    intro y hy hslip
    rcases hD_clean_rng_sub hy with hDs | hTG
    · exact Set.disjoint_left.mp S.D_sub_range_disj_slipChart hDs hslip
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hTG
      exact Set.disjoint_left.mp (hTG_disj j) hj (Or.inl (Or.inl (Or.inl (Or.inr hslip))))
  · rw [Set.disjoint_left]
    intro y hy hband
    rcases hD_clean_rng_sub hy with hDs | hTG
    · exact Set.disjoint_left.mp S.D_sub_range_disj_outerBand hDs hband
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hTG
      exact Set.disjoint_left.mp (hTG_disj j) hj (Or.inl (Or.inr hband))
  · intro l hlk
    rw [Set.disjoint_left]
    intro y hy hring
    rcases hD_clean_rng_sub hy with hDs | hTG
    · exact Set.disjoint_left.mp (S.D_sub_range_disj_foreign_outerRing l hlk) hDs hring
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hTG
      exact Set.disjoint_left.mp (hTG_disj j) hj (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hring⟩))))
  · -- Every self-dp `(x, y)` of `D_clean` lies strictly inside `ball 0 R_sub`!
    intro x y hne hEq
    have hlt_one : ∀ a b : ClosedD2, a ≠ b → D_clean.core a = D_clean.core b → ‖a.1‖ < R_sub := by
      intro a b hab hEq_ab
      by_contra hge; push Not at hge
      have ha_sub : D_clean.core a = S.D_sub.core a :=
        hD_clean_collar (a, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      have ha_ring : S.D_sub.core a ∈ swarmW14OuterRing B0 k := by
        rw [S.D_sub_core_D0 a]
        refine ⟨⟨S.ψ a.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (S.ψ_mem_ball38 a.1))⟩, ?_, rfl⟩
        intro hmem
        change swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) (S.ψ a.1) ∈ _ at hmem
        rw [S.ψ_coreParam_eq a.1 (by linarith [norm_le_one_of_closedD2 a, sq_pos_of_pos hε0])] at hmem
        obtain ⟨w, hw, hwEq⟩ := hmem
        have hε_lt := B0.B11.hε_lens_lt k
        have hεsq : ε ^ 2 < 1 / 64 := by nlinarith
        have ha0 : a.1 0 ^ 2 < 1 + ε ^ 2 := by
          have h0 : |a.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 0).trans (norm_le_one_of_closedD2 a)
          rw [← sq_abs (a.1 0)]; nlinarith [abs_nonneg (a.1 0), sq_pos_of_pos hε0]
        have hw0 : w 0 ^ 2 < 1 + ε ^ 2 := by
          have h0 : |w 0| < 1 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0)
            (lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (by dsimp only [R_sub]; linarith [sq_pos_of_pos hε0]))
          rw [← sq_abs (w 0)]; nlinarith [abs_nonneg (w 0), sq_pos_of_pos hε0]
        have hpa : ((1 - ε) * a.1 0) ^ 2 < 1 := by
          have h0 : |a.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le a.1 0).trans (norm_le_one_of_closedD2 a)
          have h1 : (1 - ε) * |a.1 0| < 1 := by nlinarith [abs_nonneg (a.1 0), hε0, hε_lt]
          have h2 : 0 ≤ (1 - ε) * |a.1 0| := mul_nonneg (by linarith) (abs_nonneg _)
          rw [← sq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith
        have hpw : ((1 - ε) * w 0) ^ 2 < 1 := by
          have h0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans
            (le_of_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (by linarith [sq_pos_of_pos hε0])))
          have h1 : (1 - ε) * |w 0| < 1 := by nlinarith [abs_nonneg (w 0), hε0, hε_lt]
          have h2 : 0 ≤ (1 - ε) * |w 0| := mul_nonneg (by linarith) (abs_nonneg _)
          rw [← sq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]; nlinarith
        have h1 := congrArg (lensInnerMapInv ε) hwEq
        rw [lensInnerMapInv_lensInnerMap hε0 (by linarith) hw0 hpw,
          lensInnerMapInv_lensInnerMap hε0 (by linarith) ha0 hpa] at h1
        have hlt : ‖a.1‖ < R_sub := h1 ▸ mem_ball_zero_iff.mp hw
        linarith
      by_cases hb_lt : ‖b.1‖ < R_sub
      · exact hD_clean_inner_disj_ownRing b hb_lt (hEq_ab ▸ ha_sub ▸ ha_ring)
      · push Not at hb_lt
        have hb_sub : D_clean.core b = S.D_sub.core b :=
          hD_clean_collar (b, ⟨0, mem_closedBall_self zero_le_one⟩) hb_lt
        have hSub_eq : S.D_sub.core a = S.D_sub.core b := ha_sub.symm.trans (hEq_ab.trans hb_sub)
        have hlt := S.D_sub_hits_in_ball a (Or.inl ⟨b, hab.symm, hSub_eq⟩)
        dsimp only [R_sub] at hge; nlinarith [sq_pos_of_pos hε0]
    exact ⟨hlt_one x y hne hEq, hlt_one y x hne.symm hEq.symm⟩

end SingleSubDiscClean

end Poincare4DModern.Core
