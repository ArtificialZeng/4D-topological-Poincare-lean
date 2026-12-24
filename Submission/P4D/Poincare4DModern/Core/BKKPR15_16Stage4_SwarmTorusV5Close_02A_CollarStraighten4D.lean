import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Geom_02D_OutwardCapB4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #63 — Frontier #3 `v5_canon` Closer — Module 02A: Polynomial Radial Reparameterization & Collar Sign Dichotomy
(`BKKPR15_16Stage4_SwarmTorusV5Close_02A_CollarStraighten4D`)

Pure `C^∞` Euclidean collar toolkit for eliminating the missing `capA_matches_model_collar`
field in `P1APreparedStage3Output_v5`:
1. **`v5c_exists_poly_rad_reparam_2d`** & **`v5c_smoothCap_radReparam`**: Globally `C^∞` polynomial
   radial diffeomorphism of `ClosedD2` fixing `S¹` pointwise and expanding `{r₁ ≤ ‖u‖ ≤ 1}` onto
   `{1/2 ≤ ‖u‖ ≤ 1}`, lifting to ANY `SmoothCap4D b` while preserving `Set.range framing` & `core`.
2. **`v5c_fderiv_eq_id_on_tangent`** & **`v5c_collar_pullback_dichotomy`**: On connected
   `v5cAttachingEuc4 = S¹ × D²`, any smooth local pullback `H : Euc4 → Euc4` equal to `id` with
   bijective `fderiv` on `S¹ × D²` satisfies `DH(τ, η) = (τ, η)` on `T(S¹ × D²)` and has continuous
   nowhere-zero radial derivative `a(u, w) = ⟨u, (DH(u, 0)).1⟩`, yielding the exact outward (`a < 0`)
   vs inward (`a > 0`) sign dichotomy!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5Close

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

lemma euc4FstCLM_euc2ProdToEuc4 (p : Euc 2 × Euc 2) :
    euc4FstCLM (euc2ProdToEuc4 p) = p.1 := by
  simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma euc4SndCLM_euc2ProdToEuc4 (p : Euc 2 × Euc 2) :
    euc4SndCLM (euc2ProdToEuc4 p) = p.2 := by
  simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma euc4_norm_sq_eq_fst_snd (z : Euc4) :
    ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
  ring

/-! ## Section 1: Globally `C^∞` Polynomial Radial Reparameterization of `ClosedD2` -/

section PolyRadReparam

/-- Polynomial radial scaling factor `P(m, N, t) = m + (1 - m) * ∑_{k=0}^N (1 - t)^k`,
satisfying `t * P(m, N, t) = 1 - (1 - t) * (m + (1 - m) * (1 - t)^N)`. -/
def v5cRadPoly (m : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  m + (1 - m) * ∑ k ∈ Finset.range (N + 1), (1 - t) ^ k

lemma v5cRadPoly_mul (m : ℝ) (N : ℕ) (t : ℝ) :
    t * v5cRadPoly m N t = 1 - (1 - t) * (m + (1 - m) * (1 - t) ^ N) := by
  unfold v5cRadPoly
  have hgeom : (1 - (1 - t)) * ∑ k ∈ Finset.range (N + 1), (1 - t) ^ k = 1 - (1 - t) ^ (N + 1) := by
    have h := geom_sum_mul_neg (1 - t) (N + 1)
    linarith
  have ht : 1 - (1 - t) = t := by ring
  rw [ht] at hgeom
  calc t * (m + (1 - m) * ∑ k ∈ Finset.range (N + 1), (1 - t) ^ k)
      = m * t + (1 - m) * (t * ∑ k ∈ Finset.range (N + 1), (1 - t) ^ k) := by ring
    _ = m * t + (1 - m) * (1 - (1 - t) ^ (N + 1)) := by rw [hgeom]
    _ = 1 - (1 - t) * (m + (1 - m) * (1 - t) ^ N) := by rw [pow_succ]; ring

lemma v5cRadPoly_one (m : ℝ) (N : ℕ) : v5cRadPoly m N 1 = 1 := by
  unfold v5cRadPoly
  rw [sub_self, Finset.sum_range_succ']
  simp

lemma v5cRadPoly_pos {m : ℝ} (_hm0 : 0 < m) (hm1 : m ≤ 1) (N : ℕ) {t : ℝ} (ht : t ≤ 1) :
    m ≤ v5cRadPoly m N t := by
  unfold v5cRadPoly
  have hsum : 0 ≤ ∑ k ∈ Finset.range (N + 1), (1 - t) ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg (by linarith) k
  nlinarith

lemma contDiff_v5cRadPoly (m : ℝ) (N : ℕ) : ContDiff ℝ ∞ (v5cRadPoly m N) := by
  unfold v5cRadPoly
  exact contDiff_const.add (contDiff_const.mul
    (ContDiff.sum fun k _ => (contDiff_const.sub contDiff_id).pow k))

/-- Smooth radial diffeomorphism `Euc 2 → Euc 2` expanding `{r₁ ≤ ‖u‖ ≤ 1}` onto `{1/2 ≤ ‖u‖ ≤ 1}`
on `ClosedD2`, fixing `S¹` pointwise. -/
def v5cRadMap2D (m : ℝ) (N : ℕ) (u : Euc 2) : Euc 2 :=
  Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)) • u

lemma v5cRadMap2D_norm_sq {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (N : ℕ) {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    ‖v5cRadMap2D m N u‖ ^ 2 = 1 - (1 - ‖u‖ ^ 2) * (m + (1 - m) * (1 - ‖u‖ ^ 2) ^ N) := by
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hp : 0 ≤ v5cRadPoly m N (‖u‖ ^ 2) := (hm0.le).trans (v5cRadPoly_pos hm0 hm1 N hu2)
  unfold v5cRadMap2D
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hp, mul_comm]
  exact v5cRadPoly_mul m N (‖u‖ ^ 2)

lemma v5cRadMap2D_on_sphere (m : ℝ) (N : ℕ) {u : Euc 2} (hu : ‖u‖ = 1) :
    v5cRadMap2D m N u = u := by
  unfold v5cRadMap2D
  rw [hu, one_pow, v5cRadPoly_one, Real.sqrt_one, one_smul]

lemma contDiffOn_v5cRadMap2D {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (N : ℕ) :
    ∃ r_dom : ℝ, 1 < r_dom ∧ ContDiffOn ℝ ∞ (v5cRadMap2D m N) (Metric.ball (0 : Euc 2) r_dom) := by
  have hcont : Continuous (fun u : Euc 2 => v5cRadPoly m N (‖u‖ ^ 2)) :=
    (contDiff_v5cRadPoly m N).continuous.comp (continuous_norm.pow 2)
  have hpos_cl : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, 0 < v5cRadPoly m N (‖u‖ ^ 2) := fun u hu => by
    rw [mem_closedBall_zero_iff] at hu
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    exact lt_of_lt_of_le hm0 (v5cRadPoly_pos hm0 hm1 N hu2)
  obtain ⟨r_dom, hr1, hrsub⟩ : ∃ r_dom : ℝ, 1 < r_dom ∧
      Metric.ball (0 : Euc 2) r_dom ⊆ {u : Euc 2 | 0 < v5cRadPoly m N (‖u‖ ^ 2)} := by
    by_cases hne : ({u : Euc 2 | v5cRadPoly m N (‖u‖ ^ 2) ≤ 0} ∩ Metric.closedBall (0 : Euc 2) 2).Nonempty
    · have hcpt : IsCompact ({u : Euc 2 | v5cRadPoly m N (‖u‖ ^ 2) ≤ 0} ∩ Metric.closedBall (0 : Euc 2) 2) :=
        (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset
          ((isClosed_le hcont continuous_const).inter Metric.isClosed_closedBall) inter_subset_right
      obtain ⟨um, hum, hmin⟩ := hcpt.exists_isMinOn hne continuous_norm.continuousOn
      have hgt1 : 1 < ‖um‖ := by
        by_contra hle
        exact not_lt.mpr hum.1 (hpos_cl um (mem_closedBall_zero_iff.mpr (not_lt.mp hle)))
      refine ⟨(1 + ‖um‖) / 2, by linarith, fun u hu => ?_⟩
      rw [mem_ball_zero_iff] at hu
      by_contra hle
      have hle' : v5cRadPoly m N (‖u‖ ^ 2) ≤ 0 := not_lt.mp hle
      have hu2 : u ∈ Metric.closedBall (0 : Euc 2) 2 := by
        rw [mem_closedBall_zero_iff]
        have hum2 : ‖um‖ ≤ 2 := mem_closedBall_zero_iff.mp hum.2
        linarith
      have hmin_le : ‖um‖ ≤ ‖u‖ := hmin ⟨hle', hu2⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨3 / 2, by norm_num, fun u hu => ?_⟩
      by_contra hle
      have hle' : v5cRadPoly m N (‖u‖ ^ 2) ≤ 0 := not_lt.mp hle
      have hu2 : u ∈ Metric.closedBall (0 : Euc 2) 2 := by
        rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hu]
      have : u ∈ ({u : Euc 2 | v5cRadPoly m N (‖u‖ ^ 2) ≤ 0} ∩ Metric.closedBall (0 : Euc 2) 2) := ⟨hle', hu2⟩
      rw [hne] at this; exact this
  refine ⟨r_dom, hr1, ?_⟩
  have hnsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc 2 => ‖u‖ ^ 2) = fun u => @inner ℝ (Euc 2) _ u u := funext fun u =>
      (real_inner_self_eq_norm_sq u).symm
    rw [hEq]; exact contDiff_id.inner ℝ contDiff_id
  have hP : ContDiff ℝ ∞ (fun u : Euc 2 => v5cRadPoly m N (‖u‖ ^ 2)) :=
    (contDiff_v5cRadPoly m N).comp hnsq
  intro u hu
  have hpos : v5cRadPoly m N (‖u‖ ^ 2) ≠ 0 := (hrsub hu).ne'
  have hsq : ContDiffAt ℝ ∞ (fun x : Euc 2 => Real.sqrt (v5cRadPoly m N (‖x‖ ^ 2))) u :=
    (Real.contDiffAt_sqrt hpos).comp u hP.contDiffAt
  exact (hsq.smul contDiffAt_id).contDiffWithinAt

private lemma v5cRadPoly_mul_hasDerivAt (m : ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - (1 - t) * (m + (1 - m) * (1 - t) ^ N))
      (m + ((N : ℝ) + 1) * (1 - m) * (1 - x) ^ N) x := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ N) ((N : ℝ) * (1 - x) ^ (N - 1) * (-1)) x :=
    h1.fun_pow N
  have h3 : HasDerivAt (fun t : ℝ => m + (1 - m) * (1 - t) ^ N)
      ((1 - m) * ((N : ℝ) * (1 - x) ^ (N - 1) * (-1))) x :=
    ((hasDerivAt_const x m).fun_add (h2.const_mul (1 - m))).congr_deriv (by ring)
  have h4 := (hasDerivAt_const x (1 : ℝ)).fun_sub (h1.fun_mul h3)
  refine h4.congr_deriv ?_
  cases N with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]; ring

lemma v5cRadMap2D_bijective_fderiv {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (N : ℕ)
    {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (v5cRadMap2D m N) u) := by
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hP_pos : 0 < v5cRadPoly m N (‖u‖ ^ 2) := lt_of_lt_of_le hm0 (v5cRadPoly_pos hm0 hm1 N hu2)
  have hnsq_fd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have hEq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x => @inner ℝ (Euc 2) _ x x := funext fun x =>
      (real_inner_self_eq_norm_sq x).symm
    rw [hEq]
    refine ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [real_inner_comm u v]; ring
  have hP_deriv : HasDerivAt (v5cRadPoly m N) (deriv (v5cRadPoly m N) (‖u‖ ^ 2)) (‖u‖ ^ 2) :=
    ((contDiff_v5cRadPoly m N).differentiable (by simp) _).hasDerivAt
  have hS_deriv : HasDerivAt (fun t : ℝ => t * v5cRadPoly m N t)
      (m + ((N : ℝ) + 1) * (1 - m) * (1 - ‖u‖ ^ 2) ^ N) (‖u‖ ^ 2) := by
    have hEq : (fun t : ℝ => t * v5cRadPoly m N t) = fun t => 1 - (1 - t) * (m + (1 - m) * (1 - t) ^ N) :=
      funext (v5cRadPoly_mul m N)
    rw [hEq]
    exact v5cRadPoly_mul_hasDerivAt m N (‖u‖ ^ 2)
  have hS_prod := (hasDerivAt_id (‖u‖ ^ 2)).fun_mul hP_deriv
  have hS_eq : v5cRadPoly m N (‖u‖ ^ 2) + ‖u‖ ^ 2 * deriv (v5cRadPoly m N) (‖u‖ ^ 2) =
      m + ((N : ℝ) + 1) * (1 - m) * (1 - ‖u‖ ^ 2) ^ N := by
    have := hS_prod.unique hS_deriv; simpa using this
  have hsqrt_deriv : HasDerivAt (fun t : ℝ => Real.sqrt (v5cRadPoly m N t))
      (deriv (v5cRadPoly m N) (‖u‖ ^ 2) / (2 * Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)))) (‖u‖ ^ 2) := by
    have h := (Real.hasDerivAt_sqrt hP_pos.ne').comp (‖u‖ ^ 2) hP_deriv
    refine h.congr_deriv ?_; ring
  have hsc_fd := hsqrt_deriv.comp_hasFDerivAt u hnsq_fd
  have hmap_fd : HasFDerivAt (v5cRadMap2D m N)
      (Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc 2) +
        ((deriv (v5cRadPoly m N) (‖u‖ ^ 2) / (2 * Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)))) •
          ((2 : ℝ) • innerSL ℝ u)).smulRight u) u := by
    have hsm : HasFDerivAt (fun x : Euc 2 => Real.sqrt (v5cRadPoly m N (‖x‖ ^ 2)) • x)
        (Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)) • ContinuousLinearMap.id ℝ (Euc 2) +
          ((deriv (v5cRadPoly m N) (‖u‖ ^ 2) / (2 * Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)))) •
            ((2 : ℝ) • innerSL ℝ u)).smulRight u) u :=
      hsc_fd.fun_smul (hasFDerivAt_id u)
    exact hsm
  have hinj : Function.Injective (fderiv ℝ (v5cRadMap2D m N) u) := by
    rw [hmap_fd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have hv' : ((deriv (v5cRadPoly m N) (‖u‖ ^ 2) / (2 * Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)))) *
        (2 * inner ℝ u v)) • u + Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)) • v = 0 := by
      rw [add_comm]
      simpa [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] using hv
    have hsq_pos : 0 < Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)) := Real.sqrt_pos.mpr hP_pos
    have hinn := congrArg (fun x : Euc 2 => inner ℝ u x) hv'
    rw [inner_zero_right, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinn
    have hcoeff : ((deriv (v5cRadPoly m N) (‖u‖ ^ 2) / (2 * Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)))) *
        (2 * inner ℝ u v)) * ‖u‖ ^ 2 + Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2)) * inner ℝ u v =
        ((v5cRadPoly m N (‖u‖ ^ 2) + ‖u‖ ^ 2 * deriv (v5cRadPoly m N) (‖u‖ ^ 2)) /
          Real.sqrt (v5cRadPoly m N (‖u‖ ^ 2))) * inner ℝ u v := by
      field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hP_pos.le]; ring
    rw [hcoeff, hS_eq] at hinn
    have hnum_pos : 0 < m + ((N : ℝ) + 1) * (1 - m) * (1 - ‖u‖ ^ 2) ^ N := by
      have : 0 ≤ ((N : ℝ) + 1) * (1 - m) * (1 - ‖u‖ ^ 2) ^ N :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) N)
      linarith
    have huv0 : inner ℝ u v = 0 := (mul_eq_zero.mp hinn).resolve_left (div_pos hnum_pos hsq_pos).ne'
    rw [huv0, mul_zero, mul_zero, zero_smul, zero_add] at hv'
    exact smul_eq_zero.mp hv' |>.resolve_left hsq_pos.ne'
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma v5cRadMap2D_injOn {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (N : ℕ) :
    Set.InjOn (v5cRadMap2D m N) (Metric.closedBall (0 : Euc 2) 1) := by
  intro u₁ hu₁ u₂ hu₂ hEq
  rw [mem_closedBall_zero_iff] at hu₁ hu₂
  have hS_strict : StrictMonoOn (fun t : ℝ => 1 - (1 - t) * (m + (1 - m) * (1 - t) ^ N)) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun t ht => ?_
    · exact (continuous_const.sub ((continuous_const.sub continuous_id).mul
        (continuous_const.add (continuous_const.mul ((continuous_const.sub continuous_id).pow N))))).continuousOn
    · rw [interior_Icc] at ht
      rw [(v5cRadPoly_mul_hasDerivAt m N t).deriv]
      have : 0 ≤ ((N : ℝ) + 1) * (1 - m) * (1 - t) ^ N :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith [ht.2]) N)
      linarith
  have hnsq : ‖v5cRadMap2D m N u₁‖ ^ 2 = ‖v5cRadMap2D m N u₂‖ ^ 2 := by rw [hEq]
  rw [v5cRadMap2D_norm_sq hm0 hm1 N hu₁, v5cRadMap2D_norm_sq hm0 hm1 N hu₂] at hnsq
  have hu1_mem : ‖u₁‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [norm_nonneg u₁]⟩
  have hu2_mem : ‖u₂‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [norm_nonneg u₂]⟩
  have hsq_eq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := hS_strict.injOn hu1_mem hu2_mem hnsq
  have hP_pos : 0 < Real.sqrt (v5cRadPoly m N (‖u₁‖ ^ 2)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le hm0 (v5cRadPoly_pos hm0 hm1 N hu1_mem.2))
  unfold v5cRadMap2D at hEq
  rw [← hsq_eq] at hEq
  exact smul_right_injective (Euc 2) hP_pos.ne' hEq

/-- For ANY `r₁ ∈ (0, 1)`, produces `(m, N)` so `v5cRadMap2D m N` maps `{1/2 ≤ ‖u‖ ≤ 1}` into
`{r₁ ≤ ‖u‖ ≤ 1}` and `{‖u‖ < 1}` into `{‖u‖ < 1}`, fixing `S¹` pointwise! -/
theorem v5c_exists_poly_rad_reparam_2d {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) :
    ∃ (m : ℝ) (N : ℕ), 0 < m ∧ m ≤ 1 ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → ‖v5cRadMap2D m N u‖ ≤ 1) ∧
      (∀ u : Euc 2, ‖u‖ < 1 → ‖v5cRadMap2D m N u‖ < 1) ∧
      (∀ u : Euc 2, 1 / 2 ≤ ‖u‖ → ‖u‖ ≤ 1 → r₁ ≤ ‖v5cRadMap2D m N u‖) := by
  let δ : ℝ := 1 - r₁ ^ 2
  have hδ0 : 0 < δ := by dsimp [δ]; nlinarith
  let m : ℝ := min (1 / 2) (δ / 2)
  have hm0 : 0 < m := lt_min (by norm_num) (half_pos hδ0)
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hm_le : m ≤ δ / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hδ0) (by norm_num : (3 / 4 : ℝ) < 1)
  refine ⟨m, N, hm0, hm1, ?_, ?_, ?_⟩
  · intro u hu
    have hsq := v5cRadMap2D_norm_sq hm0 hm1 N hu
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hnonneg : 0 ≤ (1 - ‖u‖ ^ 2) * (m + (1 - m) * (1 - ‖u‖ ^ 2) ^ N) :=
      mul_nonneg (by linarith) (add_nonneg hm0.le (mul_nonneg (by linarith) (pow_nonneg (by linarith) N)))
    nlinarith [norm_nonneg (v5cRadMap2D m N u)]
  · intro u hu
    have hsq := v5cRadMap2D_norm_sq hm0 hm1 N hu.le
    have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    have hpos : 0 < (1 - ‖u‖ ^ 2) * (m + (1 - m) * (1 - ‖u‖ ^ 2) ^ N) :=
      mul_pos (by linarith) (by
        have : 0 ≤ (1 - m) * (1 - ‖u‖ ^ 2) ^ N := mul_nonneg (by linarith) (pow_nonneg (by linarith) N)
        linarith)
    nlinarith [norm_nonneg (v5cRadMap2D m N u)]
  · intro u hu_lo hu_hi
    have hsq := v5cRadMap2D_norm_sq hm0 hm1 N hu_hi
    have h1u : 1 - ‖u‖ ^ 2 ≤ 3 / 4 := by nlinarith [norm_nonneg u]
    have h1u0 : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hpow : (1 - ‖u‖ ^ 2) ^ N ≤ (3 / 4 : ℝ) ^ N := pow_le_pow_left₀ h1u0 h1u N
    have hprod : (1 - ‖u‖ ^ 2) * (m + (1 - m) * (1 - ‖u‖ ^ 2) ^ N) ≤ δ := by
      have h1 : m + (1 - m) * (1 - ‖u‖ ^ 2) ^ N ≤ δ / 2 + δ / 2 := by
        have : (1 - m) * (1 - ‖u‖ ^ 2) ^ N ≤ 1 * (3 / 4 : ℝ) ^ N := by
          nlinarith [pow_nonneg h1u0 N]
        linarith
      nlinarith
    have hge : r₁ ^ 2 ≤ ‖v5cRadMap2D m N u‖ ^ 2 := by dsimp [δ] at hprod; linarith
    nlinarith [norm_nonneg (v5cRadMap2D m N u)]

/-- Reparameterize ANY `SmoothCap4D b` radially so that `{1/2 ≤ ‖p.1‖ ≤ 1}` maps into
`{r₁ ≤ ‖p.1‖ ≤ 1}` while preserving `Set.range C.disc.framing` and `Set.range C.disc.core`! -/
theorem v5c_smoothCap_radReparam
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) :
    ∃ C_rep : SmoothCap4D b,
      (∀ p : StandardHandle, ∃ u' : ClosedD2,
        C_rep.disc.framing p = C.disc.framing (u', p.2) ∧
        ((p.1 : Euc 2) ∈ OpenD2 → (u' : Euc 2) ∈ OpenD2) ∧
        (1 / 2 ≤ ‖(p.1 : Euc 2)‖ → r₁ ≤ ‖(u' : Euc 2)‖)) ∧
      Set.range C_rep.disc.framing ⊆ Set.range C.disc.framing ∧
      Set.range C_rep.disc.core ⊆ Set.range C.disc.core := by
  obtain ⟨m, N, hm0, hm1, hle1, hlt1, hge⟩ := v5c_exists_poly_rad_reparam_2d hr₁0 hr₁1
  obtain ⟨r_dom, hr1, hcd_on⟩ := contDiffOn_v5cRadMap2D hm0 hm1 N
  let R₁ : ℝ := 1 + (r_dom - 1) / 3
  let R₂ : ℝ := 1 + 2 * (r_dom - 1) / 3
  have hR1 : 1 < R₁ := by dsimp [R₁]; linarith
  have hR12 : R₁ < R₂ := by dsimp [R₁, R₂]; linarith
  have hR2_lt : R₂ < r_dom := by dsimp [R₂]; linarith
  have hR1_pos : 0 < R₁ := by linarith
  have hR2_pos : 0 < R₂ := by linarith
  let repExt : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (v5cRadMap2D m N (SwarmV5Geom.v5geomClamp2D R₁ R₂ (euc4FstCLM z)), euc4SndCLM z)
  have hrep_cd : ContDiff ℝ ∞ repExt := by
    have hcl := SwarmV5Geom.contDiff_v5geomClamp2D (R₁ := R₁) hR2_pos
    have hcomp : ContDiff ℝ ∞ (fun u : Euc 2 => v5cRadMap2D m N (SwarmV5Geom.v5geomClamp2D R₁ R₂ u)) := by
      rw [contDiff_iff_contDiffAt]
      intro u
      have hmem : SwarmV5Geom.v5geomClamp2D R₁ R₂ u ∈ Metric.ball (0 : Euc 2) r_dom := by
        rw [mem_ball_zero_iff]
        exact (SwarmV5Geom.norm_v5geomClamp2D_le hR1_pos hR12 u).trans_lt hR2_lt
      exact (hcd_on.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).comp u hcl.contDiffAt
    exact contDiff_euc2ProdToEuc4.comp ((hcomp.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hrep_handle (p : StandardHandle) :
      repExt (handleToEuc4 p) = handleToEuc4
        (⟨v5cRadMap2D m N p.1.1, mem_closedBall_zero_iff.mpr (hle1 p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2) := by
    have hcl : SwarmV5Geom.v5geomClamp2D R₁ R₂ p.1.1 = p.1.1 :=
      SwarmV5Geom.v5geomClamp2D_eq_self hR1_pos hR12 ((mem_closedBall_zero_iff.mp p.1.2).trans hR1.le)
    simp [repExt, handleToEuc4, euc4FstCLM_euc2ProdToEuc4, euc4SndCLM_euc2ProdToEuc4, hcl]
  have hrep_bij (p : StandardHandle) : Function.Bijective (fderiv ℝ repExt (handleToEuc4 p)) := by
    have hp1 : euc4FstCLM (handleToEuc4 p) = p.1.1 := euc4FstCLM_euc2ProdToEuc4 (p.1.1, p.2.1)
    have hnear : repExt =ᶠ[𝓝 (handleToEuc4 p)]
        fun z => euc2ProdToEuc4 (v5cRadMap2D m N (euc4FstCLM z), euc4SndCLM z) := by
      have hp_lt : ‖euc4FstCLM (handleToEuc4 p)‖ < R₁ := by
        rw [hp1]; linarith [mem_closedBall_zero_iff.mp p.1.2]
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hp_lt] with z hz
      simp [repExt, SwarmV5Geom.v5geomClamp2D_eq_self hR1_pos hR12 hz.le]
    rw [hnear.fderiv_eq]
    have hd1 : HasFDerivAt (fun z : Euc4 => v5cRadMap2D m N (euc4FstCLM z))
        ((fderiv ℝ (v5cRadMap2D m N) p.1.1).comp euc4FstCLM) (handleToEuc4 p) := by
      have hmem : p.1.1 ∈ Metric.ball (0 : Euc 2) r_dom :=
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp p.1.2).trans_lt hr1)
      have hfd : HasFDerivAt (v5cRadMap2D m N) (fderiv ℝ (v5cRadMap2D m N) (euc4FstCLM (handleToEuc4 p)))
          (euc4FstCLM (handleToEuc4 p)) := by
        rw [hp1]
        exact ((hcd_on.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hc := hfd.comp (handleToEuc4 p) euc4FstCLM.hasFDerivAt
      rw [hp1] at hc
      exact hc
    have hfd_prod : HasFDerivAt (fun z : Euc4 => euc2ProdToEuc4 (v5cRadMap2D m N (euc4FstCLM z), euc4SndCLM z))
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ (v5cRadMap2D m N) p.1.1).comp euc4FstCLM).prod euc4SndCLM))
        (handleToEuc4 p) :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp (handleToEuc4 p) (hd1.prodMk euc4SndCLM.hasFDerivAt)
    rw [hfd_prod.fderiv]
    have hbij2 := v5cRadMap2D_bijective_fderiv hm0 hm1 N (mem_closedBall_zero_iff.mp p.1.2)
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp (((fderiv ℝ (v5cRadMap2D m N) p.1.1).comp euc4FstCLM).prod euc4SndCLM)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : fderiv ℝ (v5cRadMap2D m N) p.1.1 (euc4FstCLM v) = 0 := by
        have h := congrArg euc4FstCLM hv
        rw [map_zero] at h
        change euc4FstCLM (euc2ProdToEuc4 ((fderiv ℝ (v5cRadMap2D m N) p.1.1) (euc4FstCLM v), euc4SndCLM v)) = 0 at h
        rwa [euc4FstCLM_euc2ProdToEuc4] at h
      have h2 : euc4SndCLM v = 0 := by
        have h := congrArg euc4SndCLM hv
        rw [map_zero] at h
        change euc4SndCLM (euc2ProdToEuc4 ((fderiv ℝ (v5cRadMap2D m N) p.1.1) (euc4FstCLM v), euc4SndCLM v)) = 0 at h
        rwa [euc4SndCLM_euc2ProdToEuc4] at h
      have h10 : euc4FstCLM v = 0 := hbij2.1 (by rw [h1, map_zero])
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v]
      change euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = 0
      rw [h10, h2]; ext i; fin_cases i <;> rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let extOut : Euc4 → M := fun z => C.disc.extMap (repExt z)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extOut :=
    C.disc.contMDiff_extMap.comp hrep_cd.contMDiff
  have hbij_out (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extOut (handleToEuc4 p)) ∘ extOut) (handleToEuc4 p)) := by
    let q : StandardHandle :=
      (⟨v5cRadMap2D m N p.1.1, mem_closedBall_zero_iff.mpr (hle1 p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩, p.2)
    have hq_eq : repExt (handleToEuc4 p) = handleToEuc4 q := hrep_handle p
    have hdC : DifferentiableAt ℝ (chartAt Euc4 (extOut (handleToEuc4 p)) ∘ C.disc.extMap) (repExt (handleToEuc4 p)) := by
      have hch := (contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
        (mem_chart_source Euc4 (extOut (handleToEuc4 p)))).comp (repExt (handleToEuc4 p))
          C.disc.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hch).differentiableAt (by simp)
    have hcomp := fderiv_comp (handleToEuc4 p) hdC (hrep_cd.differentiable (by simp) _)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (extOut (handleToEuc4 p)) ∘ C.disc.extMap) ∘ repExt) (handleToEuc4 p))
    rw [hcomp, ContinuousLinearMap.coe_comp]
    have hCbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (extOut (handleToEuc4 p)) ∘ C.disc.extMap) (repExt (handleToEuc4 p))) := by
      dsimp only [extOut]; rw [hq_eq]; exact C.bij_fderiv q
    exact hCbij.comp (hrep_bij p)
  let C_rep : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => extOut (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            change C.disc.extMap (repExt (handleToEuc4 p.1)) = b.map p
            rw [hrep_handle p.1]
            have hu1 : v5cRadMap2D m N p.1.1.1 = p.1.1.1 := v5cRadMap2D_on_sphere m N (mem_sphere_zero_iff_norm.mp p.2)
            have hq : (⟨v5cRadMap2D m N p.1.1.1,
                mem_closedBall_zero_iff.mpr (hle1 p.1.1.1 (mem_closedBall_zero_iff.mp p.1.1.2))⟩, p.1.2) = p.1 :=
              Prod.ext (Subtype.ext hu1) rfl
            rw [hq, C.disc.extMap_eq p.1, C.disc.agrees_boundary p]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            change C.disc.extMap (repExt (handleToEuc4 p)) ∈ K_obs at hK
            rw [hrep_handle p, C.disc.extMap_eq] at hK
            exact Set.disjoint_left.mp C.disc.disjoint_K ⟨_, rfl⟩ hK
          locally_injective := locally_injective_of_bij_fderiv_disc hext_sm hbij_out
          extMap := extOut
          contMDiff_extMap := hext_sm
          extMap_eq := fun _ => rfl }
      bij_fderiv := hbij_out
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hpOpen, rfl⟩ hb
        change C.disc.extMap (repExt (handleToEuc4 p)) ∈ Set.range b.map at hb
        rw [hrep_handle p, C.disc.extMap_eq] at hb
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨(⟨v5cRadMap2D m N p.1.1, _⟩, p.2), mem_ball_zero_iff.mpr (hlt1 p.1.1 (mem_ball_zero_iff.mp hpOpen)), rfl⟩ hb }
  refine ⟨C_rep, fun p => ?_, ?_, ?_⟩
  · refine ⟨⟨v5cRadMap2D m N p.1.1, mem_closedBall_zero_iff.mpr (hle1 p.1.1 (mem_closedBall_zero_iff.mp p.1.2))⟩,
      ?_, fun ho => mem_ball_zero_iff.mpr (hlt1 p.1.1 (mem_ball_zero_iff.mp ho)),
      fun hge' => hge p.1.1 hge' (mem_closedBall_zero_iff.mp p.1.2)⟩
    change C.disc.extMap (repExt (handleToEuc4 p)) = _
    rw [hrep_handle p, C.disc.extMap_eq]
  · rintro _ ⟨p, rfl⟩
    change C.disc.extMap (repExt (handleToEuc4 p)) ∈ Set.range C.disc.framing
    rw [hrep_handle p, C.disc.extMap_eq]; exact ⟨_, rfl⟩
  · rintro _ ⟨u, rfl⟩
    change C.disc.extMap (repExt (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩))) ∈ Set.range C.disc.core
    rw [hrep_handle (u, ⟨0, mem_closedBall_self zero_le_one⟩), C.disc.extMap_eq]; exact ⟨_, rfl⟩

end PolyRadReparam

/-! ## Section 2: `S¹ × D²` Collar Pullback Radial Sign Dichotomy -/

section CollarSignDichotomy

/-- Compact attaching boundary `handleToEuc4 '' attachingRegion = S¹ × D²` in `Euc4`. -/
def v5cAttachingEuc4 : Set Euc4 :=
  {z : Euc4 | ‖euc4FstCLM z‖ = 1 ∧ ‖euc4SndCLM z‖ ≤ 1}

lemma v5cAttachingEuc4_isCompact : IsCompact v5cAttachingEuc4 := by
  have hcl : IsClosed v5cAttachingEuc4 :=
    (isClosed_eq euc4FstCLM.continuous.norm continuous_const).inter
      (isClosed_le euc4SndCLM.continuous.norm continuous_const)
  refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq := euc4_norm_sq_eq_fst_snd z
  nlinarith [norm_nonneg z, norm_nonneg (euc4SndCLM z), hz.1, hz.2]

private lemma isConnected_sphere_euc2 : IsConnected (Metric.sphere (0 : Euc 2) 1) := by
  let c : ℝ → Euc 2 := fun θ => WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  have hc_cont : Continuous c :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hc_img : c '' Set.univ = Metric.sphere (0 : Euc 2) 1 := by
    ext u; constructor
    · rintro ⟨θ, _, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖c θ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [c, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (c θ)]
    · intro hu
      rw [mem_sphere_zero_iff_norm] at hu
      have hsq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
        simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
      have hu0_lo : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1)]
      have hu0_hi : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
      let θ : ℝ := if 0 ≤ u 1 then Real.arccos (u 0) else -Real.arccos (u 0)
      refine ⟨θ, mem_univ _, ?_⟩
      have hcos : Real.cos θ = u 0 := by
        dsimp only [θ]; split_ifs
        · exact Real.cos_arccos hu0_lo hu0_hi
        · rw [Real.cos_neg]; exact Real.cos_arccos hu0_lo hu0_hi
      have hsin_arccos : Real.sin (Real.arccos (u 0)) = Real.sqrt (1 - (u 0) ^ 2) :=
        Real.sin_arccos (u 0)
      have hsin : Real.sin θ = u 1 := by
        dsimp only [θ]; split_ifs with h1
        · rw [hsin_arccos, show 1 - (u 0) ^ 2 = (u 1) ^ 2 by linarith, Real.sqrt_sq h1]
        · rw [Real.sin_neg, hsin_arccos, show 1 - (u 0) ^ 2 = (u 1) ^ 2 by linarith,
            Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp h1), neg_neg]
      ext i; fin_cases i
      · exact hcos
      · exact hsin
  rw [← hc_img]
  exact isConnected_univ.image c hc_cont.continuousOn

lemma v5cAttachingEuc4_isConnected : IsConnected v5cAttachingEuc4 := by
  have hEq : v5cAttachingEuc4 = euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
    ext z; constructor
    · intro hz
      refine ⟨(euc4FstCLM z, euc4SndCLM z), ⟨mem_sphere_zero_iff_norm.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      exact ⟨by rw [euc4FstCLM_euc2ProdToEuc4]; exact mem_sphere_zero_iff_norm.mp hu,
             by rw [euc4SndCLM_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hw⟩
  rw [hEq]
  have hd2 : IsConnected (Metric.closedBall (0 : Euc 2) 1) :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, (convex_closedBall (0 : Euc 2) 1).isPreconnected⟩
  exact (isConnected_sphere_euc2.prod hd2).image euc2ProdToEuc4 contDiff_euc2ProdToEuc4.continuous.continuousOn

/-- Any `H : Euc4 → Euc4` smooth on an open neighborhood `W ⊇ v5cAttachingEuc4` with `H = id` on
`v5cAttachingEuc4` satisfies `DH(z)(τ, η) = (τ, η)` for every tangent vector `(τ, η)` to `S¹ × D²`. -/
lemma v5c_fderiv_eq_id_on_tangent {W : Set Euc4} {H : Euc4 → Euc4}
    (hW_open : IsOpen W) (hAtt_sub : v5cAttachingEuc4 ⊆ W)
    (hH_cd : ContDiffOn ℝ ∞ H W) (hH_id : ∀ z ∈ v5cAttachingEuc4, H z = z)
    {z : Euc4} (hz : z ∈ v5cAttachingEuc4)
    {τ η : Euc 2} (hτ : inner ℝ (euc4FstCLM z) τ = 0) :
    fderiv ℝ H z (euc2ProdToEuc4 (τ, η)) = euc2ProdToEuc4 (τ, η) := by
  have hStrict : ∀ (u w : Euc 2), ‖u‖ = 1 → ‖w‖ < 1 → ∀ (τ' η' : Euc 2), inner ℝ u τ' = 0 →
      fderiv ℝ H (euc2ProdToEuc4 (u, w)) (euc2ProdToEuc4 (τ', η')) = euc2ProdToEuc4 (τ', η') := by
    intro u w hu hw τ' η' hτ'
    let sc : ℝ → ℝ := fun t => (Real.sqrt (1 + t ^ 2 * ‖τ'‖ ^ 2))⁻¹
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (sc t • (u + t • τ'), w + t • η')
    have hsc0 : sc 0 = 1 := by simp [sc]
    have hγ0 : γ 0 = euc2ProdToEuc4 (u, w) := by
      dsimp only [γ]; rw [hsc0, zero_smul, zero_smul, add_zero, add_zero, one_smul]
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ v5cAttachingEuc4 := by
      have hw_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖w + t • η'‖ < 1 :=
        ((continuous_const.add (continuous_id.smul continuous_const)).norm.isOpen_preimage _ isOpen_Iio).mem_nhds
          (by simpa using hw)
      filter_upwards [hw_ev] with t ht
      refine ⟨?_, ?_⟩
      · dsimp only [γ]; rw [euc4FstCLM_euc2ProdToEuc4]
        have hpos : 0 < 1 + t ^ 2 * ‖τ'‖ ^ 2 := by positivity
        have hnsq : ‖u + t • τ'‖ ^ 2 = 1 + t ^ 2 * ‖τ'‖ ^ 2 := by
          rw [norm_add_sq_real, hu, one_pow, real_inner_smul_right, hτ', mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hn : ‖u + t • τ'‖ = Real.sqrt (1 + t ^ 2 * ‖τ'‖ ^ 2) := by
          rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
        dsimp only [sc]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hn,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
      · dsimp only [γ]; rw [euc4SndCLM_euc2ProdToEuc4]; exact ht.le
    have hγ_deriv : HasDerivAt γ (euc2ProdToEuc4 (τ', η')) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * ‖τ'‖ ^ 2) 0 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖τ'‖ ^ 2))).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 + t ^ 2 * ‖τ'‖ ^ 2)) 0 0 := by
        have hsq := (Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) + (0 : ℝ) ^ 2 * ‖τ'‖ ^ 2 ≠ 0)).comp (0 : ℝ) h1
        refine hsq.congr_deriv ?_; simp
      have hsc_d : HasDerivAt sc 0 0 := by
        have hi := h2.inv (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖τ'‖ ^ 2) ≠ 0)
        refine hi.congr_deriv ?_; simp
      have hlin1 : HasDerivAt (fun t : ℝ => u + t • τ') τ' 0 :=
        ((hasDerivAt_const (0 : ℝ) u).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const τ')).congr_deriv (by simp)
      have hfst : HasDerivAt (fun t : ℝ => sc t • (u + t • τ')) τ' 0 := by
        have hsm := hsc_d.fun_smul hlin1
        refine hsm.congr_deriv ?_
        rw [hsc0, zero_smul, one_smul, add_zero]
      have hsnd : HasDerivAt (fun t : ℝ => w + t • η') η' 0 :=
        ((hasDerivAt_const (0 : ℝ) w).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const η')).congr_deriv (by simp)
      have hcomp := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hfst.prodMk hsnd)
      exact hcomp
    have hmem_att : euc2ProdToEuc4 (u, w) ∈ v5cAttachingEuc4 :=
      ⟨by rw [euc4FstCLM_euc2ProdToEuc4]; exact hu, by rw [euc4SndCLM_euc2ProdToEuc4]; exact hw.le⟩
    have hH_fd : HasFDerivAt H (fderiv ℝ H (euc2ProdToEuc4 (u, w))) (euc2ProdToEuc4 (u, w)) :=
      ((hH_cd.contDiffAt (hW_open.mem_nhds (hAtt_sub hmem_att))).differentiableAt (by simp)).hasFDerivAt
    have hcomp_d : HasDerivAt (H ∘ γ) (fderiv ℝ H (euc2ProdToEuc4 (u, w)) (euc2ProdToEuc4 (τ', η'))) 0 := by
      rw [← hγ0] at hH_fd ⊢
      exact hH_fd.comp_hasDerivAt 0 hγ_deriv
    have hev : (H ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ := hγ_mem.mono fun t ht => hH_id (γ t) ht
    exact (hcomp_d.congr_of_eventuallyEq hev.symm).unique hγ_deriv
  let u := euc4FstCLM z
  let w := euc4SndCLM z
  let seq : ℕ → Euc4 := fun n => euc2ProdToEuc4 (u, (1 - 1 / ((n : ℝ) + 2)) • w)
  have hseq_tend : Tendsto seq atTop (𝓝 z) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa using tendsto_const_nhds.sub hinv
    have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • w) atTop (𝓝 w) := by
      simpa [one_smul] using h1.smul (tendsto_const_nhds (x := w))
    have h3 := (contDiff_euc2ProdToEuc4.continuous.continuousAt (x := (u, w))).tendsto.comp
      ((tendsto_const_nhds (x := u)).prodMk_nhds h2)
    have hz_eq : euc2ProdToEuc4 (u, w) = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rwa [hz_eq] at h3
  have hfd_cont : ContinuousAt (fun x : Euc4 => fderiv ℝ H x (euc2ProdToEuc4 (τ, η))) z := by
    have hcd_z := hH_cd.contDiffAt (hW_open.mem_nhds (hAtt_sub hz))
    exact (hcd_z.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hconst : ∀ n : ℕ, fderiv ℝ H (seq n) (euc2ProdToEuc4 (τ, η)) = euc2ProdToEuc4 (τ, η) := fun n => by
    refine hStrict u ((1 - 1 / ((n : ℝ) + 2)) • w) hz.1 ?_ τ η hτ
    have hfac0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hfac1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      linarith
    rw [norm_smul, Real.norm_of_nonneg hfac0]
    nlinarith [hz.2, norm_nonneg w]
  have hconst_tend : Tendsto ((fun x : Euc4 => fderiv ℝ H x (euc2ProdToEuc4 (τ, η))) ∘ seq) atTop
      (𝓝 (euc2ProdToEuc4 (τ, η))) :=
    (tendsto_const_nhds (x := euc2ProdToEuc4 (τ, η))).congr fun n => (hconst n).symm
  exact tendsto_nhds_unique (hfd_cont.tendsto.comp hseq_tend) hconst_tend

/-- **Radial Sign Dichotomy on `S¹ × D²` (`v5c_collar_pullback_dichotomy`)**:
For any `H : Euc4 → Euc4` `C^∞` on open `W ⊇ v5cAttachingEuc4` with `H = id` and bijective `fderiv`
on `v5cAttachingEuc4`, the radial derivative `a(z) = ⟨z.1, (DH(z)(z.1, 0)).1⟩` is either strictly
negative everywhere on `v5cAttachingEuc4` (already outward!) or strictly positive everywhere
(inward, ready for `log(1 - r)` collar straightening!). -/
theorem v5c_collar_pullback_dichotomy {W : Set Euc4} {H : Euc4 → Euc4}
    (hW_open : IsOpen W) (hAtt_sub : v5cAttachingEuc4 ⊆ W)
    (hH_cd : ContDiffOn ℝ ∞ H W) (hH_id : ∀ z ∈ v5cAttachingEuc4, H z = z)
    (hH_bij : ∀ z ∈ v5cAttachingEuc4, Function.Bijective (fderiv ℝ H z)) :
    (∀ z ∈ v5cAttachingEuc4,
      inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0)))) < 0) ∨
    (∀ z ∈ v5cAttachingEuc4,
      0 < inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0))))) := by
  let a : Euc4 → ℝ := fun z =>
    inner ℝ (euc4FstCLM z) (euc4FstCLM (fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0))))
  have ha_ne : ∀ z ∈ v5cAttachingEuc4, a z ≠ 0 := by
    intro z hz ha0
    let v : Euc4 := fderiv ℝ H z (euc2ProdToEuc4 (euc4FstCLM z, 0))
    have hv_tan : inner ℝ (euc4FstCLM z) (euc4FstCLM v) = 0 := ha0
    have hv_fix : fderiv ℝ H z v = v := by
      have h1 := v5c_fderiv_eq_id_on_tangent hW_open hAtt_sub hH_cd hH_id hz
        (τ := euc4FstCLM v) (η := euc4SndCLM v) hv_tan
      rwa [show euc2ProdToEuc4 (euc4FstCLM v, euc4SndCLM v) = v from euc2ProdToEuc4_euc4ToEuc2Prod v] at h1
    have hveq : v = euc2ProdToEuc4 (euc4FstCLM z, 0) := (hH_bij z hz).1 hv_fix
    have h1 := congrArg (fun x => inner ℝ (euc4FstCLM z) (euc4FstCLM x)) hveq
    rw [euc4FstCLM_euc2ProdToEuc4, hv_tan, real_inner_self_eq_norm_sq, hz.1] at h1
    norm_num at h1
  have ha_cont : ContinuousOn a v5cAttachingEuc4 := by
    intro z hz
    have hfd_c : ContinuousAt (fderiv ℝ H) z :=
      (hH_cd.contDiffAt (hW_open.mem_nhds (hAtt_sub hz))).continuousAt_fderiv (by simp)
    have hvec_c : ContinuousAt (fun x : Euc4 => euc2ProdToEuc4 (euc4FstCLM x, (0 : Euc 2))) z :=
      (contDiff_euc2ProdToEuc4.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)).continuousAt
    exact (euc4FstCLM.continuous.continuousAt.inner
      (euc4FstCLM.continuous.continuousAt.comp (hfd_c.clm_apply hvec_c))).continuousWithinAt
  have himg_conn : IsPreconnected (a '' v5cAttachingEuc4) :=
    v5cAttachingEuc4_isConnected.isPreconnected.image a ha_cont
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨z₁, hz₁, hge⟩, ⟨z₂, hz₂, hle⟩⟩ := hnot
  have hpos : 0 < a z₁ := lt_of_le_of_ne hge (ha_ne z₁ hz₁).symm
  have hneg : a z₂ < 0 := lt_of_le_of_ne hle (ha_ne z₂ hz₂)
  have h0_mem : (0 : ℝ) ∈ a '' v5cAttachingEuc4 :=
    himg_conn.ordConnected.out ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, rfl⟩ ⟨hneg.le, hpos.le⟩
  rcases h0_mem with ⟨z₀, hz₀, h0⟩
  exact ha_ne z₀ hz₀ h0

end CollarSignDichotomy

#print axioms v5c_smoothCap_radReparam
#print axioms v5c_collar_pullback_dichotomy

end SwarmV5Close

end Poincare4DModern.Core
