import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_WhitneyFamily5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_FingerIsotopyBase5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Module 3f: Locally Finite Clean Bump-Shift Isotopy Off Whitney Disc Double Points

Given an `InductiveWhitneyFamily_A7 CS T δ_W C_W` (whose discs `W m` are already interior-disjoint
from `F`, pairwise transverse to `T`, and have all `W m₁ ∩ W m₂` disjoint from `T`), eliminates
all triple points `x ∈ dp(W m) ∩ T_all` by ONE locally finite, pairwise-disjoint smooth ambient
isotopy `F_clean : GlobalIsotopy M` supported inside tiny neighborhoods of `Bad = ⋃ m, dp(W m) ∩ T_all`:

1. `bumpShiftAmbientIsotopy_A7`: smooth 4D product bump-shift ambient isotopy supported in
   `closedBall 0 (R / 2)` equal to exact constant translation `z ↦ z + (0, 0, ε, 0)` on
   `closedBall 0 (R / 6)`.
2. `exists_single_dp_clean_isotopy_A7`: in `(T j).extMap`'s own local framing chart around a single
   triple point `x = (T j).core u_x ∈ dp(W m) ∩ T j`, lifts `bumpShiftAmbientIsotopy_A7` so that
   `Ψ_x (T j)` shifts off `x` (hence avoids ALL `dp(W m)` inside `U_x`) while remaining transverse
   to every local branch of `W m` inside `U_x`.
3. `exists_clean_isotopy_off_whitney_dp_A7`: pastes all `F_x` (`x ∈ Bad`) in ONE call to
   `exists_paste_disjoint_isotopies_A7` → `F_clean : GlobalIsotopy M` with `r`-displacement `≤ 1`,
   identically `id` on an open neighborhood of `F_all ∪ G_all`, such that `T_clean j := (T j).compDiffeo (F_clean.homeo 1)`
   meets every `W m` ONLY transversely at finitely many interior points `p ∈ parabLensInt2D` avoiding
   `dp(W m)`, all other `W m'`, and `G_all`!
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval
open Set Metric Filter Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Smooth 4D Product Bump-Shift Ambient Isotopy -/

section BumpShiftIsotopy

private lemma smoothTransition_deriv_bound_A7 :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
  have hcd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont : Continuous (fun x : ℝ => |deriv Real.smoothTransition x|) :=
    (hcd.continuous_deriv (by simp)).abs
  obtain ⟨B, hB⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun x => ?_⟩
  by_cases hx0 : x < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx0] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · by_cases hx1 : 1 < x
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hx1] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact le_trans zero_le_one (le_max_left _ _)
    · push Not at hx0 hx1
      have h1 := hB x ⟨hx0, hx1⟩
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_right _ _)

private def bumpShiftCut (R x : ℝ) : ℝ :=
  Real.smoothTransition (2 - 32 * x ^ 2 / R ^ 2)

private def bumpShiftAmp (R a b c : ℝ) : ℝ :=
  Real.smoothTransition (2 - 32 * (a ^ 2 + b ^ 2 + c ^ 2) / R ^ 2)

/-- Product bump-shift isotopy in `Euc4`: shifts `z 2` by `s(t) * ε * amp(z 0, z 1, z 3) * cut(z 2)`. -/
def bumpShift4D_t (R ε t : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1,
    z 2 + Real.smoothTransition t * ε * bumpShiftAmp R (z 0) (z 1) (z 3) * bumpShiftCut R (z 2), z 3]

private lemma bumpShiftCut_contDiff (R : ℝ) : ContDiff ℝ ∞ (bumpShiftCut R) := by
  unfold bumpShiftCut
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul (contDiff_id.pow 2)).div_const _))

private lemma bumpShiftCut_bounds (R x : ℝ) : 0 ≤ bumpShiftCut R x ∧ bumpShiftCut R x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma bumpShiftAmp_bounds (R a b c : ℝ) : 0 ≤ bumpShiftAmp R a b c ∧ bumpShiftAmp R a b c ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma bumpShiftCut_abs_deriv_le {R M : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M) (x : ℝ) :
    |deriv (bumpShiftCut R) x| ≤ 16 * M / R := by
  by_cases hx : R / 4 < |x|
  · have hev : bumpShiftCut R =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {y : ℝ | R / 4 < |y|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hx] with y hy
      unfold bumpShiftCut
      have hy' : R / 4 < |y| := hy
      have hsq : R ^ 2 / 16 < y ^ 2 := by
        have h1 : (R / 4) ^ 2 < |y| ^ 2 := by nlinarith [hR, abs_nonneg y, hy']
        rw [sq_abs] at h1; linarith
      have hgt : 2 < 32 * y ^ 2 / R ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hR)]; linarith
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hev.deriv_eq, deriv_const, abs_zero]
    positivity
  · push Not at hx
    have hinner : HasDerivAt (fun y : ℝ => 2 - 32 * y ^ 2 / R ^ 2) (-(64 * x / R ^ 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h2 := ((h1.const_mul (32 : ℝ)).div_const (R ^ 2)).const_sub (2 : ℝ)
      convert h2 using 1; ring
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 - 32 * x ^ 2 / R ^ 2))
        (2 - 32 * x ^ 2 / R ^ 2) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt
    have hcomp := hst.comp x hinner
    change HasDerivAt (bumpShiftCut R) _ x at hcomp
    rw [hcomp.deriv, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64),
      abs_of_pos (sq_pos_of_pos hR)]
    have h1 : 64 * |x| / R ^ 2 ≤ 16 / R := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hR) hR]; nlinarith
    calc |deriv Real.smoothTransition (2 - 32 * x ^ 2 / R ^ 2)| * (64 * |x| / R ^ 2)
        ≤ M * (16 / R) := mul_le_mul (hM _) h1 (by positivity) (by linarith)
      _ = 16 * M / R := by ring

private lemma bumpShiftCut_lip {R M : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M) (x y : ℝ) :
    |bumpShiftCut R x - bumpShiftCut R y| ≤ (16 * M / R) * |x - y| := by
  have hnn : 0 ≤ 16 * M / R := by positivity
  have hlip : LipschitzWith ⟨16 * M / R, hnn⟩ (bumpShiftCut R) :=
    lipschitzWith_of_nnnorm_deriv_le ((bumpShiftCut_contDiff R).differentiable (by simp)) fun t => by
      change |deriv (bumpShiftCut R) t| ≤ 16 * M / R
      exact bumpShiftCut_abs_deriv_le hR hM1 hM t
  have h := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h; exact h

private lemma bumpShift4D_t_zero (R ε : ℝ) (z : Euc4) : bumpShift4D_t R ε 0 z = z := by
  ext k; fin_cases k <;> simp [bumpShift4D_t, Real.smoothTransition.zero_of_nonpos le_rfl]

lemma bumpShift4D_t_one_inner {R ε : ℝ} (hR : 0 < R) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) (R / 6)) :
    bumpShift4D_t R ε 1 z = WithLp.toLp 2 ![z 0, z 1, z 2 + ε, z 3] := by
  rw [mem_closedBall_zero_iff] at hz
  have hsq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≤ (R / 6) ^ 2 := by
    have h1 : ‖z‖ ^ 2 ≤ (R / 6) ^ 2 := by nlinarith [norm_nonneg z]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hamp : bumpShiftAmp R (z 0) (z 1) (z 3) = 1 := by
    unfold bumpShiftAmp
    have h1 : 32 * (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2) / R ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR)]; nlinarith [sq_nonneg (z 2)]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hcut : bumpShiftCut R (z 2) = 1 := by
    unfold bumpShiftCut
    have h1 : 32 * z 2 ^ 2 / R ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hR)]; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
    exact Real.smoothTransition.one_of_one_le (by linarith)
  ext k; fin_cases k <;> simp [bumpShift4D_t, hamp, hcut, Real.smoothTransition.one_of_one_le le_rfl]

lemma bumpShift4D_t_eq_self_outside {R ε : ℝ} (hR : 0 < R) (t : ℝ) {z : Euc4}
    (hz : z ∉ Metric.closedBall (0 : Euc4) (R / 2)) :
    bumpShift4D_t R ε t z = z := by
  rw [mem_closedBall_zero_iff] at hz; push Not at hz
  have hsq : (R / 2) ^ 2 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    have h1 : (R / 2) ^ 2 < ‖z‖ ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hzero : bumpShiftAmp R (z 0) (z 1) (z 3) * bumpShiftCut R (z 2) = 0 := by
    by_cases h2 : R ^ 2 / 8 < z 2 ^ 2
    · have hgt : 2 < 32 * z 2 ^ 2 / R ^ 2 := by rw [lt_div_iff₀ (sq_pos_of_pos hR)]; nlinarith
      unfold bumpShiftCut; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · push Not at h2
      have h1 : R ^ 2 / 8 < z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2 := by nlinarith [hsq, h2]
      have hgt : 2 < 32 * (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2) / R ^ 2 := by
        rw [lt_div_iff₀ (sq_pos_of_pos hR)]; nlinarith
      unfold bumpShiftAmp; rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  ext k; fin_cases k <;> simp [bumpShift4D_t, mul_assoc, hzero]

private lemma bumpShift_fiber_bij {R M a : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (ha0 : 0 ≤ a) (ha1 : a * (16 * M / R) ≤ 1 / 2) :
    Function.Bijective (fun x : ℝ => x + a * bumpShiftCut R x) := by
  have hcontr : ∀ x y : ℝ, |a * bumpShiftCut R x - a * bumpShiftCut R y| ≤ (1 / 2 : ℝ) * |x - y| := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_nonneg ha0]
    calc a * |bumpShiftCut R x - bumpShiftCut R y|
        ≤ a * ((16 * M / R) * |x - y|) := mul_le_mul_of_nonneg_left (bumpShiftCut_lip hR hM1 hM x y) ha0
      _ = (a * (16 * M / R)) * |x - y| := by ring
      _ ≤ (1 / 2 : ℝ) * |x - y| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
  refine ⟨fun x y hEq => ?_, fun y => ?_⟩
  · have hsub : |x - y| = |a * bumpShiftCut R x - a * bumpShiftCut R y| := by
      have : x - y = -(a * bumpShiftCut R x - a * bumpShiftCut R y) := by linarith
      rw [this, abs_neg]
    have hle := hcontr x y
    rw [← hsub] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (x - y)]))
  · let T : ℝ → ℝ := fun x => y - a * bumpShiftCut R x
    have hTc : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨NNReal.coe_lt_coe.mp (show (1 / 2 : ℝ) < 1 by norm_num), LipschitzWith.of_dist_le_mul fun s t => ?_⟩
      change |(y - a * bumpShiftCut R s) - (y - a * bumpShiftCut R t)| ≤ (1 / 2 : ℝ) * |s - t|
      rw [show (y - a * bumpShiftCut R s) - (y - a * bumpShiftCut R t) = -(a * bumpShiftCut R s - a * bumpShiftCut R t) by ring, abs_neg]
      exact hcontr s t
    refine ⟨hTc.fixedPoint T, ?_⟩
    have hfp : y - a * bumpShiftCut R (hTc.fixedPoint T) = hTc.fixedPoint T := hTc.fixedPoint_isFixedPt
    linarith

private lemma bumpShift4D_one_cd_A7 (R ε : ℝ) : ContDiff ℝ ∞ (bumpShift4D_t R ε 1) := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hamp : ContDiff ℝ ∞ (fun z : Euc4 => bumpShiftAmp R (z 0) (z 1) (z 3)) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul ((((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 3).pow 2))).div_const _))
  have hcut : ContDiff ℝ ∞ (fun z : Euc4 => bumpShiftCut R (z 2)) := (bumpShiftCut_contDiff R).comp (hz 2)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => by
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (hz 2).add (((contDiff_const.mul contDiff_const).mul hamp).mul hcut)
    · exact hz 3)

private lemma bumpShift4D_one_bij_fderiv_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (bumpShift4D_t R ε 1) z) := by
  have hdiff : DifferentiableAt ℝ (bumpShift4D_t R ε 1) z :=
    ((bumpShift4D_one_cd_A7 R ε).differentiable (by simp)).differentiableAt
  have hinj : Function.Injective (fderiv ℝ (bumpShift4D_t R ε 1) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hcoord_fd : ∀ k : Fin 4, k ≠ 2 → (fderiv ℝ (bumpShift4D_t R ε 1) z v) k = v k := fun k hk => by
      have hcomp : (EuclideanSpace.proj (𝕜 := ℝ) k) ∘ (bumpShift4D_t R ε 1) = EuclideanSpace.proj (𝕜 := ℝ) k := by
        funext w; fin_cases k
        · rfl
        · rfl
        · exact False.elim (hk rfl)
        · rfl
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
      rw [hcomp, ContinuousLinearMap.fderiv] at h1
      simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
    have hv0 : v 0 = 0 := by rw [← hcoord_fd 0 (by decide), hv]; rfl
    have hv1 : v 1 = 0 := by rw [← hcoord_fd 1 (by decide), hv]; rfl
    have hv3 : v 3 = 0 := by rw [← hcoord_fd 3 (by decide), hv]; rfl
    let e₂ : Euc4 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
    have hv_eq : v = v 2 • e₂ := by ext k; fin_cases k <;> simp [e₂, EuclideanSpace.single, hv0, hv1, hv3]
    let g : ℝ → ℝ := fun s => (bumpShift4D_t R ε 1 (z + s • e₂)) 2
    have hg_eq : g = fun s => (z 2 + s) + (ε * bumpShiftAmp R (z 0) (z 1) (z 3)) * bumpShiftCut R (z 2 + s) := by
      funext s
      simp [g, bumpShift4D_t, e₂, EuclideanSpace.single, Real.smoothTransition.one_of_one_le le_rfl]
    have hcurve : HasDerivAt (fun s : ℝ => z + s • e₂) e₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add z
    have hg_deriv1 : HasDerivAt g ((fderiv ℝ (bumpShift4D_t R ε 1) z e₂) 2) 0 := by
      have h0 : z + (0 : ℝ) • e₂ = z := by simp
      have h1 : HasFDerivAt (fun w : Euc4 => (bumpShift4D_t R ε 1 w) 2)
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp (fderiv ℝ (bumpShift4D_t R ε 1) z))
          (z + (0 : ℝ) • e₂) := by
        rw [h0]; exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) hcurve
    have hg_deriv2 : HasDerivAt g (1 + ε * bumpShiftAmp R (z 0) (z 1) (z 3) * deriv (bumpShiftCut R) (z 2)) 0 := by
      rw [hg_eq]
      have hadd : HasDerivAt (fun s : ℝ => z 2 + s) 1 0 := (hasDerivAt_id 0).const_add (z 2)
      have hcut_d : HasDerivAt (bumpShiftCut R) (deriv (bumpShiftCut R) (z 2)) (z 2 + 0) := by
        simpa using ((bumpShiftCut_contDiff R).differentiable (by simp) (z 2)).hasDerivAt
      have h2 := hadd.fun_add ((hcut_d.comp 0 hadd).const_mul (ε * bumpShiftAmp R (z 0) (z 1) (z 3)))
      simpa [mul_one, mul_assoc] using h2
    have he2_val : (fderiv ℝ (bumpShift4D_t R ε 1) z e₂) 2 =
        1 + ε * bumpShiftAmp R (z 0) (z 1) (z 3) * deriv (bumpShiftCut R) (z 2) := hg_deriv1.unique hg_deriv2
    have hpos : (1 / 2 : ℝ) ≤ (fderiv ℝ (bumpShift4D_t R ε 1) z e₂) 2 := by
      rw [he2_val]
      have hamp := bumpShiftAmp_bounds R (z 0) (z 1) (z 3)
      have hder := bumpShiftCut_abs_deriv_le hR hM1 hM (z 2)
      have hprod : |ε * bumpShiftAmp R (z 0) (z 1) (z 3) * deriv (bumpShiftCut R) (z 2)| ≤ 1 / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hε0, abs_of_nonneg hamp.1]
        have h1 : ε * bumpShiftAmp R (z 0) (z 1) (z 3) ≤ ε := by nlinarith
        calc ε * bumpShiftAmp R (z 0) (z 1) (z 3) * |deriv (bumpShiftCut R) (z 2)|
            ≤ ε * (16 * M / R) := mul_le_mul h1 hder (abs_nonneg _) hε0
          _ ≤ 1 / 2 := hεL
      linarith [(abs_le.mp hprod).1]
    have hv2_mul : v 2 * (fderiv ℝ (bumpShift4D_t R ε 1) z e₂) 2 = 0 := by
      have h := congrArg (fun w : Euc4 => w 2) hv
      rw [hv_eq, map_smul] at h; simpa using h
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hv2_mul).resolve_right (by linarith)
    ext k; fin_cases k <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma bumpShift4D_bij_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) (t : ℝ) :
    Function.Bijective (bumpShift4D_t R ε t) := by
  have hmul_le_eps : ∀ (s a : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ a → a ≤ 1 → s * ε * a ≤ ε := fun s a hs0 hs1 ha0 ha1 => by
    have hsa : s * a ≤ 1 := by nlinarith
    calc s * ε * a = (s * a) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsa hε0
      _ = ε := one_mul ε
  refine ⟨fun z₁ z₂ hEq => ?_, fun y => ?_⟩
  · have h0 : z₁ 0 = z₂ 0 := by simpa [bumpShift4D_t] using congrArg (fun v : Euc4 => v 0) hEq
    have h1 : z₁ 1 = z₂ 1 := by simpa [bumpShift4D_t] using congrArg (fun v : Euc4 => v 1) hEq
    have h3 : z₁ 3 = z₂ 3 := by simpa [bumpShift4D_t] using congrArg (fun v : Euc4 => v 3) hEq
    let a := Real.smoothTransition t * ε * bumpShiftAmp R (z₁ 0) (z₁ 1) (z₁ 3)
    have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hε0) (bumpShiftAmp_bounds R _ _ _).1
    have ha_le : a ≤ ε := hmul_le_eps _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (bumpShiftAmp_bounds R _ _ _).1 (bumpShiftAmp_bounds R _ _ _).2
    have h2 : z₁ 2 + a * bumpShiftCut R (z₁ 2) = z₂ 2 + a * bumpShiftCut R (z₂ 2) := by
      have h := congrArg (fun v : Euc4 => v 2) hEq
      simp only [bumpShift4D_t, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
      rw [← h0, ← h1, ← h3] at h; exact h
    have h2' := (bumpShift_fiber_bij hR hM1 hM ha0 (by nlinarith [show 0 ≤ 16 * M / R by positivity])).1 h2
    ext k; fin_cases k <;> assumption
  · let a := Real.smoothTransition t * ε * bumpShiftAmp R (y 0) (y 1) (y 3)
    have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hε0) (bumpShiftAmp_bounds R _ _ _).1
    have ha_le : a ≤ ε := hmul_le_eps _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
      (bumpShiftAmp_bounds R _ _ _).1 (bumpShiftAmp_bounds R _ _ _).2
    obtain ⟨x, hx⟩ := (bumpShift_fiber_bij hR hM1 hM ha0 (by nlinarith [show 0 ≤ 16 * M / R by positivity])).2 (y 2)
    refine ⟨WithLp.toLp 2 ![y 0, y 1, x, y 3], ?_⟩
    ext k; fin_cases k <;> simp [bumpShift4D_t]
    exact hx

private lemma bumpShift4D_cont_fwd_A7 (R ε : ℝ) :
    Continuous (fun p : ℝ × Euc4 => bumpShift4D_t R ε p.1 p.2) := by
  have hz : ∀ k : Fin 4, Continuous (fun p : ℝ × Euc4 => p.2 k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hs : Continuous (fun p : ℝ × Euc4 => Real.smoothTransition p.1) :=
    (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp continuous_fst
  have hamp : Continuous (fun p : ℝ × Euc4 => bumpShiftAmp R (p.2 0) (p.2 1) (p.2 3)) :=
    (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp
      (continuous_const.sub ((continuous_const.mul ((((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 3).pow 2))).div_const _))
  have hcut : Continuous (fun p : ℝ × Euc4 => bumpShiftCut R (p.2 2)) :=
    (bumpShiftCut_contDiff R).continuous.comp (hz 2)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (hz 2).add (((hs.mul continuous_const).mul hamp).mul hcut)
    · exact hz 3)

private lemma bumpShift4D_cont_inv_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2)
    (inv : ℝ × Euc4 → Euc4) (hinv_eq : ∀ p : ℝ × Euc4, bumpShift4D_t R ε p.1 (inv p) = p.2) :
    Continuous inv := by
  have hmul_le_eps : ∀ (s a : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ a → a ≤ 1 → s * ε * a ≤ ε := fun s a hs0 hs1 ha0 ha1 => by
    have hsa : s * a ≤ 1 := by nlinarith
    calc s * ε * a = (s * a) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hsa hε0
      _ = ε := one_mul ε
  have hcoord : ∀ p : ℝ × Euc4, inv p 0 = p.2 0 ∧ inv p 1 = p.2 1 ∧ inv p 3 = p.2 3 := fun p => by
    have h := hinv_eq p
    exact ⟨by simpa [bumpShift4D_t] using congrArg (fun v : Euc4 => v 0) h,
           by simpa [bumpShift4D_t] using congrArg (fun v : Euc4 => v 1) h,
           by simpa [bumpShift4D_t] using congrArg (fun v : Euc4 => v 3) h⟩
  let c : ℝ × Euc4 → ℝ := fun p => Real.smoothTransition p.1 * ε * bumpShiftAmp R (p.2 0) (p.2 1) (p.2 3)
  have hc_cont : Continuous c := by
    have hz : ∀ k : Fin 4, Continuous (fun p : ℝ × Euc4 => p.2 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
    exact (((Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp continuous_fst).mul continuous_const).mul
      ((Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp
        (continuous_const.sub ((continuous_const.mul ((((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 3).pow 2))).div_const _)))
  have hc_bd : ∀ p : ℝ × Euc4, 0 ≤ c p ∧ c p ≤ ε := fun p =>
    ⟨mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hε0) (bumpShiftAmp_bounds R _ _ _).1,
     hmul_le_eps _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
       (bumpShiftAmp_bounds R _ _ _).1 (bumpShiftAmp_bounds R _ _ _).2⟩
  have h2_eq : ∀ p : ℝ × Euc4, inv p 2 + c p * bumpShiftCut R (inv p 2) = p.2 2 := fun p => by
    have h := congrArg (fun v : Euc4 => v 2) (hinv_eq p)
    have hc0 := hcoord p
    dsimp only [bumpShift4D_t] at h
    rw [hc0.1, hc0.2.1, hc0.2.2] at h; exact h
  have h2_cont : Continuous (fun p : ℝ × Euc4 => inv p 2) := by
    rw [continuous_iff_continuousAt]; intro p₀; rw [Metric.continuousAt_iff]; intro δ hδ
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hc_cont.continuousAt (x := p₀)) (δ / 5) (by positivity)
    refine ⟨min δ₁ (δ / 5), lt_min hδ₁_pos (by positivity), fun p hp => ?_⟩
    have hdc : |c p - c p₀| < δ / 5 := by
      simpa [Real.dist_eq] using hδ₁ (lt_of_lt_of_le hp (min_le_left _ _))
    have hdy2 : |p.2 2 - p₀.2 2| < δ / 5 := by
      have h1 : |p.2 2 - p₀.2 2| ≤ dist p.2 p₀.2 := by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.2 - p₀.2) (2 : Fin 4)
      exact (h1.trans (le_max_right _ _)).trans_lt (lt_of_lt_of_le hp (min_le_right _ _))
    have hdiff : inv p 2 - inv p₀ 2 =
        (p.2 2 - p₀.2 2) - c p * (bumpShiftCut R (inv p 2) - bumpShiftCut R (inv p₀ 2)) -
          (c p - c p₀) * bumpShiftCut R (inv p₀ 2) := by linarith [h2_eq p, h2_eq p₀]
    have hcut_bd : |bumpShiftCut R (inv p₀ 2)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(bumpShiftCut_bounds R (inv p₀ 2)).1], (bumpShiftCut_bounds R (inv p₀ 2)).2⟩
    have htri : |inv p 2 - inv p₀ 2| ≤
        |p.2 2 - p₀.2 2| + c p * |bumpShiftCut R (inv p 2) - bumpShiftCut R (inv p₀ 2)| +
          |c p - c p₀| * |bumpShiftCut R (inv p₀ 2)| := by
      rw [hdiff]
      have h1 := abs_sub ((p.2 2 - p₀.2 2) - c p * (bumpShiftCut R (inv p 2) - bumpShiftCut R (inv p₀ 2)))
        ((c p - c p₀) * bumpShiftCut R (inv p₀ 2))
      have h2 := abs_sub (p.2 2 - p₀.2 2) (c p * (bumpShiftCut R (inv p 2) - bumpShiftCut R (inv p₀ 2)))
      rw [abs_mul] at h1; rw [abs_mul, abs_of_nonneg (hc_bd p).1] at h2; linarith
    have hterm1 : c p * |bumpShiftCut R (inv p 2) - bumpShiftCut R (inv p₀ 2)| ≤ (1 / 2 : ℝ) * |inv p 2 - inv p₀ 2| := by
      calc c p * |bumpShiftCut R (inv p 2) - bumpShiftCut R (inv p₀ 2)|
          ≤ c p * ((16 * M / R) * |inv p 2 - inv p₀ 2|) :=
            mul_le_mul_of_nonneg_left (bumpShiftCut_lip hR hM1 hM _ _) (hc_bd p).1
        _ = (c p * (16 * M / R)) * |inv p 2 - inv p₀ 2| := by ring
        _ ≤ (1 / 2 : ℝ) * |inv p 2 - inv p₀ 2| :=
            mul_le_mul_of_nonneg_right (by nlinarith [(hc_bd p).2, show 0 ≤ 16 * M / R by positivity]) (abs_nonneg _)
    have hterm2 : |c p - c p₀| * |bumpShiftCut R (inv p₀ 2)| ≤ |c p - c p₀| := by
      nlinarith [abs_nonneg (c p - c p₀), hcut_bd]
    rw [Real.dist_eq]; linarith
  have hinv_form : inv = fun p => WithLp.toLp 2 ![p.2 0, p.2 1, inv p 2, p.2 3] := by
    funext p; ext k; fin_cases k
    · exact (hcoord p).1
    · exact (hcoord p).2.1
    · rfl
    · exact (hcoord p).2.2
  rw [hinv_form]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp continuous_snd
  · exact h2_cont
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp continuous_snd

private lemma bumpShift4D_one_inv_cd_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) :
    ∃ invM : Euc4 → Euc4, (∀ z, invM (bumpShift4D_t R ε 1 z) = z) ∧ ContDiff ℝ ∞ invM := by
  have hbij1 := bumpShift4D_bij_A7 hR hM1 hM hε0 hεL 1
  obtain ⟨invM, _, hinv_sm, hinv_l, _, _⟩ := exists_smooth_inverse_of_injOn_immersion isOpen_univ
    (bumpShift4D_one_cd_A7 R ε).contMDiff.contMDiffOn
    (fun z _ => by simpa [chartAt_self_eq] using bumpShift4D_one_bij_fderiv_A7 hR hM1 hM hε0 hεL z)
    hbij1.injective.injOn
  have hsurj : bumpShift4D_t R ε 1 '' univ = univ := by
    rw [image_univ, hbij1.surjective.range_eq]
  rw [hsurj] at hinv_sm
  exact ⟨invM, fun z => hinv_l z (mem_univ _), contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp hinv_sm)⟩

private def bumpShift4D_equiv_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) (t : ℝ) : Euc4 ≃ Euc4 :=
  Equiv.ofBijective (bumpShift4D_t R ε t) (bumpShift4D_bij_A7 hR hM1 hM hε0 hεL t)

private lemma continuous_inv_slice_A7 {e : ℝ → Euc4 ≃ Euc4}
    (h : Continuous (fun p : ℝ × Euc4 => (e p.1).symm p.2)) (t : ℝ) :
    Continuous (e t).invFun :=
  h.comp (continuous_const.prodMk continuous_id)

private def bumpShift4D_homeo_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) (t : ℝ) : Euc4 ≃ₜ Euc4 where
  toEquiv := bumpShift4D_equiv_A7 hR hM1 hM hε0 hεL t
  continuous_toFun := (bumpShift4D_cont_fwd_A7 R ε).comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    continuous_inv_slice_A7
      (bumpShift4D_cont_inv_A7 hR hM1 hM hε0 hεL
        (fun p => (bumpShift4D_equiv_A7 hR hM1 hM hε0 hεL p.1).symm p.2)
        (fun p => (bumpShift4D_equiv_A7 hR hM1 hM hε0 hεL p.1).apply_symm_apply p.2)) t

private def bumpShift4D_ambientIsotopy_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) :
    AmbientIsotopy 4 (Metric.ball (0 : Euc4) R) where
  homeo := bumpShift4D_homeo_A7 hR hM1 hM hε0 hεL
  homeo_zero := Homeomorph.ext fun z => bumpShift4D_t_zero R ε z
  continuous_apply := bumpShift4D_cont_fwd_A7 R ε
  continuous_symm_apply :=
    bumpShift4D_cont_inv_A7 hR hM1 hM hε0 hεL
      (fun p => (bumpShift4D_equiv_A7 hR hM1 hM hε0 hεL p.1).symm p.2)
      (fun p => (bumpShift4D_equiv_A7 hR hM1 hM hε0 hεL p.1).apply_symm_apply p.2)
  exists_compact_support :=
    ⟨Metric.closedBall (0 : Euc4) (R / 2), Metric.closedBall_subset_ball (by linarith),
      isCompact_closedBall _ _, fun t _ hz => bumpShift4D_t_eq_self_outside hR t hz⟩

private lemma bumpShift4D_ambientIsotopy_apply_A7 {R M ε : ℝ} (hR : 0 < R) (hM1 : 1 ≤ M)
    (hM : ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M)
    (hε0 : 0 ≤ ε) (hεL : ε * (16 * M / R) ≤ 1 / 2) (t : ℝ) (z : Euc4) :
    (bumpShift4D_ambientIsotopy_A7 hR hM1 hM hε0 hεL).homeo t z = bumpShift4D_t R ε t z := rfl

/-- Builds a smooth `AmbientIsotopy 4 (Metric.ball 0 R)` realizing `bumpShift4D_t R ε`,
supported in `closedBall 0 (R / 2)`, with `C^∞` time-1 map and `C^∞` inverse! -/
theorem exists_bumpShiftAmbientIsotopy_A7 {R : ℝ} (hR : 0 < R) :
    ∃ ε_max > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε_max →
      ∃ A : AmbientIsotopy 4 (Metric.ball (0 : Euc4) R),
        (∀ t z, A.homeo t z = bumpShift4D_t R ε t z) ∧
        (∀ t z, z ∉ Metric.closedBall (0 : Euc4) (R / 2) → A.homeo t z = z) ∧
        (∀ z ∈ Metric.closedBall (0 : Euc4) (R / 6), A.homeo 1 z = WithLp.toLp 2 ![z 0, z 1, z 2 + ε, z 3]) ∧
        ContDiff ℝ ∞ (A.homeo 1) ∧ ContDiff ℝ ∞ (A.homeo 1).symm := by
  obtain ⟨M, hM1, hM⟩ := smoothTransition_deriv_bound_A7
  refine ⟨R / (32 * M), by positivity, fun {ε} hε0 hεle => ?_⟩
  have hεL : ε * (16 * M / R) ≤ 1 / 2 := by
    have h1 : ε * (32 * M) ≤ R := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * M)).mp hεle
    rw [← mul_div_assoc, div_le_iff₀ hR]; linarith
  obtain ⟨invM, hinv_l, hinvM_cd⟩ := bumpShift4D_one_inv_cd_A7 hR hM1 hM hε0 hεL
  let A := bumpShift4D_ambientIsotopy_A7 hR hM1 hM hε0 hεL
  have hA_eq : ∀ t z, A.homeo t z = bumpShift4D_t R ε t z :=
    bumpShift4D_ambientIsotopy_apply_A7 hR hM1 hM hε0 hεL
  have hA1_fun : (A.homeo 1 : Euc4 → Euc4) = bumpShift4D_t R ε 1 := funext (hA_eq 1)
  have hA1_cd : ContDiff ℝ ∞ (A.homeo 1) := by rw [hA1_fun]; exact bumpShift4D_one_cd_A7 R ε
  have hA1_symm_eq : ((A.homeo 1).symm : Euc4 → Euc4) = invM := by
    funext y
    calc (A.homeo 1).symm y = invM (bumpShift4D_t R ε 1 ((A.homeo 1).symm y)) := (hinv_l _).symm
      _ = invM ((A.homeo 1) ((A.homeo 1).symm y)) := by rw [hA_eq]
      _ = invM y := by rw [(A.homeo 1).apply_symm_apply]
  have hA1_symm_cd : ContDiff ℝ ∞ (A.homeo 1).symm := by rw [hA1_symm_eq]; exact hinvM_cd
  exact ⟨A, hA_eq,
    fun t z hz => by rw [hA_eq]; exact bumpShift4D_t_eq_self_outside hR t hz,
    fun z hz => by rw [hA_eq]; exact bumpShift4D_t_one_inner hR hz,
    hA1_cd, hA1_symm_cd⟩

end BumpShiftIsotopy

/-! ## Part 2 — Transversality Reparametrization & Single-Point Clean Bump Isotopy -/

section SingleCleanBump

private lemma bijective_proj23_of_transverse_01
    {S : Euc 2 → Euc4} {u₀ w₀ : Euc 2}
    (hS_diff : DifferentiableAt ℝ S u₀)
    (htr : LinearMap.range (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) w₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ S u₀).toLinearMap = ⊤) :
    Function.Bijective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) u₀) := by
  let P23 : Euc4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hP23_eq : (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) = P23 ∘ S := by
    funext u; ext i; fin_cases i <;> simp [P23, EuclideanSpace.single]
  have hfd_P23 : fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) u₀ = P23.comp (fderiv ℝ S u₀) := by
    rw [hP23_eq]; exact (P23.hasFDerivAt.comp u₀ hS_diff.hasFDerivAt).fderiv
  let L01 : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  have h01_lin : (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) = L01 := by
    funext w; ext i; fin_cases i <;> simp [L01, EuclideanSpace.single]
  have hP23_01 : ∀ a : Euc 2, P23 (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) w₀ a) = 0 := by
    intro a; rw [h01_lin, ContinuousLinearMap.fderiv]
    ext i; fin_cases i <;> simp [P23, L01, EuclideanSpace.single]
  have hsurj : Function.Surjective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) u₀) := by
    intro v
    let y : Euc4 := WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1]
    have hy : y ∈ (⊤ : Submodule ℝ Euc4) := trivial
    rw [← htr] at hy
    rcases Submodule.mem_sup.mp hy with ⟨y₁, ⟨a, rfl⟩, y₂, ⟨b, rfl⟩, hy_sum⟩
    refine ⟨b, ?_⟩
    rw [hfd_P23, ContinuousLinearMap.comp_apply]
    have hP_y : P23 y = v := by ext i; fin_cases i <;> simp [P23, y, EuclideanSpace.single]
    have h1 := congrArg P23 hy_sum
    rw [map_add] at h1
    change P23 (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) w₀ a) + P23 (fderiv ℝ S u₀ b) = P23 y at h1
    rw [hP23_01 a, zero_add, hP_y] at h1; exact h1
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩

private lemma transverse_01_const_of_bijective_proj23
    {S : Euc 2 → Euc4} {u₀ w₀ : Euc 2} {c₂ : ℝ}
    (hS_diff : DifferentiableAt ℝ S u₀)
    (hbij : Function.Bijective (fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) u₀)) :
    LinearMap.range (fderiv ℝ S u₀).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, c₂, 0]) w₀).toLinearMap = ⊤ := by
  let P23 : Euc4 →L[ℝ] Euc 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hP23_eq : (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) = P23 ∘ S := by
    funext u; ext i; fin_cases i <;> simp [P23, EuclideanSpace.single]
  have hfd_P23 : fderiv ℝ (fun u : Euc 2 => WithLp.toLp 2 ![S u 2, S u 3]) u₀ = P23.comp (fderiv ℝ S u₀) := by
    rw [hP23_eq]; exact (P23.hasFDerivAt.comp u₀ hS_diff.hasFDerivAt).fderiv
  let L01 : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))
  have h01_fd : fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, c₂, 0]) w₀ = L01 := by
    have hEq : (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, c₂, 0]) =
        fun w => WithLp.toLp 2 ![(0 : ℝ), 0, c₂, 0] + L01 w := by
      funext w; ext i; fin_cases i <;> simp [L01, EuclideanSpace.single]
    rw [hEq]; exact (L01.hasFDerivAt.const_add _).fderiv
  rw [eq_top_iff]
  intro y _
  obtain ⟨b, hb⟩ := hbij.2 (WithLp.toLp 2 ![y 2, y 3])
  rw [hfd_P23, ContinuousLinearMap.comp_apply] at hb
  let s : Euc4 := fderiv ℝ S u₀ b
  have hs2 : s 2 = y 2 := by simpa [P23, EuclideanSpace.single] using congrArg (fun v : Euc 2 => v 0) hb
  have hs3 : s 3 = y 3 := by simpa [P23, EuclideanSpace.single] using congrArg (fun v : Euc 2 => v 1) hb
  let a : Euc 2 := WithLp.toLp 2 ![y 0 - s 0, y 1 - s 1]
  refine Submodule.mem_sup.mpr ⟨s, ⟨b, rfl⟩, L01 a, ⟨a, by rw [h01_fd]; rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp [L01, a, EuclideanSpace.single, hs2, hs3]

/-- Involutive unit-circle reflection `w ↦ (w 0 / ‖w‖^2, -w 1 / ‖w‖^2)` linking the two
stereographic hemispheres `sphereS2HemispherePlus` and `sphereS2HemisphereMinusOriented`. -/
private def stereoInvFlip (w : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![w 0 / (w 0 ^ 2 + w 1 ^ 2), -(w 1 / (w 0 ^ 2 + w 1 ^ 2))]

private lemma bijective_of_det_ne_zero_A7 {n : ℕ} {L : Euc n →L[ℝ] Euc n}
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : Function.Bijective L := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hM_det : M.det ≠ 0 := by dsimp only [M]; rw [LinearMap.det_toMatrix]; exact hdet
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM_det)
  obtain ⟨u, hu⟩ := hM_unit
  let Minv : Matrix (Fin n) (Fin n) ℝ := (u⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ).1
  have hMinv : Minv * M = 1 := by rw [← hu]; exact_mod_cast Units.inv_mul u
  have hinj : Function.Injective L := fun x y hxy => by
    have h1 : M.mulVec (b.repr x) = M.mulVec (b.repr y) := by
      dsimp only [M]
      rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr]
      exact congrArg (fun v => (b.repr v : Fin n → ℝ)) hxy
    have h2 := congrArg Minv.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact b.repr.injective (Finsupp.ext (congrFun h2))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma euc2_core_to_euc4_cd_clean_A7 :
    ContDiff ℝ ∞ (fun p : Euc 2 => (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4)) := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact contDiff_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  · exact contDiff_const

private lemma stereoInvFlip_den_ne {w : Euc 2} (hw : w ≠ 0) : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by
  intro h0
  apply hw; ext i; fin_cases i
  · change w 0 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), h0]
  · change w 1 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), h0]

private lemma stereoInvFlip_involutive {w : Euc 2} (hw : w ≠ 0) :
    stereoInvFlip (stereoInvFlip w) = w := by
  have hden : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := stereoInvFlip_den_ne hw
  have hden2 : (w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2 =
      1 / (w 0 ^ 2 + w 1 ^ 2) := by field_simp [hden]
  ext i; fin_cases i
  · change (w 0 / (w 0 ^ 2 + w 1 ^ 2)) / ((w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2) = w 0
    rw [hden2]; field_simp [hden]
  · change -(-(w 1 / (w 0 ^ 2 + w 1 ^ 2)) / ((w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2)) = w 1
    rw [hden2]; field_simp [hden]

private lemma sphereS2HemispherePlus_stereoInvFlip {w : Euc 2} (hw : w ≠ 0) :
    sphereS2HemispherePlus (stereoInvFlip w) = sphereS2HemisphereMinusOriented w := by
  have hden : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := stereoInvFlip_den_ne hw
  have hden1 : 1 + w 0 ^ 2 + w 1 ^ 2 ≠ 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hsq : 1 + (w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2 =
      (1 + w 0 ^ 2 + w 1 ^ 2) / (w 0 ^ 2 + w 1 ^ 2) := by field_simp [hden]; ring
  ext i; fin_cases i
  · change 2 * (w 0 / (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2) =
      2 * w 0 / (1 + w 0 ^ 2 + (-w 1) ^ 2)
    rw [hsq]; field_simp [hden, hden1]
  · change 2 * (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) / (1 + (w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2) =
      2 * (-w 1) / (1 + w 0 ^ 2 + (-w 1) ^ 2)
    rw [hsq]; field_simp [hden, hden1]
  · change (1 - (w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 - (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2) /
        (1 + (w 0 / (w 0 ^ 2 + w 1 ^ 2)) ^ 2 + (-(w 1 / (w 0 ^ 2 + w 1 ^ 2))) ^ 2) =
      (w 0 ^ 2 + (-w 1) ^ 2 - 1) / (1 + w 0 ^ 2 + (-w 1) ^ 2)
    rw [hsq]; field_simp [hden, hden1]; ring

private lemma stereoInvFlip_contDiffAt {w : Euc 2} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ stereoInvFlip w := by
  have hden : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := stereoInvFlip_den_ne hw
  have h0 : ContDiffAt ℝ ∞ (fun u : Euc 2 => u 0) w := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun u : Euc 2 => u 1) w := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun u : Euc 2 => u 0 ^ 2 + u 1 ^ 2) w := (h0.pow 2).add (h1.pow 2)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w <|
    contDiffAt_pi.mpr fun i => by
      fin_cases i
      · exact h0.div hd hden
      · exact (h1.div hd hden).neg

/-- Changing the basepoint `θ₁` to `θ₂` in `annularSphereLocalCoreMap4D` preserves
`IsManifoldTransverseAt` (even across the equator `θ.1 2 = 0`)! -/
lemma isManifoldTransverseAt_annularCore_reparam_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc 2 → M} {S : AnnularCInfFramedSphere M ∅} (hS_inj : Function.Injective S.core)
    {Ψ : M ≃ₜ M} (hΨ_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ)
    {θ₁ θ₂ : SphereS2} {p v₁ : Euc 2}
    (hpt : annularSphereLocalCoreMap4D S θ₁ v₁ = S.core θ₂)
    (htr : IsManifoldTransverseAt 4 f (Ψ ∘ annularSphereLocalCoreMap4D S θ₁) p v₁) :
    IsManifoldTransverseAt 4 f (annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) p (sphereLocalCoord4D θ₂) := by
  intro hEq
  have hcore_eq : S.core ⟨sphereLocalParam4D θ₁ v₁, sphereLocalParam4D_mem_sphere θ₁ v₁⟩ = S.core θ₂ := by
    rw [← hpt]; exact (S.extMap_eq ⟨sphereLocalParam4D θ₁ v₁, sphereLocalParam4D_mem_sphere θ₁ v₁⟩
      ⟨0, mem_closedBall_self zero_le_one⟩).symm
  have hθ₂_eq : sphereLocalParam4D θ₁ v₁ = θ₂.1 := congrArg Subtype.val (hS_inj hcore_eq)
  have hEq₁ : f p = (Ψ ∘ annularSphereLocalCoreMap4D S θ₁) v₁ := by
    rw [hEq]; change Ψ (annularLocalCoreMap4D S θ₂ (sphereLocalCoord4D θ₂)) = Ψ (annularSphereLocalCoreMap4D S θ₁ v₁)
    rw [annularLocalCoreMap4D_apply_coord, hpt]
  have hspan := htr hEq₁
  let e := chartAt Euc4 (f p)
  have hΨS_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ψ ∘ annularSphereLocalCoreMap4D S θ₁) :=
    hΨ_sm.comp (contMDiff_annularSphereLocalCoreMap4D S θ₁)
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (Ψ (annularSphereLocalCoreMap4D S θ₁ v₁)) := by
    change ContMDiffAt _ _ _ e ((Ψ ∘ annularSphereLocalCoreMap4D S θ₁) v₁)
    rw [← hEq₁]; exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
  have hdiff₁ : DifferentiableAt ℝ (e ∘ (Ψ ∘ annularSphereLocalCoreMap4D S θ₁)) v₁ :=
    (contMDiffAt_iff_contDiffAt.mp (he_sm.comp v₁ hΨS_sm.contMDiffAt)).differentiableAt (by simp)
  -- Compare `sphereLocalParam4D θ₁` and `sphereLocalParam4D θ₂`!
  by_cases h1 : 0 ≤ θ₁.1 2
  · by_cases h2 : 0 ≤ θ₂.1 2
    · have hparam : sphereLocalParam4D θ₁ = sphereLocalParam4D θ₂ := by
        funext w; simp [sphereLocalParam4D, h1, h2]
      have hv_eq : v₁ = sphereLocalCoord4D θ₂ := by
        have h := sphereLocalParam4D_apply_coord θ₂
        rw [← hparam] at h
        have h3 : sphereS2HemispherePlus v₁ = sphereS2HemispherePlus (sphereLocalCoord4D θ₂) := by
          simpa [sphereLocalParam4D, h1] using hθ₂_eq.trans h.symm
        have h4 := congrArg sphereUPlusVec h3
        simpa [sphereUPlusVec_hemispherePlus] using h4
      have hmap : annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂ = Ψ ∘ annularSphereLocalCoreMap4D S θ₁ := by
        funext w; change Ψ (S.extMap (sphereLocalParam4D θ₂ w, 0)) = Ψ (S.extMap (sphereLocalParam4D θ₁ w, 0))
        rw [hparam]
      rw [hmap, ← hv_eq]; exact hspan
    · have hv2_ne : sphereLocalCoord4D θ₂ ≠ 0 := by
        intro h0
        have h3 := sphereLocalParam4D_apply_coord θ₂
        rw [h0] at h3
        simp only [sphereLocalParam4D, h2, ↓reduceIte] at h3
        have hz2 : θ₂.1 2 = -1 := by
          rw [← h3]; simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
        have hgt : -(1 : ℝ) < (sphereS2HemispherePlus v₁) 2 := hemispherePlus_coord2_gt_neg_one v₁
        have h4 : (sphereS2HemispherePlus v₁) 2 = θ₂.1 2 := by
          have := congrArg (fun x : Euc 3 => x 2) hθ₂_eq; simpa [sphereLocalParam4D, h1] using this
        linarith
      have hinv_v2 : stereoInvFlip (sphereLocalCoord4D θ₂) = v₁ := by
        have h3 := sphereS2HemispherePlus_stereoInvFlip hv2_ne
        have h4 : sphereS2HemisphereMinusOriented (sphereLocalCoord4D θ₂) = θ₂.1 := by
          simpa [sphereLocalParam4D, h2] using sphereLocalParam4D_apply_coord θ₂
        have h5 : sphereS2HemispherePlus v₁ = θ₂.1 := by simpa [sphereLocalParam4D, h1] using hθ₂_eq
        have h6 := congrArg sphereUPlusVec (h3.trans (h4.trans h5.symm))
        simpa [sphereUPlusVec_hemispherePlus] using h6
      have hev : (e ∘ annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) =ᶠ[𝓝 (sphereLocalCoord4D θ₂)]
          ((e ∘ (Ψ ∘ annularSphereLocalCoreMap4D S θ₁)) ∘ stereoInvFlip) := by
        filter_upwards [isOpen_ne.mem_nhds hv2_ne] with w hw
        dsimp only [Function.comp_apply]
        change e (Ψ (S.extMap (sphereLocalParam4D θ₂ w, 0))) = e (Ψ (S.extMap (sphereLocalParam4D θ₁ (stereoInvFlip w), 0)))
        simp only [sphereLocalParam4D, h1, h2, ↓reduceIte, sphereS2HemispherePlus_stereoInvFlip hw]
      have hcd_inv : DifferentiableAt ℝ stereoInvFlip (sphereLocalCoord4D θ₂) :=
        (stereoInvFlip_contDiffAt hv2_ne).differentiableAt (by simp)
      have hbij_inv : Function.Surjective (fderiv ℝ stereoInvFlip (sphereLocalCoord4D θ₂)) := by
        have hv1_ne : v₁ ≠ 0 := by
          intro h0; rw [← hinv_v2] at h0
          exact hv2_ne ((stereoInvFlip_involutive hv2_ne).symm.trans (by rw [h0]; ext i; fin_cases i <;> simp [stereoInvFlip]))
        have hcd_back : DifferentiableAt ℝ stereoInvFlip v₁ := (stereoInvFlip_contDiffAt hv1_ne).differentiableAt (by simp)
        have hcomp_ev : (stereoInvFlip ∘ stereoInvFlip) =ᶠ[𝓝 v₁] id := by
          filter_upwards [isOpen_ne.mem_nhds hv1_ne] with w hw; exact stereoInvFlip_involutive hw
        have hfd_id : (fderiv ℝ stereoInvFlip (sphereLocalCoord4D θ₂)).comp (fderiv ℝ stereoInvFlip v₁) =
            ContinuousLinearMap.id ℝ (Euc 2) := by
          have h1' : HasFDerivAt stereoInvFlip (fderiv ℝ stereoInvFlip (sphereLocalCoord4D θ₂)) (stereoInvFlip v₁) := by
            rw [← hinv_v2, stereoInvFlip_involutive hv2_ne]; exact hcd_inv.hasFDerivAt
          have h2' := (h1'.comp v₁ hcd_back.hasFDerivAt).fderiv
          rw [hcomp_ev.fderiv_eq, fderiv_id] at h2'; exact h2'.symm
        intro x; refine ⟨fderiv ℝ stereoInvFlip v₁ x, ?_⟩
        exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x) hfd_id
      have hrng : LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) (sphereLocalCoord4D θ₂)).toLinearMap =
          LinearMap.range (fderiv ℝ (e ∘ (Ψ ∘ annularSphereLocalCoreMap4D S θ₁)) v₁).toLinearMap := by
        rw [hev.fderiv_eq, ((by rw [hinv_v2]; exact hdiff₁.hasFDerivAt : HasFDerivAt _ _ (stereoInvFlip (sphereLocalCoord4D θ₂))).comp
          (sphereLocalCoord4D θ₂) hcd_inv.hasFDerivAt).fderiv]
        ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
        constructor
        · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨w, rfl⟩; obtain ⟨u, hu⟩ := hbij_inv w; exact ⟨u, by rw [hu]⟩
      change LinearMap.range (fderiv ℝ (e ∘ f) p).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) (sphereLocalCoord4D θ₂)).toLinearMap = ⊤
      rw [hrng]; exact hspan
  · by_cases h2 : 0 ≤ θ₂.1 2
    · have hv2_ne : sphereLocalCoord4D θ₂ ≠ 0 := by
        intro h0
        have h3 := sphereLocalParam4D_apply_coord θ₂
        rw [h0] at h3; simp only [sphereLocalParam4D, h2, ↓reduceIte] at h3
        have hz2 : θ₂.1 2 = 1 := by rw [← h3]; simp [sphereS2HemispherePlus, stereoDenom]
        have hlt : (sphereS2HemisphereMinusOriented v₁) 2 < 1 := by
          change (v₁ 0 ^ 2 + (-v₁ 1) ^ 2 - 1) / (1 + v₁ 0 ^ 2 + (-v₁ 1) ^ 2) < 1
          rw [div_lt_one (by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)])]; linarith
        have h4 : (sphereS2HemisphereMinusOriented v₁) 2 = θ₂.1 2 := by
          have := congrArg (fun x : Euc 3 => x 2) hθ₂_eq; simpa [sphereLocalParam4D, h1] using this
        linarith
      have hinv_v2 : stereoInvFlip (sphereLocalCoord4D θ₂) = v₁ := by
        have h3 : sphereS2HemisphereMinusOriented (stereoInvFlip (sphereLocalCoord4D θ₂)) =
            sphereS2HemispherePlus (sphereLocalCoord4D θ₂) := by
          have hv_inv_ne : stereoInvFlip (sphereLocalCoord4D θ₂) ≠ 0 := by
            intro h0; exact hv2_ne ((stereoInvFlip_involutive hv2_ne).symm.trans
              (by rw [h0]; ext i; fin_cases i <;> simp [stereoInvFlip]))
          rw [← sphereS2HemispherePlus_stereoInvFlip hv_inv_ne, stereoInvFlip_involutive hv2_ne]
        have h4 : sphereS2HemispherePlus (sphereLocalCoord4D θ₂) = θ₂.1 := by
          simpa [sphereLocalParam4D, h2] using sphereLocalParam4D_apply_coord θ₂
        have h5 : sphereS2HemisphereMinusOriented v₁ = θ₂.1 := by simpa [sphereLocalParam4D, h1] using hθ₂_eq
        have h6 : sphereS2HemisphereMinusOriented (stereoInvFlip (sphereLocalCoord4D θ₂)) = sphereS2HemisphereMinusOriented v₁ :=
          h3.trans (h4.trans h5.symm)
        have h1m : 1 - (sphereS2HemisphereMinusOriented v₁) 2 ≠ 0 := by
          change 1 - (v₁ 0 ^ 2 + (-v₁ 1) ^ 2 - 1) / (1 + v₁ 0 ^ 2 + (-v₁ 1) ^ 2) ≠ 0
          have hd : 0 < 1 + v₁ 0 ^ 2 + (-v₁ 1) ^ 2 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)]
          rw [show 1 - (v₁ 0 ^ 2 + (-v₁ 1) ^ 2 - 1) / (1 + v₁ 0 ^ 2 + (-v₁ 1) ^ 2) = 2 / (1 + v₁ 0 ^ 2 + (-v₁ 1) ^ 2) by
            field_simp [hd.ne']; ring]
          exact div_ne_zero (by norm_num) hd.ne'
        have hrec : ∀ u : Euc 2, WithLp.toLp 2
            ![(sphereS2HemisphereMinusOriented u) 0 / (1 - (sphereS2HemisphereMinusOriented u) 2),
              -((sphereS2HemisphereMinusOriented u) 1 / (1 - (sphereS2HemisphereMinusOriented u) 2))] = u := fun u => by
          have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
          have h1u : 1 - (sphereS2HemisphereMinusOriented u) 2 = 2 / (1 + u 0 ^ 2 + (-u 1) ^ 2) := by
            change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) = _; field_simp [hd.ne']; ring
          ext i; fin_cases i
          · change (2 * u 0 / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (1 - (sphereS2HemisphereMinusOriented u) 2) = u 0
            rw [h1u]; field_simp [hd.ne']
          · change -((2 * (-u 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (1 - (sphereS2HemisphereMinusOriented u) 2)) = u 1
            rw [h1u]; field_simp [hd.ne']
        have := congrArg (fun y : Euc 3 => WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]) h6
        simpa [hrec] using this
      have hev : (e ∘ annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) =ᶠ[𝓝 (sphereLocalCoord4D θ₂)]
          ((e ∘ (Ψ ∘ annularSphereLocalCoreMap4D S θ₁)) ∘ stereoInvFlip) := by
        filter_upwards [isOpen_ne.mem_nhds hv2_ne] with w hw
        dsimp only [Function.comp_apply]
        change e (Ψ (S.extMap (sphereLocalParam4D θ₂ w, 0))) = e (Ψ (S.extMap (sphereLocalParam4D θ₁ (stereoInvFlip w), 0)))
        have hw_inv : stereoInvFlip w ≠ 0 := by
          intro h0; exact hw ((stereoInvFlip_involutive hw).symm.trans
            (by rw [h0]; ext i; fin_cases i <;> simp [stereoInvFlip]))
        simp only [sphereLocalParam4D, h1, h2, ↓reduceIte]
        rw [← sphereS2HemispherePlus_stereoInvFlip hw_inv, stereoInvFlip_involutive hw]
      have hcd_inv : DifferentiableAt ℝ stereoInvFlip (sphereLocalCoord4D θ₂) :=
        (stereoInvFlip_contDiffAt hv2_ne).differentiableAt (by simp)
      have hbij_inv : Function.Surjective (fderiv ℝ stereoInvFlip (sphereLocalCoord4D θ₂)) := by
        have hv1_ne : v₁ ≠ 0 := by
          intro h0; rw [← hinv_v2] at h0
          exact hv2_ne ((stereoInvFlip_involutive hv2_ne).symm.trans (by rw [h0]; ext i; fin_cases i <;> simp [stereoInvFlip]))
        have hcd_back : DifferentiableAt ℝ stereoInvFlip v₁ := (stereoInvFlip_contDiffAt hv1_ne).differentiableAt (by simp)
        have hcomp_ev : (stereoInvFlip ∘ stereoInvFlip) =ᶠ[𝓝 v₁] id := by
          filter_upwards [isOpen_ne.mem_nhds hv1_ne] with w hw; exact stereoInvFlip_involutive hw
        have hfd_id : (fderiv ℝ stereoInvFlip (sphereLocalCoord4D θ₂)).comp (fderiv ℝ stereoInvFlip v₁) =
            ContinuousLinearMap.id ℝ (Euc 2) := by
          have h1' : HasFDerivAt stereoInvFlip (fderiv ℝ stereoInvFlip (sphereLocalCoord4D θ₂)) (stereoInvFlip v₁) := by
            rw [← hinv_v2, stereoInvFlip_involutive hv2_ne]; exact hcd_inv.hasFDerivAt
          have h2' := (h1'.comp v₁ hcd_back.hasFDerivAt).fderiv
          rw [hcomp_ev.fderiv_eq, fderiv_id] at h2'; exact h2'.symm
        intro x; refine ⟨fderiv ℝ stereoInvFlip v₁ x, ?_⟩
        exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L x) hfd_id
      have hrng : LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) (sphereLocalCoord4D θ₂)).toLinearMap =
          LinearMap.range (fderiv ℝ (e ∘ (Ψ ∘ annularSphereLocalCoreMap4D S θ₁)) v₁).toLinearMap := by
        rw [hev.fderiv_eq, ((by rw [hinv_v2]; exact hdiff₁.hasFDerivAt : HasFDerivAt _ _ (stereoInvFlip (sphereLocalCoord4D θ₂))).comp
          (sphereLocalCoord4D θ₂) hcd_inv.hasFDerivAt).fderiv]
        ext y; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
        constructor
        · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
        · rintro ⟨w, rfl⟩; obtain ⟨u, hu⟩ := hbij_inv w; exact ⟨u, by rw [hu]⟩
      change LinearMap.range (fderiv ℝ (e ∘ f) p).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂) (sphereLocalCoord4D θ₂)).toLinearMap = ⊤
      rw [hrng]; exact hspan
    · have hparam : sphereLocalParam4D θ₁ = sphereLocalParam4D θ₂ := by
        funext w; simp [sphereLocalParam4D, h1, h2]
      have hv_eq : v₁ = sphereLocalCoord4D θ₂ := by
        have h := sphereLocalParam4D_apply_coord θ₂
        rw [← hparam] at h
        have h3 : sphereS2HemisphereMinusOriented v₁ = sphereS2HemisphereMinusOriented (sphereLocalCoord4D θ₂) := by
          simpa [sphereLocalParam4D, h1] using hθ₂_eq.trans h.symm
        have hrec : ∀ u : Euc 2, WithLp.toLp 2
            ![(sphereS2HemisphereMinusOriented u) 0 / (1 - (sphereS2HemisphereMinusOriented u) 2),
              -((sphereS2HemisphereMinusOriented u) 1 / (1 - (sphereS2HemisphereMinusOriented u) 2))] = u := fun u => by
          have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
          have h1u : 1 - (sphereS2HemisphereMinusOriented u) 2 = 2 / (1 + u 0 ^ 2 + (-u 1) ^ 2) := by
            change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) = _; field_simp [hd.ne']; ring
          ext i; fin_cases i
          · change (2 * u 0 / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (1 - (sphereS2HemisphereMinusOriented u) 2) = u 0
            rw [h1u]; field_simp [hd.ne']
          · change -((2 * (-u 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2)) / (1 - (sphereS2HemisphereMinusOriented u) 2)) = u 1
            rw [h1u]; field_simp [hd.ne']
        have := congrArg (fun y : Euc 3 => WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]) h3
        simpa [hrec] using this
      have hmap : annularSphereLocalCoreMap4D (S.compDiffeo Ψ hΨ_sm) θ₂ = Ψ ∘ annularSphereLocalCoreMap4D S θ₁ := by
        funext w; change Ψ (S.extMap (sphereLocalParam4D θ₂ w, 0)) = Ψ (S.extMap (sphereLocalParam4D θ₁ w, 0))
        rw [hparam]
      rw [hmap, ← hv_eq]; exact hspan

private lemma isOpen_sphereLocalBall_A7 (u_x : SphereS2) (r : ℝ) :
    IsOpen {u : SphereS2 | ∃ w ∈ Metric.ball (0 : Euc 2) r,
      sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w) = u.1} := by
  let U_S2 := {u : SphereS2 | ∃ w ∈ Metric.ball (0 : Euc 2) r,
    sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w) = u.1}
  change IsOpen U_S2
  by_cases hpos : 0 ≤ u_x.1 2
  · let V := {u : SphereS2 | -(1 : ℝ) < u.1 2}
    let invS : SphereS2 → Euc 2 := fun u => sphereUPlusVec u.1 - sphereLocalCoord4D u_x
    have hV_op : IsOpen V := isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
    have hinv_c : ContinuousOn invS V :=
      (sphereUPlusVec_contDiffOn.continuousOn.comp continuous_subtype_val.continuousOn
        fun u hu => by change 1 + u.1 2 ≠ 0; linarith [show -(1 : ℝ) < u.1 2 from hu]).sub continuousOn_const
    have hEq : U_S2 = V ∩ invS ⁻¹' Metric.ball (0 : Euc 2) r := by
      ext u; constructor
      · rintro ⟨w, hw, hwu⟩
        have hwu' : sphereS2HemispherePlus (sphereLocalCoord4D u_x + w) = u.1 := by simpa [sphereLocalParam4D, hpos] using hwu
        refine ⟨?_, ?_⟩
        · change -(1 : ℝ) < u.1 2; rw [← hwu']; exact hemispherePlus_coord2_gt_neg_one _
        · change sphereUPlusVec u.1 - sphereLocalCoord4D u_x ∈ Metric.ball 0 r
          rw [← hwu', sphereUPlusVec_hemispherePlus, add_sub_cancel_left]; exact hw
      · rintro ⟨huV, huB⟩
        refine ⟨invS u, huB, ?_⟩
        simp only [sphereLocalParam4D, invS, hpos, ↓reduceIte, add_sub_cancel]
        rw [sphereUPlusVec_eq_sphereUPlus u, sphereS2HemispherePlus_uPlus huV]
    rw [hEq]; exact hinv_c.isOpen_inter_preimage hV_op Metric.isOpen_ball
  · let V := {u : SphereS2 | u.1 2 < 1}
    let invS : SphereS2 → Euc 2 := fun u => WithLp.toLp 2 ![u.1 0 / (1 - u.1 2), -(u.1 1 / (1 - u.1 2))] - sphereLocalCoord4D u_x
    have hV_op : IsOpen V := isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    have hinv_c : ContinuousOn invS V := by
      have h0 : ContinuousOn (fun u : SphereS2 => u.1 0) V := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn
      have h1 : ContinuousOn (fun u : SphereS2 => u.1 1) V := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn
      have h2 : ContinuousOn (fun u : SphereS2 => 1 - u.1 2) V := continuousOn_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn
      have hne : ∀ u ∈ V, 1 - u.1 2 ≠ 0 := fun u hu => by linarith [show u.1 2 < 1 from hu]
      have hpi : ContinuousOn (fun u : SphereS2 => WithLp.toLp 2 ![u.1 0 / (1 - u.1 2), -(u.1 1 / (1 - u.1 2))]) V :=
        (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact h0.div h2 hne
          · exact (h1.div h2 hne).neg) (mapsTo_univ _ _)
      exact hpi.sub continuousOn_const
    have hEq : U_S2 = V ∩ invS ⁻¹' Metric.ball (0 : Euc 2) r := by
      ext u; constructor
      · rintro ⟨w, hw, hwu⟩
        have hwu' : sphereS2HemisphereMinusOriented (sphereLocalCoord4D u_x + w) = u.1 := by simpa [sphereLocalParam4D, hpos] using hwu
        let a := sphereLocalCoord4D u_x + w
        have hda : 0 < 1 + a 0 ^ 2 + (-a 1) ^ 2 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
        refine ⟨?_, ?_⟩
        · change u.1 2 < 1; rw [← hwu']
          change (a 0 ^ 2 + (-a 1) ^ 2 - 1) / (1 + a 0 ^ 2 + (-a 1) ^ 2) < 1; rw [div_lt_one hda]; linarith
        · change WithLp.toLp 2 ![u.1 0 / (1 - u.1 2), -(u.1 1 / (1 - u.1 2))] - sphereLocalCoord4D u_x ∈ Metric.ball 0 r
          have h1u : 1 - u.1 2 = 2 / (1 + a 0 ^ 2 + (-a 1) ^ 2) := by
            rw [← hwu']; change 1 - (a 0 ^ 2 + (-a 1) ^ 2 - 1) / (1 + a 0 ^ 2 + (-a 1) ^ 2) = _; field_simp [hda.ne']; ring
          have hrec : WithLp.toLp 2 ![u.1 0 / (1 - u.1 2), -(u.1 1 / (1 - u.1 2))] = a := by
            ext i; fin_cases i
            · rw [h1u, ← hwu']; change (2 * a 0 / (1 + a 0 ^ 2 + (-a 1) ^ 2)) / (2 / (1 + a 0 ^ 2 + (-a 1) ^ 2)) = a 0
              field_simp [hda.ne']
            · rw [h1u, ← hwu']; change -((2 * (-a 1) / (1 + a 0 ^ 2 + (-a 1) ^ 2)) / (2 / (1 + a 0 ^ 2 + (-a 1) ^ 2))) = a 1
              field_simp [hda.ne']
          rw [hrec]; simp only [a, add_sub_cancel_left]; exact hw
      · rintro ⟨huV, huB⟩
        refine ⟨invS u, huB, ?_⟩
        simp only [sphereLocalParam4D, invS, hpos, ↓reduceIte, add_sub_cancel]
        have hsq : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
          have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
        have hden : (1 : ℝ) - u.1 2 ≠ 0 := by linarith [show u.1 2 < 1 from huV]
        have hden2 : 1 + (u.1 0 / (1 - u.1 2)) ^ 2 + (u.1 1 / (1 - u.1 2)) ^ 2 = 2 / (1 - u.1 2) := by
          field_simp [hden]; nlinarith [hsq]
        ext i; fin_cases i
        · change 2 * (u.1 0 / (1 - u.1 2)) / (1 + (u.1 0 / (1 - u.1 2)) ^ 2 + (-(-(u.1 1 / (1 - u.1 2)))) ^ 2) = u.1 0
          rw [neg_neg, hden2]; field_simp [hden]
        · change 2 * (-(-(u.1 1 / (1 - u.1 2)))) / (1 + (u.1 0 / (1 - u.1 2)) ^ 2 + (-(-(u.1 1 / (1 - u.1 2)))) ^ 2) = u.1 1
          rw [neg_neg, hden2]; field_simp [hden]
        · change ((u.1 0 / (1 - u.1 2)) ^ 2 + (-(-(u.1 1 / (1 - u.1 2)))) ^ 2 - 1) /
            (1 + (u.1 0 / (1 - u.1 2)) ^ 2 + (-(-(u.1 1 / (1 - u.1 2)))) ^ 2) = u.1 2
          rw [neg_neg, hden2]; field_simp [hden]; nlinarith [hsq]
    rw [hEq]; exact hinv_c.isOpen_inter_preimage hV_op Metric.isOpen_ball

set_option maxHeartbeats 800000 in
/-- Local clean bump-shift isotopy at ONE triple point `x = S.core u_x ∈ dp(W) ∩ S.core`. -/
lemma exists_single_dp_clean_isotopy_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : WhitneyDiscCore_A7 ρ_c Φ_col)
    (S : AnnularCInfFramedSphere M ∅) (hS_inj : Function.Injective S.core)
    (u_x : SphereS2)
    (hS_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (S.core u_x) ∘ annularSphereLocalFramedMap4D S u_x)
      (euc2ProdToEuc4 (sphereLocalCoord4D u_x, (0 : Euc 2)))))
    {U_x : Set M} (hUx_open : IsOpen U_x) (hx_Ux : S.core u_x ∈ U_x)
    (hUx_no_otherHit : ∀ p ∈ parabLens2D, ∀ u : SphereS2, W.wCore p = S.core u → S.core u ∈ U_x → S.core u = S.core u_x)
    (hUx_no_otherDP : ∀ p₁ ∈ parabLens2D, ∀ p₂ ∈ parabLens2D, p₁ ≠ p₂ → W.wCore p₁ = W.wCore p₂ →
      W.wCore p₁ ∈ U_x → W.wCore p₁ = S.core u_x)
    (hW_int_x : ∀ p ∈ parabLens2D, W.wCore p = S.core u_x → p ∈ parabLensInt2D)
    (hW_trans_x : ∀ p ∈ parabLens2D, W.wCore p = S.core u_x →
      IsManifoldTransverseAt 4 W.wCore (annularSphereLocalCoreMap4D S u_x) p (sphereLocalCoord4D u_x))
    (hW_S_fin : {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ W.wCore pu.1 = S.core pu.2}.Finite) :
    ∃ (F_x : GlobalIsotopy M) (K_x : Set M),
      IsCompact K_x ∧ K_x ⊆ U_x ∧ S.core u_x ∈ K_x ∧
      (∀ t : unitInterval, ∀ y, y ∉ K_x → F_x.homeo t y = y ∧ (F_x.homeo t).symm y = y) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_x.homeo 1) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_x.homeo 1).symm ∧
      (∀ p ∈ parabLens2D, ∀ u : SphereS2, W.wCore p = F_x.homeo 1 (S.core u) → W.wCore p ∈ K_x →
        p ∈ parabLensInt2D ∧
        (∀ p' ∈ parabLens2D, p' ≠ p → W.wCore p' ≠ W.wCore p) ∧
        ∀ (hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_x.homeo 1)),
          IsManifoldTransverseAt 4 W.wCore (annularSphereLocalCoreMap4D (S.compDiffeo (F_x.homeo 1) hsm) u)
            p (sphereLocalCoord4D u)) ∧
      {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ W.wCore pu.1 = F_x.homeo 1 (S.core pu.2) ∧ W.wCore pu.1 ∈ K_x}.Finite := by
  classical
  let x : M := S.core u_x
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D u_x, (0 : Euc 2))
  let E : Euc4 → M := fun z => annularSphereLocalFramedMap4D S u_x (z₀ + z)
  have hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    (contMDiff_annularSphereLocalFramedMap4D S u_x).comp ((contDiff_const.add contDiff_id).contMDiff)
  have hE_0 : E 0 = x := by
    change annularSphereLocalFramedMap4D S u_x (z₀ + 0) = S.core u_x
    rw [add_zero]; simp only [annularSphereLocalFramedMap4D, annularLocalFramedMap4D, z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact annularLocalCoreMap4D_apply_coord S u_x
  have hE_01 : ∀ w : Euc 2, E (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) =
      annularSphereLocalCoreMap4D S u_x (sphereLocalCoord4D u_x + w) := fun w => by
    change S.extMap (sphereLocalParam4D u_x (euc4ToEuc2Prod (z₀ + WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0])).1,
      (euc4ToEuc2Prod (z₀ + WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0])).2) =
      S.extMap (sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w), 0)
    have h1 : (euc4ToEuc2Prod (z₀ + WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0])).1 = sphereLocalCoord4D u_x + w := by
      ext i; fin_cases i <;> simp [euc4ToEuc2Prod, z₀, euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (z₀ + WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0])).2 = 0 := by
      ext i; fin_cases i <;> simp [euc4ToEuc2Prod, z₀, euc2ProdToEuc4]
    rw [h1, h2]
  -- Step 1: Extract a smooth open embedding ball `ball 0 (2 * R₁)` for `E` inside `U_x`!
  let c₀ := chartAt Euc4 x
  have hE_cd0 : ContDiffAt ℝ ∞ (c₀ ∘ E) 0 := by
    have h1 : ContDiffAt ℝ ∞ (c₀ ∘ annularSphereLocalFramedMap4D S u_x) (z₀ + 0) := by
      simpa [z₀, c₀, x, add_zero] using contDiffAt_chart_annularLocalFramedMap4D S u_x
    have h2 : ContDiffAt ℝ ∞ (fun z : Euc4 => z₀ + z) 0 := (contDiff_const.add contDiff_id).contDiffAt
    exact h1.comp (0 : Euc4) h2
  have hE_bij0 : Function.Bijective (fderiv ℝ (c₀ ∘ E) 0) := by
    have h1 : ContDiffAt ℝ ∞ (c₀ ∘ annularSphereLocalFramedMap4D S u_x) (z₀ + 0) := by
      simpa [z₀, c₀, x, add_zero] using contDiffAt_chart_annularLocalFramedMap4D S u_x
    have h2 : HasFDerivAt (fun z : Euc4 => z₀ + z) (ContinuousLinearMap.id ℝ Euc4) 0 :=
      (hasFDerivAt_id (0 : Euc4)).const_add z₀
    have h3 : fderiv ℝ (c₀ ∘ E) 0 = fderiv ℝ (c₀ ∘ annularSphereLocalFramedMap4D S u_x) z₀ := by
      have hc := ((h1.differentiableAt (by simp)).hasFDerivAt.comp (0 : Euc4) h2).fderiv
      simpa [E, Function.comp_def, c₀, x, add_zero, ContinuousLinearMap.comp_id] using hc
    rw [h3]; exact hS_bij
  let L0 : Euc4 ≃L[ℝ] Euc4 := (LinearEquiv.ofBijective (fderiv ℝ (c₀ ∘ E) 0).toLinearMap hE_bij0).toContinuousLinearEquiv
  have hfd0 : HasFDerivAt (c₀ ∘ E) (L0 : Euc4 →L[ℝ] Euc4) 0 := by
    have hEq : (L0 : Euc4 →L[ℝ] Euc4) = fderiv ℝ (c₀ ∘ E) 0 := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hE_cd0.differentiableAt (by simp)).hasFDerivAt
  let ph := hE_cd0.toOpenPartialHomeomorph (c₀ ∘ E) hfd0 (by simp)
  have h0_src : (0 : Euc4) ∈ ph.source := hE_cd0.mem_toOpenPartialHomeomorph_source hfd0 (by simp)
  have hph_coe : ∀ z, ph z = (c₀ ∘ E) z := fun z => congrFun (hE_cd0.toOpenPartialHomeomorph_coe hfd0 (by simp)) z
  -- Open neighborhood where `E z ∈ c₀.source ∩ U_x`, `z ∈ ph.source`, and `fderiv (c₀ ∘ E) z` is bijective!
  have hdet_cont : ContinuousOn (fun z : Euc4 => LinearMap.det (fderiv ℝ (c₀ ∘ E) z).toLinearMap) (E ⁻¹' c₀.source) := by
    have hcd_on : ContDiffOn ℝ ∞ (c₀ ∘ E) (E ⁻¹' c₀.source) := contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp hE_sm.contMDiffOn fun _ hz => hz
    have hfd_cont := hcd_on.continuousOn_fderiv_of_isOpen (c₀.open_source.preimage hE_sm.continuous) (by simp)
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    have hEq : (fun z : Euc4 => LinearMap.det (fderiv ℝ (c₀ ∘ E) z).toLinearMap) =
        fun z => Matrix.det (LinearMap.toMatrix b4.toBasis b4.toBasis (fderiv ℝ (c₀ ∘ E) z).toLinearMap) := by
      funext z; rw [LinearMap.det_toMatrix]
    rw [hEq]; simp_rw [Matrix.det_apply]
    refine continuousOn_finsetSum _ fun π _ => (continuousOn_finsetProd _ fun i _ => ?_).const_smul _
    have hentry : (fun z : Euc4 => (LinearMap.toMatrix b4.toBasis b4.toBasis (fderiv ℝ (c₀ ∘ E) z).toLinearMap) (π i) i) =
        fun z => (fderiv ℝ (c₀ ∘ E) z (b4.toBasis i)) (π i) := by funext z; rw [LinearMap.toMatrix_apply]; rfl
    rw [hentry]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (π i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ Euc4 (b4.toBasis i)).continuous)).comp_continuousOn hfd_cont
  have hdet0 : LinearMap.det (fderiv ℝ (c₀ ∘ E) 0).toLinearMap ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (L0.symm.toLinearMap.comp (fderiv ℝ (c₀ ∘ E) 0).toLinearMap) = 1 := by
      rw [show L0.symm.toLinearMap.comp (fderiv ℝ (c₀ ∘ E) 0).toLinearMap = LinearMap.id from
        LinearMap.ext L0.left_inv, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1; exact zero_ne_one h1
  let U_emb : Set Euc4 := (E ⁻¹' (c₀.source ∩ U_x)) ∩ ph.source ∩
    (fun z : Euc4 => LinearMap.det (fderiv ℝ (c₀ ∘ E) z).toLinearMap) ⁻¹' {0}ᶜ
  have hUemb_open : IsOpen U_emb := by
    have h1 : IsOpen (E ⁻¹' (c₀.source ∩ U_x)) := (c₀.open_source.inter hUx_open).preimage hE_sm.continuous
    have h2 : IsOpen ((E ⁻¹' c₀.source) ∩ (fun z => LinearMap.det (fderiv ℝ (c₀ ∘ E) z).toLinearMap) ⁻¹' {0}ᶜ) :=
      hdet_cont.isOpen_inter_preimage (c₀.open_source.preimage hE_sm.continuous) isOpen_ne
    have hEq : U_emb = (E ⁻¹' (c₀.source ∩ U_x)) ∩ ph.source ∩
        ((E ⁻¹' c₀.source) ∩ (fun z => LinearMap.det (fderiv ℝ (c₀ ∘ E) z).toLinearMap) ⁻¹' {0}ᶜ) := by
      ext z; simp only [U_emb, mem_inter_iff, mem_preimage]; tauto
    rw [hEq]; exact (h1.inter ph.open_source).inter h2
  have h0_Uemb : (0 : Euc4) ∈ U_emb :=
    ⟨⟨by change E 0 ∈ c₀.source ∩ U_x; rw [hE_0]; exact ⟨mem_chart_source Euc4 x, hx_Ux⟩, h0_src⟩, hdet0⟩
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.isOpen_iff.mp hUemb_open 0 h0_Uemb
  have hE_inj_R0 : Set.InjOn E (Metric.ball (0 : Euc4) R₀) := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := (hR₀_sub hz₁).1.2; have h2 := (hR₀_sub hz₂).1.2
    exact ph.injOn h1 h2 (by rw [hph_coe, hph_coe]; exact congrArg c₀ hEq)
  have hE_bij_R0 : ∀ z ∈ Metric.ball (0 : Euc4) R₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    intro z hz
    have hzU := hR₀_sub hz
    have hbij_c0 : Function.Bijective (fderiv ℝ (c₀ ∘ E) z) := bijective_of_det_ne_zero_A7 hzU.2
    have hc_tr : ContDiffAt ℝ ∞ (chartAt Euc4 (E z) ∘ c₀.symm) (c₀ (E z)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E z)) (c₀.symm (c₀ (E z))) := by
        rw [c₀.left_inv hzU.1.1.1]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₀.symm (c₀ (E z)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (c₀.map_source hzU.1.1.1)
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)
    have hc_tr_back : ContDiffAt ℝ ∞ (c₀ ∘ (chartAt Euc4 (E z)).symm) (chartAt Euc4 (E z) (E z)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₀ ((chartAt Euc4 (E z)).symm (chartAt Euc4 (E z) (E z))) := by
        rw [(chartAt Euc4 (E z)).left_inv (mem_chart_source Euc4 _)]
        exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hzU.1.1.1
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (E z)).symm (chartAt Euc4 (E z) (E z)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
          ((chartAt Euc4 (E z)).map_source (mem_chart_source Euc4 _))
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)
    have htr_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ c₀.symm) (c₀ (E z))) := by
      have h1 := (hc_tr.differentiableAt (by simp)).hasFDerivAt
      have h2 := (hc_tr_back.differentiableAt (by simp)).hasFDerivAt
      have hev1 : ((c₀ ∘ (chartAt Euc4 (E z)).symm) ∘ (chartAt Euc4 (E z) ∘ c₀.symm)) =ᶠ[𝓝 (c₀ (E z))] id := by
        have hopen : IsOpen (c₀.target ∩ c₀.symm ⁻¹' (chartAt Euc4 (E z)).source) :=
          c₀.continuousOn_symm.isOpen_inter_preimage c₀.open_target (chartAt Euc4 (E z)).open_source
        have hmem_src : c₀ (E z) ∈ c₀.symm ⁻¹' (chartAt Euc4 (E z)).source := by
          change c₀.symm (c₀ (E z)) ∈ (chartAt Euc4 (E z)).source
          rw [c₀.left_inv hzU.1.1.1]; exact mem_chart_source Euc4 _
        filter_upwards [hopen.mem_nhds ⟨c₀.map_source hzU.1.1.1, hmem_src⟩] with w hw
        change c₀ ((chartAt Euc4 (E z)).symm (chartAt Euc4 (E z) (c₀.symm w))) = w
        rw [(chartAt Euc4 (E z)).left_inv hw.2, c₀.right_inv hw.1]
      have h2' : HasFDerivAt (c₀ ∘ (chartAt Euc4 (E z)).symm)
          (fderiv ℝ (c₀ ∘ (chartAt Euc4 (E z)).symm) (chartAt Euc4 (E z) (E z)))
          ((chartAt Euc4 (E z) ∘ c₀.symm) (c₀ (E z))) := by
        have heq : (chartAt Euc4 (E z) ∘ c₀.symm) (c₀ (E z)) = chartAt Euc4 (E z) (E z) := by
          change chartAt Euc4 (E z) (c₀.symm (c₀ (E z))) = _; rw [c₀.left_inv hzU.1.1.1]
        rw [heq]; exact h2
      have hcomp := (h2'.comp (c₀ (E z)) h1).fderiv
      rw [hev1.fderiv_eq, fderiv_id] at hcomp
      have hinj : Function.Injective (fderiv ℝ (chartAt Euc4 (E z) ∘ c₀.symm) (c₀ (E z))) := fun a b hab => by
        have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
        have h' := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
        rw [h, hab, ← h']
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev : (chartAt Euc4 (E z) ∘ E) =ᶠ[𝓝 z] ((chartAt Euc4 (E z) ∘ c₀.symm) ∘ (c₀ ∘ E)) := by
      filter_upwards [(c₀.open_source.preimage hE_sm.continuous).mem_nhds hzU.1.1.1] with w hw
      change chartAt Euc4 (E z) (E w) = chartAt Euc4 (E z) (c₀.symm (c₀ (E w)))
      rw [c₀.left_inv hw]
    have hE_c0_diff : DifferentiableAt ℝ (c₀ ∘ E) z :=
      (contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
        hzU.1.1.1).comp z hE_sm.contMDiffAt)).differentiableAt (by simp)
    rw [hev.fderiv_eq, ((hc_tr.differentiableAt (by simp)).hasFDerivAt.comp z hE_c0_diff.hasFDerivAt).fderiv]
    exact htr_bij.comp hbij_c0
  -- Maximal-atlas chart `e_E : OpenPartialHomeomorph M Euc4` on `E '' ball 0 R₀`!
  obtain ⟨e_E, heE_max, heE_src, _, _, hEinv_l⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hE_sm.contMDiffOn hE_inj_R0 hE_bij_R0
  -- Step 2: Restrict `R₁ < R₀` so `S.core` meets `E '' closedBall 0 R₁` ONLY inside `E '' {(w 0, w 1, 0, 0) | ‖w‖ < R₀ / 2}`!
  let U_S2 : Set SphereS2 := {u : SphereS2 | ∃ w ∈ Metric.ball (0 : Euc 2) (R₀ / 4), sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w) = u.1}
  have hUS2_open : IsOpen U_S2 := isOpen_sphereLocalBall_A7 u_x (R₀ / 4)
  have hu_x_US2 : u_x ∈ U_S2 := ⟨0, Metric.mem_ball_self (by positivity), by rw [add_zero]; exact sphereLocalParam4D_apply_coord u_x⟩
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hSout_cl : IsClosed (S.core '' U_S2ᶜ) := (hUS2_open.isClosed_compl.isCompact.image S.core.continuous).isClosed
  have hx_not_Sout : x ∉ S.core '' U_S2ᶜ := by
    rintro ⟨u, hu, huEq⟩; exact hu (hS_inj huEq ▸ hu_x_US2)
  obtain ⟨R₁, hR₁_pos, hR₁_sub⟩ := Metric.isOpen_iff.mp ((hSout_cl.isOpen_compl).preimage hE_sm.continuous) 0
    (by change E 0 ∉ _; rw [hE_0]; exact hx_not_Sout)
  let R₂ : ℝ := min (R₀ / 2) (R₁ / 2)
  have hR₂_pos : 0 < R₂ := lt_min (by positivity) (by positivity)
  -- Step 3: For each of the FINITELY MANY `p ∈ P_x := {p ∈ parabLens2D | W.wCore p = x}`, apply 2D IFT to `π_23(q)`!
  let P_x : Set (Euc 2) := {p : Euc 2 | p ∈ parabLens2D ∧ W.wCore p = x}
  have hPx_fin : P_x.Finite := by
    refine (hW_S_fin.image Prod.fst).subset ?_
    rintro p ⟨hpL, hpEq⟩; exact ⟨(p, u_x), ⟨hpL, hpEq⟩, rfl⟩
  have hbranch : ∀ p ∈ P_x, ∃ (r_p : ℝ),
      0 < r_p ∧ Metric.ball p r_p ⊆ parabLensInt2D ∧
      W.wCore '' Metric.closedBall p r_p ⊆ E '' Metric.ball (0 : Euc4) R₂ ∧
      Set.InjOn (fun q : Euc 2 => WithLp.toLp 2 ![(e_E (W.wCore q)) 2, (e_E (W.wCore q)) 3]) (Metric.closedBall p r_p) ∧
      ∀ q ∈ Metric.ball p r_p,
        Function.Bijective (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![(e_E (W.wCore w)) 2, (e_E (W.wCore w)) 3]) q) := by
    intro p ⟨hpL, hpEq⟩
    have hp_int : p ∈ parabLensInt2D := hW_int_x p hpL hpEq
    have hU_W_open : IsOpen (parabLensInt2D ∩ W.wCore ⁻¹' (E '' Metric.ball (0 : Euc4) R₂)) := by
      have hW_cont : ContinuousOn W.wCore parabLensInt2D :=
        (W.contMDiffOn_Ψ.continuousOn.comp euc2_core_to_euc4_cd_clean_A7.continuous.continuousOn fun q hq =>
          Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hq.1.le, hq.2.1.le, hq.2.2.le⟩)
      have hER2_open : IsOpen (E '' Metric.ball (0 : Euc4) R₂) := by
        have hEq : E '' Metric.ball (0 : Euc4) R₂ = e_E.source ∩ e_E ⁻¹' Metric.ball (0 : Euc4) R₂ := by
          ext y; constructor
          · rintro ⟨z, hz, rfl⟩
            have hz0 : z ∈ Metric.ball (0 : Euc4) R₀ := Metric.ball_subset_ball (by linarith [min_le_left (R₀ / 2) (R₁ / 2)]) hz
            exact ⟨by rw [heE_src]; exact ⟨z, hz0, rfl⟩, by show e_E (E z) ∈ Metric.ball (0 : Euc4) R₂; rw [hEinv_l z hz0]; exact hz⟩
          · rintro ⟨hy, hinv⟩
            have hy' := hy; rw [heE_src] at hy'
            rcases hy' with ⟨z, hz0, rfl⟩
            rw [mem_preimage, hEinv_l z hz0] at hinv
            exact ⟨z, hinv, rfl⟩
        rw [hEq]; exact e_E.continuousOn_toFun.isOpen_inter_preimage e_E.open_source Metric.isOpen_ball
      exact hW_cont.isOpen_inter_preimage isOpen_parabLensInt2D hER2_open
    have hp_UW : p ∈ parabLensInt2D ∩ W.wCore ⁻¹' (E '' Metric.ball (0 : Euc4) R₂) :=
      ⟨hp_int, ⟨0, Metric.mem_ball_self hR₂_pos, hE_0.trans hpEq.symm⟩⟩
    obtain ⟨r_init, hrinit_pos, hrinit_sub⟩ := Metric.isOpen_iff.mp hU_W_open p hp_UW
    let U_W := Metric.ball p r_init
    have hUW_sub_src : W.wCore '' U_W ⊆ e_E.source := by
      rintro _ ⟨q, hq, rfl⟩
      rcases (hrinit_sub hq).2 with ⟨z, hz, hzeq⟩
      rw [heE_src]; exact ⟨z, Metric.ball_subset_ball (by linarith [min_le_left (R₀ / 2) (R₁ / 2)]) hz, hzeq⟩
    have hW_cd_on : ContDiffOn ℝ ∞ (e_E ∘ W.wCore) U_W := contMDiffOn_iff_contDiffOn.mp <| by
      refine (contMDiffOn_of_mem_maximalAtlas heE_max).comp ?_ (fun q hq => hUW_sub_src ⟨q, hq, rfl⟩)
      exact W.contMDiffOn_Ψ.comp euc2_core_to_euc4_cd_clean_A7.contMDiff.contMDiffOn fun q hq =>
        Metric.self_subset_thickening W.hrW_pos parabLens4D
          ⟨rfl, rfl, (hrinit_sub hq).1.1.le, (hrinit_sub hq).1.2.1.le, (hrinit_sub hq).1.2.2.le⟩
    let π₂₃ : Euc 2 → Euc 2 := fun q => WithLp.toLp 2 ![(e_E (W.wCore q)) 2, (e_E (W.wCore q)) 3]
    have hπ_cd_on : ContDiffOn ℝ ∞ π₂₃ U_W := by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hW_cd_on
      have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hW_cd_on
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
        (contDiffOn_pi.mpr fun k => by fin_cases k; exact h2; exact h3)
    have hW_eE_p : e_E (W.wCore p) = 0 := by
      rw [hpEq, ← hE_0]; exact hEinv_l 0 (Metric.mem_ball_self hR₀_pos)
    have hπ_zero : π₂₃ p = 0 := by ext i; fin_cases i <;> simp [π₂₃, hW_eE_p]
    -- Transversality in chart `e_E` gives `Function.Bijective (fderiv ℝ π₂₃ p)`!
    have htr_eE : LinearMap.range (fderiv ℝ (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) 0).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e_E ∘ W.wCore) p).toLinearMap = ⊤ := by
      have hS_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (annularSphereLocalCoreMap4D S u_x) (sphereLocalCoord4D u_x) :=
        (contMDiff_annularSphereLocalCoreMap4D S u_x).contMDiffAt
      have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p :=
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hpL.1, hpL.2.1, hpL.2.2⟩))).comp p
          euc2_core_to_euc4_cd_clean_A7.contMDiff.contMDiffAt
      have hEq' : annularSphereLocalCoreMap4D S u_x (sphereLocalCoord4D u_x) = W.wCore p := by
        change annularLocalCoreMap4D S u_x (sphereLocalCoord4D u_x) = W.wCore p
        rw [annularLocalCoreMap4D_apply_coord, hpEq]
      have htr_sw : IsManifoldTransverseAt 4 (annularSphereLocalCoreMap4D S u_x) W.wCore (sphereLocalCoord4D u_x) p :=
        fun h => by
          have hs := hW_trans_x p hpL hpEq h.symm
          change LinearMap.range _ ⊔ LinearMap.range _ = ⊤ at hs ⊢
          rw [h, sup_comm]; exact hs
      have hT_cd : ContDiffAt ℝ ∞ (fun w : Euc 2 => sphereLocalCoord4D u_x + w) 0 :=
        (contDiff_const.add contDiff_id).contDiffAt
      have hT_bij : Function.Bijective (fderiv ℝ (fun w : Euc 2 => sphereLocalCoord4D u_x + w) 0) := by
        have hfd : HasFDerivAt (fun w : Euc 2 => sphereLocalCoord4D u_x + w) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
          (hasFDerivAt_id (0 : Euc 2)).const_add (sphereLocalCoord4D u_x)
        rw [hfd.fderiv]; exact Function.bijective_id
      have htr1 := transverse_in_chart_of_IsManifoldTransverseAt hS_sm hW_sm hEq' htr_sw heE_max
        (hEq' ▸ hUW_sub_src ⟨p, Metric.mem_ball_self hrinit_pos, rfl⟩) (add_zero (sphereLocalCoord4D u_x)) hT_cd hT_bij
      have hev_01 : (e_E ∘ annularSphereLocalCoreMap4D S u_x ∘ fun w : Euc 2 => sphereLocalCoord4D u_x + w) =ᶠ[𝓝 (0 : Euc 2)]
          (fun w : Euc 2 => WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀_pos)] with w hw
        dsimp only [Function.comp_apply]
        rw [← hE_01 w]
        have hw4 : WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] ∈ Metric.ball (0 : Euc4) R₀ := by
          rw [mem_ball_zero_iff] at hw ⊢
          have hsq : ‖(WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] : Euc4)‖ ^ 2 = ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] : Euc4), norm_nonneg w]
        exact hEinv_l _ hw4
      rw [hev_01.fderiv_eq] at htr1; exact htr1
    have hπ_bij : Function.Bijective (fderiv ℝ π₂₃ p) :=
      bijective_proj23_of_transverse_01 ((hW_cd_on.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrinit_pos))).differentiableAt (by simp)) htr_eE
    obtain ⟨r_p1, r_v, u_inv, hrp1_pos, hrp1_le, hrv_pos, _, _, _, _, _, hπ_inj, _, _⟩ :=
      exists_local_inverse_2d_with_const_det_sign (half_pos hrinit_pos) Metric.isOpen_ball (Metric.mem_ball_self hrinit_pos)
        hπ_cd_on hπ_zero hπ_bij
    -- Shrink `r_p ≤ r_p1` so `det (fderiv π₂₃ q) ≠ 0` on `ball p r_p`!
    have hdetπ_cont : ContinuousOn (fun q : Euc 2 => LinearMap.det (fderiv ℝ π₂₃ q).toLinearMap) U_W := by
      have hfd_cont := hπ_cd_on.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
      let b2 := EuclideanSpace.basisFun (Fin 2) ℝ
      have hEq : (fun q : Euc 2 => LinearMap.det (fderiv ℝ π₂₃ q).toLinearMap) =
          fun q => Matrix.det (LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ π₂₃ q).toLinearMap) := by
        funext q; rw [LinearMap.det_toMatrix]
      rw [hEq]; simp_rw [Matrix.det_apply]
      refine continuousOn_finsetSum _ fun π _ => (continuousOn_finsetProd _ fun i _ => ?_).const_smul _
      have hentry : (fun q : Euc 2 => (LinearMap.toMatrix b2.toBasis b2.toBasis (fderiv ℝ π₂₃ q).toLinearMap) (π i) i) =
          fun q => (fderiv ℝ π₂₃ q (b2.toBasis i)) (π i) := by funext q; rw [LinearMap.toMatrix_apply]; rfl
      rw [hentry]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (π i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Euc 2) (b2.toBasis i)).continuous)).comp_continuousOn hfd_cont
    have hdetπ_p : LinearMap.det (fderiv ℝ π₂₃ p).toLinearMap ≠ 0 := by
      intro h0
      let eL := LinearEquiv.ofBijective (fderiv ℝ π₂₃ p).toLinearMap hπ_bij
      have h1 : LinearMap.det (eL.symm.toLinearMap.comp (fderiv ℝ π₂₃ p).toLinearMap) = 1 := by
        rw [show eL.symm.toLinearMap.comp (fderiv ℝ π₂₃ p).toLinearMap = LinearMap.id from LinearMap.ext eL.left_inv, LinearMap.det_id]
      rw [LinearMap.det_comp, h0, mul_zero] at h1; exact zero_ne_one h1
    have hUdet_open : IsOpen (U_W ∩ (fun q => LinearMap.det (fderiv ℝ π₂₃ q).toLinearMap) ⁻¹' {0}ᶜ) :=
      hdetπ_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_ne
    obtain ⟨r_det, hrdet_pos, hrdet_sub⟩ := Metric.isOpen_iff.mp hUdet_open p ⟨Metric.mem_ball_self hrinit_pos, hdetπ_p⟩
    let r_p : ℝ := min r_p1 (min r_det (r_init / 2))
    have hrp_pos : 0 < r_p := lt_min hrp1_pos (lt_min hrdet_pos (half_pos hrinit_pos))
    have hcb_sub_UW : Metric.closedBall p r_p ⊆ U_W := fun q hq => by
      have h1 : dist q p ≤ r_init / 2 := (mem_closedBall.mp hq).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact Metric.mem_ball.mpr (by linarith)
    refine ⟨r_p, hrp_pos, fun q hq => (hrinit_sub (hcb_sub_UW (Metric.ball_subset_closedBall hq))).1,
      fun _ hy => by rcases hy with ⟨q, hq, rfl⟩; exact (hrinit_sub (hcb_sub_UW hq)).2,
      hπ_inj.mono (Metric.closedBall_subset_closedBall (min_le_left _ _)), fun q hq => ?_⟩
    have hdet_q : LinearMap.det (fderiv ℝ π₂₃ q).toLinearMap ≠ 0 :=
      (hrdet_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)).2
    exact bijective_of_det_ne_zero_A7 hdet_q
  -- Choose `r_p` for each `p ∈ P_x.toFinset`, set `V_union := ⋃ p ∈ P_x, ball p (r_p p)`!
  let P_fin : Finset (Euc 2) := hPx_fin.toFinset
  have hbr_choose (p : P_fin) := hbranch p.1 (hPx_fin.mem_toFinset.mp p.2)
  let r_p (p : P_fin) : ℝ := Classical.choose (hbr_choose p)
  have hrp_spec (p : P_fin) := Classical.choose_spec (hbr_choose p)
  let V_union : Set (Euc 2) := ⋃ p : P_fin, Metric.ball p.1 (r_p p)
  have hVunion_open : IsOpen V_union := isOpen_iUnion fun _ => Metric.isOpen_ball
  let K_rem : Set (Euc 2) := parabLens2D \ V_union
  have hKrem_cpt : IsCompact K_rem := isCompact_parabLens2D.diff hVunion_open
  have hW_Krem_cl : IsClosed (W.wCore '' K_rem) :=
    (hKrem_cpt.image_of_continuousOn (W.contMDiffOn_Ψ.continuousOn.comp euc2_core_to_euc4_cd_clean_A7.continuous.continuousOn
      fun q hq => Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hq.1.1, hq.1.2.1, hq.1.2.2⟩)).isClosed
  have hx_not_Krem : x ∉ W.wCore '' K_rem := by
    rintro ⟨q, ⟨hqL, hq_notV⟩, hqEq⟩
    have hqP : q ∈ P_fin := hPx_fin.mem_toFinset.mpr ⟨hqL, hqEq⟩
    exact hq_notV (mem_iUnion.mpr ⟨⟨q, hqP⟩, Metric.mem_ball_self (hrp_spec ⟨q, hqP⟩).1⟩)
  -- Step 4: Choose `R_x ∈ (0, R₂]` so `E '' closedBall 0 R_x` avoids `W.wCore '' K_rem`!
  obtain ⟨R₃, hR₃_pos, hR₃_sub⟩ := Metric.isOpen_iff.mp (hW_Krem_cl.isOpen_compl.preimage hE_sm.continuous) 0
    (by change E 0 ∉ _; rw [hE_0]; exact hx_not_Krem)
  let R_x : ℝ := min R₂ (R₃ / 2)
  have hRx_pos : 0 < R_x := lt_min hR₂_pos (half_pos hR₃_pos)
  have hRx_le_R2 : R_x ≤ R₂ := min_le_left _ _
  have hRx_lt_R0 : R_x < R₀ := hRx_le_R2.trans_lt (by linarith [min_le_left (R₀ / 2) (R₁ / 2)])
  have hRx_lt_R1 : R_x < R₁ := hRx_le_R2.trans_lt (by linarith [min_le_right (R₀ / 2) (R₁ / 2)])
  have hRx_disj_Krem : Disjoint (E '' Metric.closedBall (0 : Euc4) R_x) (W.wCore '' K_rem) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    have hz3 : z ∈ Metric.ball (0 : Euc4) R₃ := mem_ball_zero_iff.mpr <|
      (mem_closedBall_zero_iff.mp hz).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    exact hR₃_sub hz3 hmem
  -- Step 5: Annulus avoidance — compact annulus `R_x / 6 ≤ ‖w‖ ≤ R_x / 2` in `{z₂ = z₃ = 0}` avoids `W.wCore '' parabLens2D`!
  let Ann : Set Euc4 := {z : Euc4 | z 2 = 0 ∧ z 3 = 0 ∧ R_x / 6 ≤ ‖z‖ ∧ ‖z‖ ≤ R_x / 2}
  have hAnn_cpt : IsCompact Ann := by
    refine (isCompact_closedBall (0 : Euc4) (R_x / 2)).of_isClosed_subset ?_ (fun z hz => mem_closedBall_zero_iff.mpr hz.2.2.2)
    have hc1 : IsClosed {z : Euc4 | z 2 = 0} := isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous continuous_const
    have hc2 : IsClosed {z : Euc4 | z 3 = 0} := isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous continuous_const
    have hc3 : IsClosed {z : Euc4 | R_x / 6 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hc4 : IsClosed {z : Euc4 | ‖z‖ ≤ R_x / 2} := isClosed_le continuous_norm continuous_const
    exact hc1.inter (hc2.inter (hc3.inter hc4))
  have hW_cpt : IsCompact (W.wCore '' parabLens2D) :=
    isCompact_parabLens2D.image_of_continuousOn (W.contMDiffOn_Ψ.continuousOn.comp euc2_core_to_euc4_cd_clean_A7.continuous.continuousOn
      fun q hq => Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hq.1, hq.2.1, hq.2.2⟩)
  have hAnn_sub_compl : Ann ⊆ E ⁻¹' (W.wCore '' parabLens2D)ᶜ := by
    rintro z ⟨hz2, hz3, hge, hle⟩ ⟨q, hqL, hqEq⟩
    let w : Euc 2 := WithLp.toLp 2 ![z 0, z 1]
    have hz_eq : z = WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] := by ext k; fin_cases k <;> simp [w, hz2, hz3]
    have hEz_S : E z = S.core ⟨sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w), sphereLocalParam4D_mem_sphere _ _⟩ := by
      rw [hz_eq, hE_01 w]
      exact S.extMap_eq ⟨sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w), sphereLocalParam4D_mem_sphere _ _⟩
        ⟨0, mem_closedBall_self zero_le_one⟩
    have hEz_Ux : E z ∈ U_x := (hR₀_sub (mem_ball_zero_iff.mpr (by linarith))).1.1.2
    have hEz_eq_x : E z = x := hEz_S.trans (hUx_no_otherHit q hqL _ (hqEq.trans hEz_S) (hEz_S ▸ hEz_Ux))
    have hz_eq_0 : z = 0 := hE_inj_R0 (mem_ball_zero_iff.mpr (by linarith)) (Metric.mem_ball_self hR₀_pos) (hEz_eq_x.trans hE_0.symm)
    rw [hz_eq_0, norm_zero] at hge; linarith
  obtain ⟨δ_ann, hδann_pos, hδann_sub⟩ := hAnn_cpt.exists_thickening_subset_open
    (hW_cpt.isClosed.isOpen_compl.preimage hE_sm.continuous) hAnn_sub_compl
  -- Step 6: Build the bump-shift isotopy with `0 < ε ≤ min ε_max (min (δ_ann / 2) (R_x / 6))` and lift along `E`!
  obtain ⟨ε_max, hεmax_pos, hA_ex⟩ := exists_bumpShiftAmbientIsotopy_A7 hRx_pos
  let ε : ℝ := min ε_max (min (δ_ann / 2) (R_x / 6))
  have hε_pos : 0 < ε := lt_min hεmax_pos (lt_min (half_pos hδann_pos) (by positivity))
  obtain ⟨A, hA_eq, hA_supp, hA_inner, hA1_cd, hA1_symm_cd⟩ := hA_ex hε_pos.le (min_le_left _ _)
  obtain ⟨F_x, hFx_sm, hFx_symm_sm, hFx_on, hFx_out⟩ :=
    lift_isotopy_along_embedding_4d_A7 Metric.isOpen_ball (R := R_x / 2) (R_big := R_x)
      (half_pos hRx_pos) (by linarith) (Metric.closedBall_subset_ball hRx_lt_R0)
      hE_sm.contMDiffOn hE_inj_R0 hE_bij_R0 A hA_supp hA1_cd hA1_symm_cd
  let K_x : Set M := E '' Metric.closedBall (0 : Euc4) (R_x / 2)
  have hKx_cpt : IsCompact K_x := (isCompact_closedBall (0 : Euc4) (R_x / 2)).image hE_sm.continuous
  have hKx_Ux : K_x ⊆ U_x := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hR₀_sub (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt (by linarith)))).1.1.2
  have hx_Kx : x ∈ K_x := ⟨0, Metric.mem_closedBall_self (half_pos hRx_pos).le, hE_0⟩
  -- Key characterization of ANY hit `W.wCore q = F_x.homeo 1 (S.core u) ∈ K_x`!
  have hhit_char : ∀ q ∈ parabLens2D, ∀ u : SphereS2, W.wCore q = F_x.homeo 1 (S.core u) → W.wCore q ∈ K_x →
      ∃ (w : Euc 2) (p : P_fin),
        ‖w‖ < R_x / 6 ∧
        S.core u = annularSphereLocalCoreMap4D S u_x (sphereLocalCoord4D u_x + w) ∧
        W.wCore q = E (WithLp.toLp 2 ![w 0, w 1, ε, 0]) ∧
        q ∈ Metric.ball p.1 (r_p p) := by
    intro q hqL u hEq hInK
    have hSu_inK : S.core u ∈ K_x := by
      by_contra hnot
      rw [(hFx_out 1 (S.core u) hnot).1] at hEq; exact hnot (hEq ▸ hInK)
    rcases hSu_inK with ⟨z_u, hzu_cb, hzu_eq⟩
    -- `S.core u ∈ E '' closedBall 0 (R_x / 2) ⊆ E '' ball 0 R₁`, hence `u ∈ U_S2`!
    have hu_US2 : u ∈ U_S2 := by
      by_contra hnot
      have hzu1 : z_u ∈ Metric.ball (0 : Euc4) R₁ := mem_ball_zero_iff.mpr <|
        (mem_closedBall_zero_iff.mp hzu_cb).trans_lt (by linarith)
      exact hR₁_sub hzu1 ⟨u, hnot, hzu_eq.symm⟩
    rcases hu_US2 with ⟨w, hw_ball, hwu_eq⟩
    have hEw_eq : E (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0]) = S.core u := by
      rw [hE_01 w]
      have h1 : annularSphereLocalCoreMap4D S u_x (sphereLocalCoord4D u_x + w) =
          S.core ⟨sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w), sphereLocalParam4D_mem_sphere _ _⟩ :=
        S.extMap_eq ⟨sphereLocalParam4D u_x (sphereLocalCoord4D u_x + w), sphereLocalParam4D_mem_sphere _ _⟩
          ⟨0, mem_closedBall_self zero_le_one⟩
      rw [h1]; congr 1; exact Subtype.ext hwu_eq
    have hw_in_R0 : WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] ∈ Metric.ball (0 : Euc4) R₀ := by
      rw [mem_ball_zero_iff] at hw_ball ⊢
      have hsq : ‖(WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] : Euc4)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] : Euc4), norm_nonneg w]
    have hzu_eq_w : z_u = WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] :=
      hE_inj_R0 (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hzu_cb).trans_lt (by linarith)))
        hw_in_R0 (hzu_eq.trans hEw_eq.symm)
    have hw_norm_eq : ‖z_u‖ = ‖w‖ := by
      rw [hzu_eq_w]
      have hsq : ‖(WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] : Euc4)‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![w 0, w 1, (0 : ℝ), 0] : Euc4), norm_nonneg w]
    have hw_le_half : ‖w‖ ≤ R_x / 2 := hw_norm_eq ▸ mem_closedBall_zero_iff.mp hzu_cb
    have hFx_zu : W.wCore q = E (A.homeo 1 z_u) := by
      rw [hEq, ← hzu_eq]
      exact hFx_on 1 z_u (Metric.closedBall_subset_closedBall (by linarith) hzu_cb)
    -- `‖w‖ < R_x / 6` by annulus avoidance!
    have hw_lt6 : ‖w‖ < R_x / 6 := by
      by_contra hge; push Not at hge
      have hzu_Ann : z_u ∈ Ann := ⟨by rw [hzu_eq_w]; rfl, by rw [hzu_eq_w]; rfl, hw_norm_eq ▸ hge, hw_norm_eq ▸ hw_le_half⟩
      have hdist_le : dist (A.homeo 1 z_u) z_u ≤ ε := by
        rw [hA_eq, dist_eq_norm]
        have hsq : ‖bumpShift4D_t R_x ε 1 z_u - z_u‖ ^ 2 =
            (ε * bumpShiftAmp R_x (z_u 0) (z_u 1) (z_u 3) * bumpShiftCut R_x (z_u 2)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [bumpShift4D_t, Real.norm_eq_abs, Real.smoothTransition.one_of_one_le le_rfl, mul_pow, sq_abs]
        have h1 : 0 ≤ ε * bumpShiftAmp R_x (z_u 0) (z_u 1) (z_u 3) * bumpShiftCut R_x (z_u 2) :=
          mul_nonneg (mul_nonneg hε_pos.le (bumpShiftAmp_bounds R_x _ _ _).1) (bumpShiftCut_bounds R_x _).1
        have h2 : ε * bumpShiftAmp R_x (z_u 0) (z_u 1) (z_u 3) * bumpShiftCut R_x (z_u 2) ≤ ε := by
          have ha0 := (bumpShiftAmp_bounds R_x (z_u 0) (z_u 1) (z_u 3)).1
          have ha1 := (bumpShiftAmp_bounds R_x (z_u 0) (z_u 1) (z_u 3)).2
          have hc0 := (bumpShiftCut_bounds R_x (z_u 2)).1
          have hc1 := (bumpShiftCut_bounds R_x (z_u 2)).2
          have hac : bumpShiftAmp R_x (z_u 0) (z_u 1) (z_u 3) * bumpShiftCut R_x (z_u 2) ≤ 1 := by nlinarith
          calc ε * bumpShiftAmp R_x (z_u 0) (z_u 1) (z_u 3) * bumpShiftCut R_x (z_u 2)
              = (bumpShiftAmp R_x (z_u 0) (z_u 1) (z_u 3) * bumpShiftCut R_x (z_u 2)) * ε := by ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hac hε_pos.le
            _ = ε := one_mul ε
        nlinarith [norm_nonneg (bumpShift4D_t R_x ε 1 z_u - z_u)]
      have hε_lt_ann : ε < δ_ann := by
        have hle : ε ≤ δ_ann / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hA_th : A.homeo 1 z_u ∈ Metric.thickening δ_ann Ann :=
        Metric.mem_thickening_iff.mpr ⟨z_u, hzu_Ann, hdist_le.trans_lt hε_lt_ann⟩
      exact hδann_sub hA_th ⟨q, hqL, hFx_zu⟩
    have hzu_inner : z_u ∈ Metric.closedBall (0 : Euc4) (R_x / 6) :=
      mem_closedBall_zero_iff.mpr (hw_norm_eq.symm ▸ hw_lt6.le)
    have hWq_eq : W.wCore q = E (WithLp.toLp 2 ![w 0, w 1, ε, 0]) := by
      rw [hFx_zu, hA_inner z_u hzu_inner, hzu_eq_w]
      congr 1; ext k; fin_cases k <;> simp
    -- Since `W.wCore q ∈ K_x ⊆ E '' closedBall 0 R_x`, `q ∉ K_rem`, hence `q ∈ ball p.1 (r_p p)` for some `p : P_fin`!
    have hq_V : q ∈ V_union := by
      by_contra hnot
      exact Set.disjoint_left.mp hRx_disj_Krem (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hInK)
        ⟨q, ⟨hqL, hnot⟩, rfl⟩
    rcases mem_iUnion.mp hq_V with ⟨p, hqp⟩
    exact ⟨w, p, hw_lt6, hEw_eq.symm.trans (hE_01 w), hWq_eq, hqp⟩
  refine ⟨F_x, K_x, hKx_cpt, hKx_Ux, hx_Kx, hFx_out, hFx_sm, hFx_symm_sm, ?_, ?_⟩
  · intro q hqL u hEq hInK
    obtain ⟨w, p, hw_lt6, hSu_eq, hWq_eq, hqp⟩ := hhit_char q hqL u hEq hInK
    have hq_int : q ∈ parabLensInt2D := (hrp_spec p).2.1 hqp
    have hWq_ne_x : W.wCore q ≠ x := by
      intro hxEq
      have hzw_in : WithLp.toLp 2 ![w 0, w 1, ε, 0] ∈ Metric.ball (0 : Euc4) R₀ := by
        rw [mem_ball_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![w 0, w 1, ε, 0] : Euc4)‖ ^ 2 = ‖w‖ ^ 2 + ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hleε : ε ≤ R_x / 6 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [norm_nonneg (WithLp.toLp 2 ![w 0, w 1, ε, 0] : Euc4), norm_nonneg w, hRx_lt_R0]
      have h0 := hE_inj_R0 hzw_in (Metric.mem_ball_self hR₀_pos) (hWq_eq.symm.trans (hxEq.trans hE_0.symm))
      have h2 := congrArg (fun v : Euc4 => v 2) h0
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h2
      linarith
    refine ⟨hq_int, fun q' hq'L hq'ne hdp =>
      hWq_ne_x (hdp.symm.trans (hUx_no_otherDP q' hq'L q hqL hq'ne hdp (hdp.symm ▸ hKx_Ux hInK))), fun hsm => ?_⟩
    -- Prove transversality at `(q, sphereLocalCoord4D u)` via `isManifoldTransverseAt_annularCore_reparam_A7`!
    refine isManifoldTransverseAt_annularCore_reparam_A7 hS_inj hsm (θ₁ := u_x) (v₁ := sphereLocalCoord4D u_x + w) hSu_eq.symm ?_
    intro hEq_tr
    have hbij_q := (hrp_spec p).2.2.2.2 q hqp
    have hW_src : W.wCore q ∈ e_E.source := by
      rcases (hrp_spec p).2.2.1 ⟨q, Metric.ball_subset_closedBall hqp, rfl⟩ with ⟨z, hz, hzeq⟩
      rw [heE_src]; exact ⟨z, Metric.ball_subset_ball (by linarith [min_le_left (R₀ / 2) (R₁ / 2)]) hz, hzeq⟩
    have hW_cd_q : ContDiffAt ℝ ∞ (e_E ∘ W.wCore) q := contMDiffAt_iff_contDiffAt.mp <|
      (contMDiffAt_of_mem_maximalAtlas heE_max hW_src).comp q <|
        (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
          (Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hqL.1, hqL.2.1, hqL.2.2⟩))).comp q
          euc2_core_to_euc4_cd_clean_A7.contMDiff.contMDiffAt
    have htr_eE : LinearMap.range (fderiv ℝ (e_E ∘ W.wCore) q).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (fun v : Euc 2 => WithLp.toLp 2 ![v 0, v 1, ε, 0]) w).toLinearMap = ⊤ :=
      transverse_01_const_of_bijective_proj23 (hW_cd_q.differentiableAt (by simp)) hbij_q
    -- Note `(e_E ∘ F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x) (sphereLocalCoord4D u_x + v) = (v 0, v 1, ε, 0)` near `v = w`!
    have hev_shift : (e_E ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x) ∘ fun v : Euc 2 => sphereLocalCoord4D u_x + v) =ᶠ[𝓝 w]
        fun v : Euc 2 => WithLp.toLp 2 ![v 0, v 1, ε, 0] := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_lt6)] with v hv
      have hv_lt6 : ‖v‖ < R_x / 6 := mem_ball_zero_iff.mp hv
      have hv4_cb : WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] ∈ Metric.closedBall (0 : Euc4) (R_x / 6) := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4), norm_nonneg v]
      have hvε_R0 : WithLp.toLp 2 ![v 0, v 1, ε, 0] ∈ Metric.ball (0 : Euc4) R₀ := by
        rw [mem_ball_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![v 0, v 1, ε, 0] : Euc4)‖ ^ 2 = ‖v‖ ^ 2 + ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hleε : ε ≤ R_x / 6 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [norm_nonneg (WithLp.toLp 2 ![v 0, v 1, ε, 0] : Euc4), norm_nonneg v, hRx_lt_R0]
      dsimp only [Function.comp_apply]
      rw [← hE_01 v, hFx_on 1 _ (Metric.closedBall_subset_closedBall (by linarith) hv4_cb)]
      change e_E (E (A.homeo 1 (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0]))) = _
      rw [hA_inner _ hv4_cb]
      have hsimp : WithLp.toLp 2 ![(WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4) 0,
          (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4) 1,
          (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4) 2 + ε,
          (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4) 3] = WithLp.toLp 2 ![v 0, v 1, ε, 0] := by
        ext k; fin_cases k <;> simp
      rw [hsimp]; exact hEinv_l _ hvε_R0
    -- Convert `htr_eE` back to `chartAt Euc4 (W.wCore q)`!
    let cW := chartAt Euc4 (W.wCore q)
    have htr_ch : LinearMap.range (fderiv ℝ (cW ∘ W.wCore) q).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (cW ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w)).toLinearMap = ⊤ := by
      have hS_cd_w : DifferentiableAt ℝ (e_E ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w) := by
        have h1 := (contMDiffAt_of_mem_maximalAtlas heE_max (hEq_tr ▸ hW_src)).comp (sphereLocalCoord4D u_x + w)
          (hFx_sm.comp (contMDiff_annularSphereLocalCoreMap4D S u_x)).contMDiffAt
        exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      have hshift_fd : HasFDerivAt (fun v : Euc 2 => sphereLocalCoord4D u_x + v) (ContinuousLinearMap.id ℝ (Euc 2)) w :=
        (hasFDerivAt_id w).const_add _
      have hfd_eq : fderiv ℝ (fun v : Euc 2 => WithLp.toLp 2 ![v 0, v 1, ε, 0]) w =
          fderiv ℝ (e_E ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w) := by
        have h1 := (hS_cd_w.hasFDerivAt.comp w hshift_fd).fderiv
        rw [ContinuousLinearMap.comp_id] at h1
        exact hev_shift.symm.fderiv_eq.trans h1
      rw [hfd_eq] at htr_eE
      -- Transport `htr_eE` from `e_E` to `cW = chartAt Euc4 (W.wCore q)` via smooth chart transition `T := cW ∘ e_E.symm`!
      have hT_cd : ContDiffAt ℝ ∞ (cW ∘ e_E.symm) (e_E (W.wCore q)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cW (e_E.symm (e_E (W.wCore q))) := by
          rw [e_E.left_inv hW_src]
          exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_E.symm (e_E (W.wCore q)) :=
          contMDiffAt_symm_of_mem_maximalAtlas heE_max (e_E.map_source hW_src)
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)
      have hT_back : ContDiffAt ℝ ∞ (e_E ∘ cW.symm) (cW (W.wCore q)) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_E (cW.symm (cW (W.wCore q))) := by
          rw [cW.left_inv (mem_chart_source Euc4 _)]
          exact contMDiffAt_of_mem_maximalAtlas heE_max hW_src
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cW.symm (cW (W.wCore q)) :=
          contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (cW.map_source (mem_chart_source Euc4 _))
        exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)
      have hT_surj : Function.Surjective (fderiv ℝ (cW ∘ e_E.symm) (e_E (W.wCore q))) := by
        have hev1 : ((cW ∘ e_E.symm) ∘ (e_E ∘ cW.symm)) =ᶠ[𝓝 (cW (W.wCore q))] id := by
          have hop : IsOpen (cW.target ∩ cW.symm ⁻¹' e_E.source) :=
            cW.continuousOn_symm.isOpen_inter_preimage cW.open_target e_E.open_source
          have hmem_src : cW (W.wCore q) ∈ cW.symm ⁻¹' e_E.source := by
            change cW.symm (cW (W.wCore q)) ∈ e_E.source
            rw [cW.left_inv (mem_chart_source Euc4 _)]; exact hW_src
          filter_upwards [hop.mem_nhds ⟨cW.map_source (mem_chart_source Euc4 _), hmem_src⟩] with y hy
          change cW (e_E.symm (e_E (cW.symm y))) = y; rw [e_E.left_inv hy.2, cW.right_inv hy.1]
        have h1 : HasFDerivAt (cW ∘ e_E.symm) (fderiv ℝ (cW ∘ e_E.symm) (e_E (W.wCore q))) ((e_E ∘ cW.symm) (cW (W.wCore q))) := by
          have : (e_E ∘ cW.symm) (cW (W.wCore q)) = e_E (W.wCore q) := by
            change e_E (cW.symm (cW (W.wCore q))) = _; rw [cW.left_inv (mem_chart_source Euc4 _)]
          rw [this]; exact (hT_cd.differentiableAt (by simp)).hasFDerivAt
        have hcomp := (h1.comp (cW (W.wCore q)) (hT_back.differentiableAt (by simp)).hasFDerivAt).fderiv
        rw [hev1.fderiv_eq, fderiv_id] at hcomp
        intro y; refine ⟨fderiv ℝ (e_E ∘ cW.symm) (cW (W.wCore q)) y, ?_⟩
        exact congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp.symm
      have hevW : (cW ∘ W.wCore) =ᶠ[𝓝 q] ((cW ∘ e_E.symm) ∘ (e_E ∘ W.wCore)) := by
        have hW_c : ContinuousAt W.wCore q :=
          ((W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds
            (Metric.self_subset_thickening W.hrW_pos parabLens4D ⟨rfl, rfl, hqL.1, hqL.2.1, hqL.2.2⟩))).comp q
            euc2_core_to_euc4_cd_clean_A7.contMDiff.contMDiffAt).continuousAt
        filter_upwards [hW_c.preimage_mem_nhds (e_E.open_source.mem_nhds hW_src)] with a ha
        change cW (W.wCore a) = cW (e_E.symm (e_E (W.wCore a))); rw [e_E.left_inv ha]
      have hevS : (cW ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) =ᶠ[𝓝 (sphereLocalCoord4D u_x + w)]
          ((cW ∘ e_E.symm) ∘ (e_E ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x))) := by
        have hS_c : ContinuousAt (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x) (sphereLocalCoord4D u_x + w) :=
          (hFx_sm.comp (contMDiff_annularSphereLocalCoreMap4D S u_x)).continuous.continuousAt
        filter_upwards [hS_c.preimage_mem_nhds (e_E.open_source.mem_nhds (hEq_tr ▸ hW_src))] with a ha
        change cW ((F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x) a) =
          cW (e_E.symm (e_E ((F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x) a)))
        rw [e_E.left_inv ha]
      have hfdW : fderiv ℝ (cW ∘ W.wCore) q =
          (fderiv ℝ (cW ∘ e_E.symm) (e_E (W.wCore q))).comp (fderiv ℝ (e_E ∘ W.wCore) q) := by
        rw [hevW.fderiv_eq]
        exact ((hT_cd.differentiableAt (by simp)).hasFDerivAt.comp q (hW_cd_q.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hfdS : fderiv ℝ (cW ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w) =
          (fderiv ℝ (cW ∘ e_E.symm) (e_E (W.wCore q))).comp
            (fderiv ℝ (e_E ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w)) := by
        rw [hevS.fderiv_eq]
        have h1 : HasFDerivAt (cW ∘ e_E.symm) (fderiv ℝ (cW ∘ e_E.symm) (e_E (W.wCore q)))
            ((e_E ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w)) := by
          change HasFDerivAt _ _ (e_E ((F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x) (sphereLocalCoord4D u_x + w)))
          rw [← hEq_tr]; exact (hT_cd.differentiableAt (by simp)).hasFDerivAt
        exact (h1.comp (sphereLocalCoord4D u_x + w) hS_cd_w.hasFDerivAt).fderiv
      rw [eq_top_iff]; intro y _
      obtain ⟨z, rfl⟩ := hT_surj y
      have hz : z ∈ (⊤ : Submodule ℝ Euc4) := trivial
      rw [← htr_eE] at hz
      rcases Submodule.mem_sup.mp hz with ⟨z₁, ⟨a, rfl⟩, z₂, ⟨b, rfl⟩, hzsum⟩
      refine Submodule.mem_sup.mpr ⟨fderiv ℝ (cW ∘ W.wCore) q a, ⟨a, rfl⟩,
        fderiv ℝ (cW ∘ (F_x.homeo 1 ∘ annularSphereLocalCoreMap4D S u_x)) (sphereLocalCoord4D u_x + w) b, ⟨b, rfl⟩, ?_⟩
      rw [hfdW, hfdS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
      exact congrArg (fderiv ℝ (cW ∘ e_E.symm) (e_E (W.wCore q))) hzsum
    exact htr_ch
  · -- Finiteness inside `K_x`: each `p : P_fin` contributes AT MOST ONE `(q, u)` (since `π₂₃` is injective on `closedBall p (r_p p)` and `S.core` is injective)!
    let HitP (p : P_fin) : Set (Euc 2 × SphereS2) :=
      {qu : Euc 2 × SphereS2 | qu.1 ∈ parabLens2D ∧ W.wCore qu.1 = F_x.homeo 1 (S.core qu.2) ∧
        W.wCore qu.1 ∈ K_x ∧ qu.1 ∈ Metric.ball p.1 (r_p p)}
    have hHitP_subsingleton : ∀ p : P_fin, (HitP p).Subsingleton := by
      rintro p ⟨q₁, u₁⟩ h1 ⟨q₂, u₂⟩ h2
      obtain ⟨w₁, _, _, _, hWq1, _⟩ := hhit_char q₁ h1.1 u₁ h1.2.1 h1.2.2.1
      obtain ⟨w₂, _, _, _, hWq2, _⟩ := hhit_char q₂ h2.1 u₂ h2.2.1 h2.2.2.1
      have hw1_R0 : WithLp.toLp 2 ![w₁ 0, w₁ 1, ε, 0] ∈ Metric.ball (0 : Euc4) R₀ := by
        rw [mem_ball_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![w₁ 0, w₁ 1, ε, 0] : Euc4)‖ ^ 2 = ‖w₁‖ ^ 2 + ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hleε : ε ≤ R_x / 6 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [norm_nonneg (WithLp.toLp 2 ![w₁ 0, w₁ 1, ε, 0] : Euc4), norm_nonneg w₁, hRx_lt_R0]
      have hw2_R0 : WithLp.toLp 2 ![w₂ 0, w₂ 1, ε, 0] ∈ Metric.ball (0 : Euc4) R₀ := by
        rw [mem_ball_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![w₂ 0, w₂ 1, ε, 0] : Euc4)‖ ^ 2 = ‖w₂‖ ^ 2 + ε ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hleε : ε ≤ R_x / 6 := (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [norm_nonneg (WithLp.toLp 2 ![w₂ 0, w₂ 1, ε, 0] : Euc4), norm_nonneg w₂, hRx_lt_R0]
      have hπ1 : WithLp.toLp 2 ![(e_E (W.wCore q₁)) 2, (e_E (W.wCore q₁)) 3] = WithLp.toLp 2 ![ε, (0 : ℝ)] := by
        rw [hWq1, hEinv_l _ hw1_R0]; ext i; fin_cases i <;> simp
      have hπ2 : WithLp.toLp 2 ![(e_E (W.wCore q₂)) 2, (e_E (W.wCore q₂)) 3] = WithLp.toLp 2 ![ε, (0 : ℝ)] := by
        rw [hWq2, hEinv_l _ hw2_R0]; ext i; fin_cases i <;> simp
      have hq_eq : q₁ = q₂ := (hrp_spec p).2.2.2.1 (Metric.ball_subset_closedBall h1.2.2.2)
        (Metric.ball_subset_closedBall h2.2.2.2) (hπ1.trans hπ2.symm)
      have hu_eq : u₁ = u₂ := hS_inj ((F_x.homeo 1).injective (h1.2.1.symm.trans (by rw [hq_eq]; exact h2.2.1)))
      exact Prod.ext hq_eq hu_eq
    refine (Set.finite_iUnion fun p : P_fin => (hHitP_subsingleton p).finite).subset ?_
    rintro ⟨q, u⟩ ⟨hqL, hEq, hInK⟩
    obtain ⟨_, p, _, _, _, hqp⟩ := hhit_char q hqL u hEq hInK
    exact mem_iUnion.mpr ⟨p, hqL, hEq, hInK, hqp⟩

end SingleCleanBump

/-! ## Part 3 — Global Locally Finite Clean Isotopy Off All Whitney Disc Double Points -/

section GlobalCleanDpIsotopy

/-- **Global Locally Finite Triple-Point Cleaning Isotopy (`exists_clean_isotopy_off_whitney_dp_A7`)**:
Given `IWF : InductiveWhitneyFamily_A7 CS T δ_W C_W`, constructs ONE smooth global ambient isotopy
`F_clean : GlobalIsotopy M` with uniform `r`-displacement `≤ 1`, fixing an open neighborhood of
`F_all ∪ G_all` pointwise, so that `T_clean j := (T j).compDiffeo (F_clean.homeo 1) hF_sm` meets
every `IWF.W m` ONLY transversely at finitely many interior points avoiding ALL double points of
`IWF.W m`, all other `IWF.W m'`, and all `G_all`! -/
theorem exists_clean_isotopy_off_whitney_dp_A7
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {orient : SmoothOrientation4D M} {ι κ : Type} {perm : ι ≃ κ}
    {F : ι → AnnularCInfFramedSphere M ∅} {G : κ → AnnularCInfFramedSphere M ∅}
    {Obs_avoid : Set M} {r : M → HalfLine} {C_sph : ℝ}
    (CS : DualCollarSystem_A7 orient perm F G Obs_avoid r C_sph)
    (T : κ → AnnularCInfFramedSphere M ∅) {δ_W : ControlRadius} {C_W : ℝ}
    (IWF : InductiveWhitneyFamily_A7 CS T δ_W C_W)
    (hr_cont : Continuous r)
    (hF_lf : LocallyFinite (fun i => Set.range (F i).core))
    (hG_lf : LocallyFinite (fun j => Set.range (G j).core))
    (hT_lf : LocallyFinite (fun j => Set.range (T j).core))
    (hT_inj : ∀ j, Function.Injective (T j).core)
    (hT_pw : Pairwise (Disjoint on fun j => Set.range (T j).core))
    (hT_bij : ∀ j (u : SphereS2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T j).core u) ∘ annularSphereLocalFramedMap4D (T j) u)
        (euc2ProdToEuc4 (sphereLocalCoord4D u, (0 : Euc 2)))))
    (hG_disj_T : Disjoint (⋃ j, Set.range (G j).core) (⋃ j, Set.range (T j).core)) :
    ∃ (F_clean : GlobalIsotopy M)
      (hF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_clean.homeo 1))
      (_hF_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_clean.homeo 1).symm)
      (U_fix : Set M),
      IsOpen U_fix ∧
      (⋃ i, Set.range (F i).core) ∪ (⋃ j, Set.range (G j).core) ⊆ U_fix ∧
      (∀ t : unitInterval, ∀ y ∈ U_fix, F_clean.homeo t y = y ∧ (F_clean.homeo t).symm y = y) ∧
      (∀ t : unitInterval, ∀ y : M, dist (r (F_clean.homeo t y)) (r y) ≤ 1) ∧
      (∀ t : unitInterval, ∀ y : M, dist (r (F_clean.symm.homeo t y)) (r y) ≤ 1) ∧
      let T_clean : κ → AnnularCInfFramedSphere M ∅ := fun j => (T j).compDiffeo (F_clean.homeo 1) hF_sm
      (∀ m j p u, p ∈ parabLens2D → (IWF.W m).wCore p = (T_clean j).core u → p ∈ parabLensInt2D) ∧
      (∀ m j p u, p ∈ parabLens2D → (IWF.W m).wCore p = (T_clean j).core u →
        ∀ p' ∈ parabLens2D, p' ≠ p → (IWF.W m).wCore p' ≠ (IWF.W m).wCore p) ∧
      (∀ m j p u, p ∈ parabLens2D → (IWF.W m).wCore p = (T_clean j).core u →
        IsManifoldTransverseAt 4 (IWF.W m).wCore (annularSphereLocalCoreMap4D (T_clean j) u) p (sphereLocalCoord4D u)) ∧
      (∀ m j, {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (IWF.W m).wCore pu.1 = (T_clean j).core pu.2}.Finite) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        (IWF.W m₁).wCore p = (IWF.W m₂).wCore q → (IWF.W m₁).wCore p ∉ ⋃ j, Set.range (T_clean j).core) ∧
      Disjoint (⋃ j, Set.range (G j).core) (⋃ j, Set.range (T_clean j).core) := by
  classical
  let F_all : Set M := ⋃ i, Set.range (F i).core
  let G_all : Set M := ⋃ j, Set.range (G j).core
  let T_all : Set M := ⋃ j, Set.range (T j).core
  have hFall_cl : IsClosed F_all := hF_lf.isClosed_iUnion fun i => (isCompact_annular_core_A7 (F i)).isClosed
  have hGall_cl : IsClosed G_all := hG_lf.isClosed_iUnion fun j => (isCompact_annular_core_A7 (G j)).isClosed
  have hW_cpt (m : CS.χ) : IsCompact ((IWF.W m).wCore '' parabLens2D) :=
    isCompact_parabLens2D.image_of_continuousOn
      ((IWF.W m).contMDiffOn_Ψ.continuousOn.comp euc2_core_to_euc4_cd_clean_A7.continuous.continuousOn
        fun p hp => Metric.self_subset_thickening (IWF.W m).hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  have hW_core_lf : LocallyFinite (fun m => (IWF.W m).wCore '' parabLens2D) :=
    IWF.hW_lf.subset fun m _ hy => by
      rcases hy with ⟨p, hp, rfl⟩
      exact ⟨_, Metric.self_subset_thickening (IWF.W m).hrW_pos parabLens4D ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  let dpImg (m : CS.χ) : Set M :=
    (fun pq : Euc 2 × Euc 2 => (IWF.W m).wCore pq.1) ''
      {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
        (IWF.W m).wCore pq.1 = (IWF.W m).wCore pq.2}
  have hdp_fin (m : CS.χ) : (dpImg m).Finite := (IWF.W m).core_finite_dp.image _
  let Bad : Type := {x : M // ∃ m : CS.χ, x ∈ dpImg m ∧ x ∈ T_all}
  -- Unique `mOf`, `jOf`, `uOf` for every `x : Bad`!
  let mOf (x : Bad) : CS.χ := Classical.choose x.2
  have hmOf_dp (x : Bad) : x.1 ∈ dpImg (mOf x) := (Classical.choose_spec x.2).1
  have hmOf_T (x : Bad) : x.1 ∈ T_all := (Classical.choose_spec x.2).2
  have hmOf_uniq : ∀ (x : Bad) (m' : CS.χ), x.1 ∈ (IWF.W m').wCore '' parabLens2D → m' = mOf x := by
    intro x m' ⟨q, hqL, hqEq⟩
    by_contra hne
    rcases hmOf_dp x with ⟨⟨p₁, p₂⟩, ⟨hp₁, _, _, _⟩, hpEq⟩
    exact IWF.hW_cross_disj_T m' (mOf x) hne q hqL p₁ hp₁ (hqEq.trans hpEq.symm) (hqEq.symm ▸ hmOf_T x)
  let jOf (x : Bad) : κ := Classical.choose (mem_iUnion.mp (hmOf_T x))
  let uOf (x : Bad) : SphereS2 := Classical.choose (Classical.choose_spec (mem_iUnion.mp (hmOf_T x)))
  have hju_eq (x : Bad) : (T (jOf x)).core (uOf x) = x.1 :=
    Classical.choose_spec (Classical.choose_spec (mem_iUnion.mp (hmOf_T x)))
  have hjOf_uniq : ∀ (x : Bad) (j' : κ), x.1 ∈ Set.range (T j').core → j' = jOf x := by
    intro x j' hj'
    by_contra hne
    exact Set.disjoint_left.mp (hT_pw hne) hj' ⟨uOf x, hju_eq x⟩
  -- `Bad` singletons are pairwise disjoint and locally finite!
  have hBad_pw : Pairwise (Disjoint on fun x : Bad => ({x.1} : Set M)) := fun x₁ x₂ hne => by
    change Disjoint ({x₁.1} : Set M) {x₂.1}
    rw [Set.disjoint_singleton]; exact fun h => hne (Subtype.ext h)
  have hBad_lf : LocallyFinite (fun x : Bad => ({x.1} : Set M)) := by
    intro y
    obtain ⟨V, hV_nhds, hV_fin⟩ := hW_core_lf y
    have hBad_fin : {x : Bad | ({x.1} ∩ V).Nonempty}.Finite := by
      have hsub : {x : Bad | ({x.1} ∩ V).Nonempty} ⊆
          Subtype.val ⁻¹' (⋃ m ∈ {m : CS.χ | ((IWF.W m).wCore '' parabLens2D ∩ V).Nonempty}, dpImg m) := by
        rintro x ⟨z, hz1, hzV⟩
        have hzx : z = x.1 := mem_singleton_iff.mp hz1
        rcases hmOf_dp x with ⟨⟨p₁, p₂⟩, ⟨hp₁, _, _, _⟩, hpEq⟩
        exact mem_iUnion₂.mpr ⟨mOf x, ⟨x.1, ⟨p₁, hp₁, hpEq⟩, hzx ▸ hzV⟩, hmOf_dp x⟩
      exact ((hV_fin.biUnion fun m _ => hdp_fin m).preimage Subtype.val_injective.injOn).subset hsub
    exact ⟨V, hV_nhds, hBad_fin⟩
  -- Open clearance `O_x` around every `x : Bad`!
  let O_x (x : Bad) : Set M :=
    {y : M | dist (r y) (r x.1) < 1 / 2} ∩
    F_allᶜ ∩ G_allᶜ ∩
    (⋃ j' : {j' : κ // j' ≠ jOf x}, Set.range (T j'.1).core)ᶜ ∩
    (⋃ m' : {m' : CS.χ // m' ≠ mOf x}, (IWF.W m'.1).wCore '' parabLens2D)ᶜ ∩
    (dpImg (mOf x) \ {x.1})ᶜ ∩
    (((fun pu : Euc 2 × SphereS2 => (T (jOf x)).core pu.2) ''
      {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (IWF.W (mOf x)).wCore pu.1 = (T (jOf x)).core pu.2}) \ {x.1})ᶜ
  have hOx_open (x : Bad) : IsOpen (O_x x) := by
    have ho1 : IsOpen {y : M | dist (r y) (r x.1) < 1 / 2} :=
      isOpen_lt (hr_cont.dist continuous_const) continuous_const
    have hcT : IsClosed (⋃ j' : {j' : κ // j' ≠ jOf x}, Set.range (T j'.1).core) :=
      (hT_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun j' => (isCompact_annular_core_A7 (T j'.1)).isClosed
    have hcW : IsClosed (⋃ m' : {m' : CS.χ // m' ≠ mOf x}, (IWF.W m'.1).wCore '' parabLens2D) :=
      (hW_core_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m' => (hW_cpt m'.1).isClosed
    have hcDP : IsClosed (dpImg (mOf x) \ {x.1}) := ((hdp_fin (mOf x)).sdiff).isClosed
    have hcHit : IsClosed (((fun pu : Euc 2 × SphereS2 => (T (jOf x)).core pu.2) ''
        {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (IWF.W (mOf x)).wCore pu.1 = (T (jOf x)).core pu.2}) \ {x.1}) :=
      (((IWF.hW_T_fin (mOf x) (jOf x)).image _).sdiff).isClosed
    exact (((((ho1.inter hFall_cl.isOpen_compl).inter hGall_cl.isOpen_compl).inter hcT.isOpen_compl).inter
      hcW.isOpen_compl).inter hcDP.isOpen_compl).inter hcHit.isOpen_compl
  have hx_Ox (x : Bad) : ({x.1} : Set M) ⊆ O_x x := by
    rintro y hy; rw [mem_singleton_iff.mp hy]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · change dist (r x.1) (r x.1) < 1 / 2; rw [dist_self]; norm_num
    · intro hF
      rcases hmOf_dp x with ⟨⟨p₁, _⟩, ⟨hp₁, _, _, _⟩, hpEq⟩
      have hp_int := IWF.hW_T_int (mOf x) (jOf x) p₁ (uOf x) hp₁ (hpEq.trans (hju_eq x).symm)
      rcases mem_iUnion.mp hF with ⟨i, hi⟩
      exact Set.disjoint_left.mp (IWF.hW_int_disj_F (mOf x) i) ⟨p₁, hp_int, hpEq⟩ hi
    · intro hG; exact Set.disjoint_left.mp hG_disj_T hG (hmOf_T x)
    · intro hT; rcases mem_iUnion.mp hT with ⟨⟨j', hne⟩, hj'⟩; exact hne (hjOf_uniq x j' hj')
    · intro hW; rcases mem_iUnion.mp hW with ⟨⟨m', hne⟩, hm'⟩; exact hne (hmOf_uniq x m' hm')
    · rintro ⟨_, hne⟩; exact hne rfl
    · rintro ⟨_, hne⟩; exact hne rfl
  -- Separate all `x : Bad` into pairwise-disjoint locally finite `U_x` (`closure (U_x) ⊆ O_x`)!
  obtain ⟨U_x, hUx_open, hx_Ux, hUx_cl_sub, _, hUx_cl_pw, hUx_cl_lf⟩ :=
    step3_exists_compact_disjoint_neighborhoods (fun x : Bad => ({x.1} : Set M)) O_x
      (fun _ => isCompact_singleton) (fun x => ⟨x.1, rfl⟩) hBad_pw hBad_lf hOx_open hx_Ox
  -- Build local clean bump isotopy `(F_single x, K_single x)` for every `x : Bad`!
  have hsingle_ex (x : Bad) :=
    exists_single_dp_clean_isotopy_A7 (WhitneyDiscCore_A7.ofFramed (IWF.W (mOf x)))
      (T (jOf x)) (hT_inj (jOf x)) (uOf x) (hT_bij (jOf x) (uOf x))
      (hUx_open x) (by rw [hju_eq x]; exact hx_Ux x rfl)
      (fun p hpL u hEq huU => by
        rw [hju_eq x]
        by_contra hne
        exact (hUx_cl_sub x (subset_closure huU)).2 ⟨⟨(p, u), ⟨hpL, hEq⟩, rfl⟩, hne⟩)
      (fun p₁ hp₁ p₂ hp₂ hpne hdp hpU => by
        rw [hju_eq x]
        by_contra hne
        exact (hUx_cl_sub x (subset_closure hpU)).1.2 ⟨⟨(p₁, p₂), ⟨hp₁, hp₂, hpne, hdp⟩, rfl⟩, hne⟩)
      (fun p hpL hpEq => IWF.hW_T_int (mOf x) (jOf x) p (uOf x) hpL hpEq)
      (fun p hpL _ => IWF.hW_T_trans (mOf x) (jOf x) p (uOf x) hpL)
      (IWF.hW_T_fin (mOf x) (jOf x))
  let F_single (x : Bad) : GlobalIsotopy M := Classical.choose (hsingle_ex x)
  let K_single (x : Bad) : Set M := Classical.choose (Classical.choose_spec (hsingle_ex x))
  have hsingle_spec (x : Bad) := Classical.choose_spec (Classical.choose_spec (hsingle_ex x))
  -- Paste all `F_single x` in ONE call to `exists_paste_disjoint_isotopies_A7`!
  obtain ⟨F_clean, hFc_U, hFc_symm_U, hFc_out, hFc_sm, hFc_symm_sm, hFc_disp⟩ :=
    exists_paste_disjoint_isotopies_A7 F_single K_single U_x
      (fun x => (hsingle_spec x).2.1) hUx_open (fun x => (hsingle_spec x).1.isClosed)
      (fun _ _ hne => (hUx_cl_pw hne).mono subset_closure subset_closure)
      (hUx_cl_lf.subset fun _ => subset_closure)
      (fun x t y hy => ((hsingle_spec x).2.2.2.1 t y hy).1)
      (fun x => (hsingle_spec x).2.2.2.2.1)
      (fun x => (hsingle_spec x).2.2.2.2.2.1)
  let U_fix : Set M := (⋃ x : Bad, closure (U_x x))ᶜ
  have hUfix_open : IsOpen U_fix := (hUx_cl_lf.isClosed_iUnion fun _ => isClosed_closure).isOpen_compl
  have hFG_sub_Ufix : F_all ∪ G_all ⊆ U_fix := by
    rintro y hy hmem
    rcases mem_iUnion.mp hmem with ⟨x, hx⟩
    have hO := hUx_cl_sub x hx
    rcases hy with hF | hG
    · exact hO.1.1.1.1.1.2 hF
    · exact hO.1.1.1.1.2 hG
  have hUfix_fix : ∀ t : unitInterval, ∀ y ∈ U_fix, F_clean.homeo t y = y ∧ (F_clean.homeo t).symm y = y := by
    intro t y hy
    refine hFc_out t fun hK => hy ?_
    rcases mem_iUnion.mp hK with ⟨x, hx⟩
    exact mem_iUnion.mpr ⟨x, subset_closure ((hsingle_spec x).2.1 hx)⟩
  have hK_diam : ∀ x : Bad, ∀ a ∈ K_single x, ∀ b ∈ K_single x, dist (r a) (r b) ≤ 1 := by
    intro x a ha b hb
    have h1 : dist (r a) (r x.1) < 1 / 2 := (hUx_cl_sub x (subset_closure ((hsingle_spec x).2.1 ha))).1.1.1.1.1.1
    have h2 : dist (r b) (r x.1) < 1 / 2 := (hUx_cl_sub x (subset_closure ((hsingle_spec x).2.1 hb))).1.1.1.1.1.1
    have htri := dist_triangle (r a) (r x.1) (r b)
    rw [dist_comm (r x.1)] at htri; linarith
  have hdisp_fwd : ∀ t : unitInterval, ∀ y : M, dist (r (F_clean.homeo t y)) (r y) ≤ 1 :=
    hFc_disp r zero_le_one hK_diam
  have hdisp_symm : ∀ t : unitInterval, ∀ y : M, dist (r (F_clean.symm.homeo t y)) (r y) ≤ 1 := fun t y => by
    have h1 := hdisp_fwd t (F_clean.symm.homeo t y)
    change dist (r ((F_clean.homeo t) ((F_clean.homeo t).symm y))) (r ((F_clean.homeo t).symm y)) ≤ 1 at h1
    rw [(F_clean.homeo t).apply_symm_apply, dist_comm] at h1; exact h1
  let T_clean : κ → AnnularCInfFramedSphere M ∅ := fun j => (T j).compDiffeo (F_clean.homeo 1) hFc_sm
  -- Helper: if `y ∈ K_single x`, then `F_clean` preserves `K_single x` and matches `F_single x` on `U_x x`!
  have hFc_mem_Kx : ∀ (x : Bad) (y : M), F_clean.homeo 1 y ∈ K_single x ↔ y ∈ K_single x := fun x y => by
    constructor
    · intro h1
      by_contra hnot
      by_cases hyU : y ∈ U_x x
      · rw [hFc_U 1 x hyU, ((hsingle_spec x).2.2.2.1 1 y hnot).1] at h1; exact hnot h1
      · have hy_notU : F_clean.homeo 1 y ∉ U_x x := by
          intro hmem
          have := hFc_symm_U 1 x hmem
          have hmem' : ((F_single x).homeo 1).symm (F_clean.homeo 1 y) ∈ U_x x :=
            ((F_single x).mem_support_iff (fun s z hz => ((hsingle_spec x).2.2.2.1 s z
              (fun hk => hz ((hsingle_spec x).2.1 hk))).1) 1 _).mp (by rw [(F_single x).homeo 1 |>.apply_symm_apply]; exact hmem)
          rw [← this, (F_clean.homeo 1).symm_apply_apply] at hmem'; exact hyU hmem'
        exact hy_notU ((hsingle_spec x).2.1 h1)
    · intro hyK
      rw [hFc_U 1 x ((hsingle_spec x).2.1 hyK)]
      exact ((F_single x).mem_support_iff (fun s z hz => ((hsingle_spec x).2.2.2.1 s z hz).1) 1 y).mpr hyK
  -- Helper: any hit `(IWF.W m).wCore p = (T_clean j).core u` inside `K_single x` forces `m = mOf x` AND `j = jOf x`!
  have hhit_in_Kx : ∀ {m j p u x}, p ∈ parabLens2D → (IWF.W m).wCore p = (T_clean j).core u →
      (IWF.W m).wCore p ∈ K_single x → m = mOf x ∧ j = jOf x := by
    intro m j p u x hpL hEq hInK
    have hm_eq : m = mOf x := by
      by_contra hne
      exact (hUx_cl_sub x (subset_closure ((hsingle_spec x).2.1 hInK))).1.1.2
        (mem_iUnion.mpr ⟨⟨m, hne⟩, p, hpL, rfl⟩)
    have hTu_K : (T j).core u ∈ K_single x := (hFc_mem_Kx x _).mp (hEq ▸ hInK)
    have hj_eq : j = jOf x := by
      by_contra hne
      exact (hUx_cl_sub x (subset_closure ((hsingle_spec x).2.1 hTu_K))).1.1.1.2
        (mem_iUnion.mpr ⟨⟨j, hne⟩, u, rfl⟩)
    exact ⟨hm_eq, hj_eq⟩
  refine ⟨F_clean, hFc_sm, hFc_symm_sm, U_fix, hUfix_open, hFG_sub_Ufix, hUfix_fix, hdisp_fwd, hdisp_symm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `p ∈ parabLensInt2D`
    intro m j p u hpL hEq
    by_cases hK : (IWF.W m).wCore p ∈ ⋃ x : Bad, K_single x
    · rcases mem_iUnion.mp hK with ⟨x, hxK⟩
      obtain ⟨rfl, rfl⟩ := hhit_in_Kx hpL hEq hxK
      have hTu_K : (T (jOf x)).core u ∈ K_single x := (hFc_mem_Kx x _).mp (hEq ▸ hxK)
      have hEq_s : (IWF.W (mOf x)).wCore p = (F_single x).homeo 1 ((T (jOf x)).core u) := by
        rw [hEq]; exact hFc_U 1 x ((hsingle_spec x).2.1 hTu_K)
      exact ((hsingle_spec x).2.2.2.2.2.2.1 p hpL u hEq_s hxK).1
    · have hTu_notK : (T j).core u ∉ ⋃ x : Bad, K_single x := by
        intro hmem; rcases mem_iUnion.mp hmem with ⟨x, hxK⟩
        exact hK (mem_iUnion.mpr ⟨x, hEq.symm ▸ (hFc_mem_Kx x _).mpr hxK⟩)
      have hEq_orig : (IWF.W m).wCore p = (T j).core u := by
        rw [hEq]; exact (hFc_out 1 hTu_notK).1
      exact IWF.hW_T_int m j p u hpL hEq_orig
  · -- (2) No double points of `IWF.W m` hit by `T_clean`!
    intro m j p u hpL hEq p' hp'L hp'ne hdp
    by_cases hK : (IWF.W m).wCore p ∈ ⋃ x : Bad, K_single x
    · rcases mem_iUnion.mp hK with ⟨x, hxK⟩
      obtain ⟨rfl, rfl⟩ := hhit_in_Kx hpL hEq hxK
      have hTu_K : (T (jOf x)).core u ∈ K_single x := (hFc_mem_Kx x _).mp (hEq ▸ hxK)
      have hEq_s : (IWF.W (mOf x)).wCore p = (F_single x).homeo 1 ((T (jOf x)).core u) := by
        rw [hEq]; exact hFc_U 1 x ((hsingle_spec x).2.1 hTu_K)
      exact ((hsingle_spec x).2.2.2.2.2.2.1 p hpL u hEq_s hxK).2.1 p' hp'L hp'ne hdp
    · have hTu_notK : (T j).core u ∉ ⋃ x : Bad, K_single x := by
        intro hmem; rcases mem_iUnion.mp hmem with ⟨x, hxK⟩
        exact hK (mem_iUnion.mpr ⟨x, hEq.symm ▸ (hFc_mem_Kx x _).mpr hxK⟩)
      have hEq_orig : (IWF.W m).wCore p = (T j).core u := by
        rw [hEq]; exact (hFc_out 1 hTu_notK).1
      -- Then `(IWF.W m).wCore p ∈ dpImg m ∩ T_all`, so it IS an element `x_bad : Bad`, hence ∈ `K_single x_bad`!
      let x_bad : Bad := ⟨(IWF.W m).wCore p, ⟨m, ⟨(p', p), ⟨hp'L, hpL, hp'ne, hdp⟩, hdp⟩, mem_iUnion.mpr ⟨j, u, hEq_orig.symm⟩⟩⟩
      exact hK (mem_iUnion.mpr ⟨x_bad, by change x_bad.1 ∈ K_single x_bad; rw [← hju_eq x_bad]; exact (hsingle_spec x_bad).2.2.1⟩)
  · -- (3) Transversality at every hit!
    intro m j p u hpL hEq
    by_cases hK : (IWF.W m).wCore p ∈ ⋃ x : Bad, K_single x
    · rcases mem_iUnion.mp hK with ⟨x, hxK⟩
      obtain ⟨rfl, rfl⟩ := hhit_in_Kx hpL hEq hxK
      have hTu_K : (T (jOf x)).core u ∈ K_single x := (hFc_mem_Kx x _).mp (hEq ▸ hxK)
      have hEq_s : (IWF.W (mOf x)).wCore p = (F_single x).homeo 1 ((T (jOf x)).core u) := by
        rw [hEq]; exact hFc_U 1 x ((hsingle_spec x).2.1 hTu_K)
      have htr_s := ((hsingle_spec x).2.2.2.2.2.2.1 p hpL u hEq_s hxK).2.2 (hsingle_spec x).2.2.2.2.1
      intro hEq_loc
      have hev : (annularSphereLocalCoreMap4D (T_clean (jOf x)) u) =ᶠ[𝓝 (sphereLocalCoord4D u)]
          (annularSphereLocalCoreMap4D ((T (jOf x)).compDiffeo ((F_single x).homeo 1) (hsingle_spec x).2.2.2.2.1) u) := by
        have hcont : ContinuousAt (annularSphereLocalCoreMap4D (T (jOf x)) u) (sphereLocalCoord4D u) :=
          (contMDiff_annularSphereLocalCoreMap4D (T (jOf x)) u).continuous.continuousAt
        have hmem : annularSphereLocalCoreMap4D (T (jOf x)) u (sphereLocalCoord4D u) ∈ U_x x := by
          change annularLocalCoreMap4D (T (jOf x)) u (sphereLocalCoord4D u) ∈ U_x x
          rw [annularLocalCoreMap4D_apply_coord]; exact (hsingle_spec x).2.1 hTu_K
        filter_upwards [hcont.preimage_mem_nhds ((hUx_open x).mem_nhds hmem)] with w hw
        exact hFc_U 1 x hw
      have hEq_s_loc : (IWF.W (mOf x)).wCore p =
          annularSphereLocalCoreMap4D ((T (jOf x)).compDiffeo ((F_single x).homeo 1) (hsingle_spec x).2.2.2.2.1) u (sphereLocalCoord4D u) := by
        rw [hEq_loc]; exact hev.self_of_nhds
      have hspan := htr_s hEq_s_loc
      let e := chartAt Euc4 ((IWF.W (mOf x)).wCore p)
      have hev_e : (e ∘ annularSphereLocalCoreMap4D (T_clean (jOf x)) u) =ᶠ[𝓝 (sphereLocalCoord4D u)]
          (e ∘ annularSphereLocalCoreMap4D ((T (jOf x)).compDiffeo ((F_single x).homeo 1) (hsingle_spec x).2.2.2.2.1) u) :=
        hev.mono fun w hw => congrArg e hw
      change LinearMap.range (fderiv ℝ (e ∘ (IWF.W (mOf x)).wCore) p).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D (T_clean (jOf x)) u) (sphereLocalCoord4D u)).toLinearMap = ⊤
      rw [hev_e.fderiv_eq]; exact hspan
    · have hTu_notK : (T j).core u ∉ ⋃ x : Bad, K_single x := by
        intro hmem; rcases mem_iUnion.mp hmem with ⟨x, hxK⟩
        exact hK (mem_iUnion.mpr ⟨x, hEq.symm ▸ (hFc_mem_Kx x _).mpr hxK⟩)
      have hK_cl : IsClosed (⋃ x : Bad, K_single x) :=
        (hUx_cl_lf.subset fun x => ((hsingle_spec x).2.1).trans subset_closure).isClosed_iUnion
          fun x => (hsingle_spec x).1.isClosed
      intro hEq_loc
      have hev : (annularSphereLocalCoreMap4D (T_clean j) u) =ᶠ[𝓝 (sphereLocalCoord4D u)]
          (annularSphereLocalCoreMap4D (T j) u) := by
        have hcont : ContinuousAt (annularSphereLocalCoreMap4D (T j) u) (sphereLocalCoord4D u) :=
          (contMDiff_annularSphereLocalCoreMap4D (T j) u).continuous.continuousAt
        have hmem : annularSphereLocalCoreMap4D (T j) u (sphereLocalCoord4D u) ∈ (⋃ x : Bad, K_single x)ᶜ := by
          change annularLocalCoreMap4D (T j) u (sphereLocalCoord4D u) ∈ (⋃ x : Bad, K_single x)ᶜ
          rw [annularLocalCoreMap4D_apply_coord]; exact hTu_notK
        filter_upwards [hcont.preimage_mem_nhds (hK_cl.isOpen_compl.mem_nhds hmem)] with w hw
        exact (hFc_out 1 hw).1
      have hEq_orig_loc : (IWF.W m).wCore p = annularSphereLocalCoreMap4D (T j) u (sphereLocalCoord4D u) := by
        rw [hEq_loc]; exact hev.self_of_nhds
      have hspan := IWF.hW_T_trans m j p u hpL hEq_orig_loc
      let e := chartAt Euc4 ((IWF.W m).wCore p)
      have hev_e : (e ∘ annularSphereLocalCoreMap4D (T_clean j) u) =ᶠ[𝓝 (sphereLocalCoord4D u)]
          (e ∘ annularSphereLocalCoreMap4D (T j) u) := hev.mono fun w hw => congrArg e hw
      change LinearMap.range (fderiv ℝ (e ∘ (IWF.W m).wCore) p).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D (T_clean j) u) (sphereLocalCoord4D u)).toLinearMap = ⊤
      rw [hev_e.fderiv_eq]; exact hspan
  · -- (4) Finiteness of `(IWF.W m) ∩ (T_clean j)`!
    intro m j
    let Bad_mj : Set Bad := {x : Bad | mOf x = m ∧ jOf x = j}
    have hBad_mj_fin : Bad_mj.Finite := by
      have hsub : Bad_mj ⊆ Subtype.val ⁻¹' dpImg m := fun x hx => hx.1 ▸ hmOf_dp x
      exact ((hdp_fin m).preimage Subtype.val_injective.injOn).subset hsub
    let S_x (x : Bad) : Set (Euc 2 × SphereS2) :=
      {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (IWF.W m).wCore pu.1 = (T_clean j).core pu.2 ∧
        (IWF.W m).wCore pu.1 ∈ K_single x}
    refine ((IWF.hW_T_fin m j).union (hBad_mj_fin.biUnion (t := S_x) fun x hx => ?_)).subset ?_
    · have hfin_x := (hsingle_spec x).2.2.2.2.2.2.2
      have hEq_set : S_x x ⊆
          {pu : Euc 2 × SphereS2 | pu.1 ∈ parabLens2D ∧ (IWF.W (mOf x)).wCore pu.1 = (F_single x).homeo 1 ((T (jOf x)).core pu.2) ∧
            (IWF.W (mOf x)).wCore pu.1 ∈ K_single x} := by
        rintro ⟨p, u⟩ ⟨hpL, hEq, hInK⟩
        have hTu_K : (T j).core u ∈ K_single x := (hFc_mem_Kx x _).mp (hEq ▸ hInK)
        have hEq' : (IWF.W m).wCore p = (F_single x).homeo 1 ((T j).core u) := by
          rw [hEq]; exact hFc_U 1 x ((hsingle_spec x).2.1 hTu_K)
        rcases hx with ⟨rfl, rfl⟩; exact ⟨hpL, hEq', hInK⟩
      exact hfin_x.subset hEq_set
    · rintro ⟨p, u⟩ ⟨hpL, hEq⟩
      by_cases hK : (IWF.W m).wCore p ∈ ⋃ x : Bad, K_single x
      · rcases mem_iUnion.mp hK with ⟨x, hxK⟩
        obtain ⟨hm, hj⟩ := hhit_in_Kx hpL hEq hxK
        right; exact mem_iUnion₂.mpr ⟨x, ⟨hm.symm, hj.symm⟩, hpL, hEq, hxK⟩
      · left
        have hTu_notK : (T j).core u ∉ ⋃ x : Bad, K_single x := by
          intro hmem; rcases mem_iUnion.mp hmem with ⟨x, hxK⟩
          exact hK (mem_iUnion.mpr ⟨x, hEq.symm ▸ (hFc_mem_Kx x _).mpr hxK⟩)
        exact ⟨hpL, hEq.trans (hFc_out 1 hTu_notK).1⟩
  · -- (5) `W m₁ ∩ W m₂` stays disjoint from `T_clean`!
    intro m₁ m₂ hne p hp q hq hEq hTc
    rcases mem_iUnion.mp hTc with ⟨j, u, huEq⟩
    by_cases hK : (IWF.W m₁).wCore p ∈ ⋃ x : Bad, K_single x
    · rcases mem_iUnion.mp hK with ⟨x, hxK⟩
      have h1 := (hhit_in_Kx hp huEq.symm hxK).1
      have h2 := (hhit_in_Kx hq (hEq.symm.trans huEq.symm) (hEq ▸ hxK)).1
      exact hne (h1.trans h2.symm)
    · have hTu_notK : (T j).core u ∉ ⋃ x : Bad, K_single x := by
        intro hmem; rcases mem_iUnion.mp hmem with ⟨x, hxK⟩
        exact hK (mem_iUnion.mpr ⟨x, huEq ▸ (hFc_mem_Kx x _).mpr hxK⟩)
      have hEq_orig : (IWF.W m₁).wCore p = (T j).core u := huEq.symm.trans (hFc_out 1 hTu_notK).1
      exact IWF.hW_cross_disj_T m₁ m₂ hne p hp q hq hEq (mem_iUnion.mpr ⟨j, u, hEq_orig.symm⟩)
  · -- (6) `G_all` stays disjoint from `T_clean`!
    rw [Set.disjoint_left]
    rintro y hG hTc
    rcases mem_iUnion.mp hTc with ⟨j, u, huEq⟩
    have hfix : (F_clean.homeo 1).symm y = y := (hUfix_fix 1 y (hFG_sub_Ufix (Or.inr hG))).2
    have hTu_eq : (T j).core u = y := by
      have h1 : (F_clean.homeo 1).symm (F_clean.homeo 1 ((T j).core u)) = (F_clean.homeo 1).symm y :=
        congrArg (F_clean.homeo 1).symm huEq
      simpa [hfix] using h1
    exact Set.disjoint_left.mp hG_disj_T hG (mem_iUnion.mpr ⟨j, u, hTu_eq⟩)

end GlobalCleanDpIsotopy

#print axioms exists_bumpShiftAmbientIsotopy_A7
#print axioms isManifoldTransverseAt_annularCore_reparam_A7
#print axioms exists_single_dp_clean_isotopy_A7
#print axioms exists_clean_isotopy_off_whitney_dp_A7

end Poincare4DModern.Outer
