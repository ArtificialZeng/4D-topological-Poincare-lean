import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A1_SeamBlendAndTaylor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Phase A of the Euclidean seam bridge (`Cdx25B2_52A_SeamBridgePhaseA4D`):
pure base-coordinate affine-fiber radial descent `Φ_A` connecting
`(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1` smoothly onto
`(T_1(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u)(L_end w), r_mid • u)` at `‖u‖ = 3/2`,
with strict radial separation `r_mid < ‖p.2‖` on `cdx25B_openAnnulus` and `‖p.2‖ ≤ R_out`. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
lemma cdx25B2_exists_gl2_pos_path
    (M : Euc 2 →L[ℝ] Euc 2) (hdet : 0 < LinearMap.det M.toLinearMap) :
    ∃ (γ : ℝ → (Euc 2 →L[ℝ] Euc 2)) (C : ℝ), 1 ≤ C ∧ ContDiff ℝ ∞ γ ∧
      γ 0 = ContinuousLinearMap.id ℝ (Euc 2) ∧ γ 1 = M ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → Bijective (γ t)) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖γ t‖ ≤ C) := by
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let m00 : ℝ := (M e0) 0; let m10 : ℝ := (M e0) 1
  let m01 : ℝ := (M e1) 0; let m11 : ℝ := (M e1) 1
  have hdet_eq : LinearMap.det M.toLinearMap = m00 * m11 - m01 * m10 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have h0 : b 0 = e0 := by ext i; fin_cases i <;> simp [b, e0, EuclideanSpace.basisFun_apply]
    have h1 : b 1 = e1 := by ext i; fin_cases i <;> simp [b, e1, EuclideanSpace.basisFun_apply]
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, h0, h1]
    have hc (v : Euc 2) (i : Fin 2) : b.repr v i = v i := by
      simp [b, EuclideanSpace.basisFun_repr]
    rw [hc, hc, hc, hc]
  have hdet_pos : 0 < m00 * m11 - m01 * m10 := hdet_eq ▸ hdet
  have hsq_pos : 0 < m00 ^ 2 + m10 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : m00 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    have h1 : m10 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    rw [h0, h1] at hdet_pos; norm_num at hdet_pos
  let a : ℝ := Real.sqrt (m00 ^ 2 + m10 ^ 2)
  have ha0 : 0 < a := Real.sqrt_pos.mpr hsq_pos
  have ha_sq : a ^ 2 = m00 ^ 2 + m10 ^ 2 := Real.sq_sqrt hsq_pos.le
  let z : ℂ := ⟨m00, m10⟩
  have hz_ne : z ≠ 0 := fun h => by
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    dsimp [z] at hre him; rw [hre, him] at hsq_pos; norm_num at hsq_pos
  have hz_norm : ‖z‖ = a := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp [z, a]; ring_nf
  let θ : ℝ := Complex.arg z
  have hcos : Real.cos θ = m00 / a := by
    rw [← hz_norm]; exact Complex.cos_arg hz_ne
  have hsin : Real.sin θ = m10 / a := by
    rw [← hz_norm]; exact Complex.sin_arg z
  let b_u : ℝ := (m00 * m01 + m10 * m11) / a
  let d_u : ℝ := (m00 * m11 - m01 * m10) / a
  have hd0 : 0 < d_u := div_pos hdet_pos ha0
  let mkLin (c00 c01 c10 c11 : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![c00 * v 0 + c01 * v 1, c10 * v 0 + c11 * v 1]
        map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }
  have hmkLin_cd {f00 f01 f10 f11 : ℝ → ℝ}
      (h00 : ContDiff ℝ ∞ f00) (h01 : ContDiff ℝ ∞ f01)
      (h10 : ContDiff ℝ ∞ f10) (h11 : ContDiff ℝ ∞ f11) :
      ContDiff ℝ ∞ (fun t => mkLin (f00 t) (f01 t) (f10 t) (f11 t)) := by
    let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    have hEq : (fun t => mkLin (f00 t) (f01 t) (f10 t) (f11 t)) =
        fun t =>
          (f00 t • (p0.smulRight e0) + f01 t • (p1.smulRight e0)) +
          (f10 t • (p0.smulRight e1) + f11 t • (p1.smulRight e1)) := by
      funext t; ext v i; fin_cases i <;> simp [mkLin, p0, p1, e0, e1]
    rw [hEq]
    exact ((h00.smul contDiff_const).add (h01.smul contDiff_const)).add
      ((h10.smul contDiff_const).add (h11.smul contDiff_const))
  let R (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
    mkLin (Real.cos (t * θ)) (-Real.sin (t * θ)) (Real.sin (t * θ)) (Real.cos (t * θ))
  let U (t : ℝ) : Euc 2 →L[ℝ] Euc 2 :=
    mkLin ((1 - t) + t * a) (t * b_u) 0 ((1 - t) + t * d_u)
  let γ (t : ℝ) : Euc 2 →L[ℝ] Euc 2 := (R t).comp (U t)
  have hR_cd : ContDiff ℝ ∞ R :=
    hmkLin_cd (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
      (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).neg
      (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))
      (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
  have hU_cd : ContDiff ℝ ∞ U :=
    hmkLin_cd ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
      (contDiff_id.mul contDiff_const) contDiff_const
      ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
  have hγ_cd : ContDiff ℝ ∞ γ := hR_cd.clm_comp hU_cd
  have hγ0 : γ 0 = ContinuousLinearMap.id ℝ (Euc 2) := by
    ext v i; fin_cases i <;> simp [γ, R, U, mkLin]
  have hγ1 : γ 1 = M := by
    have hM_eq (v : Euc 2) : M v = v 0 • M e0 + v 1 • M e1 := by
      have hv : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul]
    ext v i
    rw [hM_eq v]
    fin_cases i
    · change Real.cos (1 * θ) * (((1 - 1) + 1 * a) * v 0 + 1 * b_u * v 1) +
        -Real.sin (1 * θ) * (0 * v 0 + ((1 - 1) + 1 * d_u) * v 1) = v 0 * m00 + v 1 * m01
      rw [one_mul, hcos, hsin]; dsimp [b_u, d_u]; field_simp [ha0.ne']; ring_nf; rw [ha_sq]; ring
    · change Real.sin (1 * θ) * (((1 - 1) + 1 * a) * v 0 + 1 * b_u * v 1) +
        Real.cos (1 * θ) * (0 * v 0 + ((1 - 1) + 1 * d_u) * v 1) = v 0 * m10 + v 1 * m11
      rw [one_mul, hcos, hsin]; dsimp [b_u, d_u]; field_simp [ha0.ne']; ring_nf; rw [ha_sq]; ring
  have hR_norm (t : ℝ) (v : Euc 2) : ‖R t v‖ = ‖v‖ := by
    have hsq : ‖R t v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [R, mkLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsc := Real.cos_sq_add_sin_sq (t * θ)
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [norm_nonneg (R t v), norm_nonneg v]
  have hγ_bij (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Bijective (γ t) := by
    suffices hinj : Injective (γ t) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have hU0 : U t v = 0 := by
      have h1 : ‖U t v‖ = 0 := by rw [← hR_norm t (U t v)]; change ‖γ t v‖ = 0; rw [hv, norm_zero]
      exact norm_eq_zero.mp h1
    have h1 := congrArg (fun x : Euc 2 => x 1) hU0
    have h0 := congrArg (fun x : Euc 2 => x 0) hU0
    simp only [U, mkLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, PiLp.zero_apply] at h0 h1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_left fun h => by
      have : t = 1 := by nlinarith [mul_nonneg ht0 hd0.le]
      subst this; linarith
    rw [hv1, mul_zero, add_zero] at h0
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left fun h => by
      have : t = 1 := by nlinarith [mul_nonneg ht0 ha0.le]
      subst this; linarith
    ext i; fin_cases i <;> assumption
  let C : ℝ := 2 + a + |b_u| + d_u
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg b_u]
  refine ⟨γ, C, hC1, hγ_cd, hγ0, hγ1, hγ_bij, fun t ht0 ht1 => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
  change ‖R t (U t v)‖ ≤ C * ‖v‖
  rw [hR_norm t (U t v)]
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have hu0 : |(U t v) 0| ≤ (1 + a + |b_u|) * ‖v‖ := by
    change |((1 - t) + t * a) * v 0 + t * b_u * v 1| ≤ _
    calc |((1 - t) + t * a) * v 0 + t * b_u * v 1|
        ≤ |((1 - t) + t * a) * v 0| + |t * b_u * v 1| := abs_add_le _ _
      _ = ((1 - t) + t * a) * |v 0| + t * |b_u| * |v 1| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by nlinarith [ha0, ht0, ht1]), abs_of_nonneg ht0]
      _ ≤ (1 + a) * ‖v‖ + |b_u| * ‖v‖ := add_le_add
          (mul_le_mul (by nlinarith [ha0, ht0, ht1]) hv0 (abs_nonneg _) (by linarith))
          (mul_le_mul (by nlinarith [abs_nonneg b_u, ht0, ht1]) hv1 (abs_nonneg _) (abs_nonneg _))
      _ = (1 + a + |b_u|) * ‖v‖ := by ring
  have hu1 : |(U t v) 1| ≤ (1 + d_u) * ‖v‖ := by
    change |0 * v 0 + ((1 - t) + t * d_u) * v 1| ≤ _
    rw [zero_mul, zero_add, abs_mul, abs_of_nonneg (by nlinarith [hd0, ht0, ht1])]
    exact mul_le_mul (by nlinarith [hd0, ht0, ht1]) hv1 (abs_nonneg _) (by linarith)
  have hnorm_le : ‖U t v‖ ≤ |(U t v) 0| + |(U t v) 1| := by
    have hsq := EuclideanSpace.norm_sq_eq (U t v)
    rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [hsq, norm_nonneg (U t v), abs_nonneg ((U t v) 0), abs_nonneg ((U t v) 1),
      sq_abs ((U t v) 0), sq_abs ((U t v) 1)]
  dsimp [C]; linarith

/-- Radial-reversing 2D diffeomorphism `v(u) = (R_out - 2*(R_out - r_mid)*(‖u‖ - 1)) • (‖u‖⁻¹ • u)`
mapping `{1 ≤ ‖u‖ ≤ 3/2}` onto `{r_mid ≤ ‖v‖ ≤ R_out}` smoothly and bijectively. -/
lemma cdx25B2_radialReverse2D_props {r_mid R_out : ℝ} (hrm : 0 < r_mid) (hlt : r_mid < R_out) :
    let r : ℝ → ℝ := fun t => R_out - 2 * (R_out - r_mid) * (t - 1)
    let v : Euc 2 → Euc 2 := fun u => (r ‖u‖ / ‖u‖) • u
    ∃ U₂ : Set (Euc 2), IsOpen U₂ ∧
      {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U₂ ∧
      (∀ u ∈ U₂, 1 / 2 < ‖u‖ ∧ 0 < r ‖u‖ ∧ r ‖u‖ < R_out + (R_out - r_mid)) ∧
      ContDiffOn ℝ ∞ v U₂ ∧
      (∀ u ∈ U₂, Bijective (fderiv ℝ v u)) ∧
      InjOn v {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ∧
      (∀ u ∈ U₂, ‖v u‖ = r ‖u‖) := by
  intro r v
  let U₂ : Set (Euc 2) := {u : Euc 2 | 1 / 2 < ‖u‖ ∧ ‖u‖ < 2 ∧ 0 < r ‖u‖ ∧ r ‖u‖ < R_out + (R_out - r_mid)}
  have hr_cd : ContDiff ℝ ∞ r := contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hnorm_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => ‖u‖) U₂ := fun u hu =>
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith [hu.1]))).contDiffWithinAt
  have hv_cd : ContDiffOn ℝ ∞ v U₂ := by
    have hnum : ContDiffOn ℝ ∞ (fun u : Euc 2 => r ‖u‖) U₂ := hr_cd.comp_contDiffOn hnorm_cd
    exact (hnum.div hnorm_cd fun u hu => by linarith [hu.1]).smul contDiffOn_id
  have hU₂_open : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const (hr_cd.continuous.comp continuous_norm)).inter
          (isOpen_lt (hr_cd.continuous.comp continuous_norm) continuous_const)))
  have hU₂_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U₂ := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2], by dsimp [r]; nlinarith [hu.1, hu.2],
     by dsimp [r]; nlinarith [hu.1, hu.2]⟩
  have hv_norm : ∀ u ∈ U₂, ‖v u‖ = r ‖u‖ := fun u hu => by
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hu.2.2.1.le (by linarith [hu.1])),
      div_mul_cancel₀ _ (by linarith [hu.1])]
  have hv_bij : ∀ u ∈ U₂, Bijective (fderiv ℝ v u) := fun u hu => by
    suffices hinj : Injective (fderiv ℝ v u) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [hu.1])
    have hline : HasDerivAt (fun t : ℝ => u + t • h) h 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u).congr_deriv (one_smul ℝ h)
    have hγ : HasDerivAt (fun t : ℝ => v (u + t • h)) 0 0 := by
      have hd : HasFDerivAt v (fderiv ℝ v u) (u + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]
        exact ((hv_cd.contDiffAt (hU₂_open.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
      have h2 := hd.comp_hasDerivAt 0 hline
      rwa [show (fderiv ℝ v u) h = 0 from hh] at h2
    have hn_d : HasDerivAt (fun t : ℝ => ‖u + t • h‖) (‖u‖⁻¹ * inner ℝ u h) 0 := by
      have hsq : HasDerivAt (fun t : ℝ => ‖u + t • h‖ ^ 2) (2 * inner ℝ u h) 0 := by
        have h1 : (fun t : ℝ => ‖u + t • h‖ ^ 2) = fun t => ‖u‖ ^ 2 + 2 * inner ℝ u h * t + ‖h‖ ^ 2 * t ^ 2 := by
          funext t; rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring
        rw [h1]
        exact (((hasDerivAt_const (0 : ℝ) (‖u‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * inner ℝ u h))).add
          (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖h‖ ^ 2)))).congr_deriv (by ring)
      have hsq0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖u + (0 : ℝ) • h‖ ^ 2))) (‖u + (0 : ℝ) • h‖ ^ 2) := by
        rw [zero_smul, add_zero]; exact Real.hasDerivAt_sqrt (by positivity : ‖u‖ ^ 2 ≠ 0)
      have hcomp := hsq0.comp 0 hsq
      refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => (Real.sqrt_sq (norm_nonneg _)).symm)).congr_deriv ?_
      simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg u)]; field_simp [norm_ne_zero_iff.mpr hu_ne]
    have hv_norm_d : HasDerivAt (fun t : ℝ => ‖v (u + t • h)‖) (-2 * (R_out - r_mid) * (‖u‖⁻¹ * inner ℝ u h)) 0 := by
      have hu0 : (fun t : ℝ => u + t • h) 0 ∈ U₂ := by simpa using hu
      have hev : (fun t : ℝ => ‖v (u + t • h)‖) =ᶠ[nhds (0 : ℝ)] (r ∘ fun t : ℝ => ‖u + t • h‖) :=
        (hline.continuousAt.eventually (hU₂_open.mem_nhds hu0)).mono fun t ht => hv_norm _ ht
      have hrd : HasDerivAt r (-2 * (R_out - r_mid)) ‖u + (0 : ℝ) • h‖ := by
        rw [zero_smul, add_zero]
        exact ((hasDerivAt_const ‖u‖ R_out).sub
          (((hasDerivAt_id ‖u‖).sub_const 1).const_mul (2 * (R_out - r_mid)))).congr_deriv (by ring)
      exact (hrd.comp 0 hn_d).congr_of_eventuallyEq hev
    have hv_norm_0 : HasDerivAt (fun t : ℝ => ‖v (u + t • h)‖) 0 0 := by
      have hv_ne : v u ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm u hu]; exact hu.2.2.1.ne')
      have hd0 : HasFDerivAt (fun x : Euc 2 => ‖x‖) (fderiv ℝ (fun x : Euc 2 => ‖x‖) (v u)) (v (u + (0 : ℝ) • h)) := by
        rw [zero_smul, add_zero]
        exact ((childBAnn_norm_euc2_fderiv_bound hv_ne).1.differentiableAt (by simp)).hasFDerivAt
      exact (hd0.comp_hasDerivAt 0 hγ).congr_deriv (map_zero _)
    have hinner0 : inner ℝ u h = 0 := by
      have h1 := hv_norm_d.unique hv_norm_0
      have h2 : (-2 * (R_out - r_mid) * ‖u‖⁻¹) * inner ℝ u h = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by linarith) (inv_ne_zero (by linarith [hu.1])))
    have hcoeff_d : HasDerivAt (fun t : ℝ => r ‖u + t • h‖ / ‖u + t • h‖) 0 0 := by
      have hrd : HasDerivAt (fun t : ℝ => r ‖u + t • h‖) 0 0 := by
        have h1 : HasDerivAt r (-2 * (R_out - r_mid)) ‖u + (0 : ℝ) • h‖ := by
          rw [zero_smul, add_zero]
          exact ((hasDerivAt_const ‖u‖ R_out).sub
            (((hasDerivAt_id ‖u‖).sub_const 1).const_mul (2 * (R_out - r_mid)))).congr_deriv (by ring)
        exact (h1.comp 0 hn_d).congr_deriv (show -2 * (R_out - r_mid) * (‖u‖⁻¹ * inner ℝ u h) = 0 by rw [hinner0]; ring)
      have hnd0 : HasDerivAt (fun t : ℝ => ‖u + t • h‖) 0 0 := hn_d.congr_deriv (by rw [hinner0]; ring)
      exact (hrd.div hnd0 (by rw [zero_smul, add_zero]; linarith [hu.1])).congr_deriv (by ring)
    have hsmul : HasDerivAt (fun t : ℝ => v (u + t • h)) ((r ‖u‖ / ‖u‖) • h) 0 := by
      exact (hcoeff_d.smul hline).congr_deriv (by simp)
    have h0 := hsmul.unique hγ
    exact (smul_eq_zero.mp h0).resolve_left (div_ne_zero hu.2.2.1.ne' (by linarith [hu.1]))
  have hv_inj : InjOn v {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hn1 : ‖v u₁‖ = r ‖u₁‖ := hv_norm u₁ (hU₂_sub hu₁)
    have hn2 : ‖v u₂‖ = r ‖u₂‖ := hv_norm u₂ (hU₂_sub hu₂)
    have hr_eq : r ‖u₁‖ = r ‖u₂‖ := by rw [← hn1, ← hn2, hEq]
    have hnu_eq : ‖u₁‖ = ‖u₂‖ := by dsimp [r] at hr_eq; nlinarith
    have hc_pos : 0 < r ‖u₁‖ / ‖u₁‖ := div_pos (hU₂_sub hu₁).2.2.1 (by linarith [hu₁.1])
    change (r ‖u₁‖ / ‖u₁‖) • u₁ = (r ‖u₂‖ / ‖u₂‖) • u₂ at hEq
    rw [hnu_eq] at hEq
    exact smul_right_injective (Euc 2) (by rw [← hnu_eq]; exact hc_pos.ne') hEq
  exact ⟨U₂, hU₂_open, hU₂_sub, fun u hu => ⟨hu.1, hu.2.2.1, hu.2.2.2⟩, hv_cd, hv_bij, hv_inj, hv_norm⟩

/-- **Phase A of the Euclidean seam bridge**: pure base-coordinate affine-fiber radial descent
from `(a_exit + δ_out • tgReflY2D flipW w, R_out • u)` at `‖u‖ = 1` onto
`(T₁(q_ex, r_mid • u) + δ_tor • A_T(r_mid • u)(L_end w), r_mid • u)` at `‖u‖ = 3/2`. -/
theorem cdx25B2_seamBridge_phaseA
    (T : Euc4 → Euc4) {W_t : Set Euc4} (hWt_open : IsOpen W_t)
    {p₀ q_ex a_exit : Euc 2} {δ₀ ε₀ M_T r_mid R_out δ_out δ_tor : ℝ}
    (hT_cd : ContDiffOn ℝ ∞ T W_t)
    (hBox_sub : childBAnnProdBox p₀ (2 * δ₀) (1 + 2 * ε₀) ⊆ W_t)
    (hδ0 : 0 < δ₀) (hε0 : 0 < ε₀) (hMT1 : 1 ≤ M_T)
    (hqex : q_ex ∈ Metric.closedBall p₀ δ₀)
    (hδout0 : 0 < δ_out) (hδtor0 : 0 < δ_tor)
    (hrmid : 1 < r_mid) (hRout : r_mid < R_out) (hRout_le : R_out ≤ 1 + ε₀)
    (hBox_est : ∀ q ∈ childBAnnProdBox p₀ δ₀ (1 + ε₀),
      Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧ ‖fderiv ℝ T q‖ ≤ M_T)
    (flipW : Bool) (L_end : Euc 2 →L[ℝ] Euc 2)
    (hLend_bij : Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (hDet_pos : 0 < LinearMap.det ((euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, 0))).comp childBAnnInl4)).comp
      (L_end.comp (tgReflY2D flipW))).toLinearMap) :
    let A_T : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun v =>
      euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_ex, v))).comp childBAnnInl4)
    ∃ A : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, r_mid • q.1.1.1))) +
          δ_tor • A_T (r_mid • q.1.1.1) (L_end q.1.2.1), r_mid • q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        let r_z := R_out - 2 * (R_out - r_mid) * (‖(euc4ToEuc2Prod z).1‖ - 1)
        let v_z := (r_z / ‖(euc4ToEuc2Prod z).1‖) • (euc4ToEuc2Prod z).1
        let p := euc4ToEuc2Prod (A.F z)
        p.2 = v_z ∧ r_mid ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ R_out ∧
        (z ∈ cdx25B_openAnnulus → r_mid < ‖p.2‖) ∧
        (‖(euc4ToEuc2Prod z).1‖ ≤ 7 / 6 → p.1 ∈ Metric.closedBall a_exit δ_out) ∧
        (7 / 6 ≤ ‖(euc4ToEuc2Prod z).1‖ →
          ∃ c ∈ segment ℝ a_exit (euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v_z)))),
            ‖p.1 - c‖ ≤ M_T * δ_tor)) := by
  intro A_T
  obtain ⟨U₂, hU₂_open, hU₂_sub, hU₂_bd, hv_cd, hv_bij, hv_inj, hv_norm⟩ :=
    cdx25B2_radialReverse2D_props (by linarith : 0 < r_mid) hRout
  let r : ℝ → ℝ := fun t => R_out - 2 * (R_out - r_mid) * (t - 1)
  let v : Euc 2 → Euc 2 := fun u => (r ‖u‖ / ‖u‖) • u
  let M_gl : Euc 2 →L[ℝ] Euc 2 := (A_T 0).comp (L_end.comp (tgReflY2D flipW))
  obtain ⟨γ_GL, C_GL, hCGL1, hγ_cd, hγ_0, hγ_1, hγ_bij, hγ_bd⟩ :=
    cdx25B2_exists_gl2_pos_path M_gl hDet_pos
  let δ_gl : ℝ := min (δ_out / (2 * C_GL)) δ_tor
  have hδgl0 : 0 < δ_gl := lt_min (by positivity) hδtor0
  have hδgl_out : δ_gl ≤ δ_out := (min_le_left _ _).trans (div_le_self hδout0.le (by linarith))
  have hδgl_CGL : δ_gl * C_GL ≤ δ_out := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (δ_out / (2 * C_GL)) δ_tor) (by linarith : (0 : ℝ) ≤ C_GL)
    rw [show δ_out / (2 * C_GL) * C_GL = δ_out / 2 by field_simp [show C_GL ≠ 0 by linarith]] at h1; linarith
  have hδgl_tor : δ_gl ≤ δ_tor := min_le_right _ _
  let χ1 : ℝ → ℝ := fun t => Real.smoothTransition (24 * (t - 49 / 48))
  let χ2 : ℝ → ℝ := fun t => Real.smoothTransition (24 * (t - 13 / 12))
  let χ3 : ℝ → ℝ := fun t => Real.smoothTransition (12 * (t - 7 / 6))
  let χ4 : ℝ → ℝ := fun t => Real.smoothTransition (12 * (t - 31 / 24))
  have hst (a b : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (a * (t - b))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let sc (t : ℝ) : ℝ := δ_out + (δ_gl - δ_out) * χ1 t + (δ_tor - δ_gl) * χ4 t
  have hsc_cd : ContDiff ℝ ∞ sc := (contDiff_const.add (contDiff_const.mul (hst _ _))).add (contDiff_const.mul (hst _ _))
  have hsc_pos (t : ℝ) : 0 < sc t := by
    dsimp [sc, χ1, χ4]
    nlinarith [Real.smoothTransition.nonneg (24 * (t - 49 / 48)),
      Real.smoothTransition.le_one (24 * (t - 49 / 48)), Real.smoothTransition.nonneg (12 * (t - 31 / 24))]
  have hRefl_sq : (tgReflY2D flipW).comp (tgReflY2D flipW) = ContinuousLinearMap.id ℝ (Euc 2) := by
    ext x i; cases flipW <;> fin_cases i <;> simp [tgReflY2D]
  have hRefl_norm (x : Euc 2) : ‖tgReflY2D flipW x‖ = ‖x‖ := by
    cases flipW <;> simp [tgReflY2D, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hRefl_bij : Bijective (tgReflY2D flipW) := by
    refine ⟨fun x y h => ?_, fun y => ⟨tgReflY2D flipW y, ?_⟩⟩
    · have h1 := congrArg (tgReflY2D flipW) h
      simpa [ContinuousLinearMap.comp_apply] using (congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f x) hRefl_sq).symm.trans
        (h1.trans (congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f y) hRefl_sq))
    · exact congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f y) hRefl_sq
  have hBranch_eq : ∀ u : Euc 2, 9 / 8 < ‖u‖ → ‖u‖ ≤ 7 / 6 →
      sc ‖u‖ • (γ_GL (χ2 ‖u‖)).comp (tgReflY2D flipW) =
        sc ‖u‖ • (A_T (χ3 ‖u‖ • v u)).comp L_end := fun u hlo hhi => by
    dsimp only [χ2, χ3]
    rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 24 * (‖u‖ - 13 / 12)),
        Real.smoothTransition.zero_of_nonpos (by linarith : 12 * (‖u‖ - 7 / 6) ≤ 0), hγ_1, zero_smul]
    congr 1; apply ContinuousLinearMap.ext; intro x
    exact congrArg (fun y => A_T 0 (L_end y)) (show (tgReflY2D flipW) ((tgReflY2D flipW) x) = x from congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f x) hRefl_sq)
  let c_fun (u : Euc 2) : Euc 2 :=
    (1 - χ3 ‖u‖) • a_exit + χ3 ‖u‖ • euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v u)))
  let B_fun (u : Euc 2) : Euc 2 →L[ℝ] Euc 2 :=
    if ‖u‖ ≤ 55 / 48 then sc ‖u‖ • (γ_GL (χ2 ‖u‖)).comp (tgReflY2D flipW)
    else sc ‖u‖ • (A_T (χ3 ‖u‖ • v u)).comp L_end
  let Φ (z : Euc4) : Euc4 :=
    let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2
    euc2ProdToEuc4 (c_fun u + B_fun u w, v u)
  -- Open neighborhood of `1 ≤ ‖u‖ ≤ 3/2` where `v u` stays inside `ball 0 (1 + 3*ε₀/2)` and `B_fun u` stays bijective:
  let U_v0 : Set (Euc 2) := U₂ ∩ {u : Euc 2 | r ‖u‖ < 1 + 3 * ε₀ / 2}
  have hr_cont : Continuous (fun u : Euc 2 => r ‖u‖) :=
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).comp continuous_norm
  have hUv0_open : IsOpen U_v0 := hU₂_open.inter (isOpen_lt hr_cont continuous_const)
  have hUv0_sub : {u : Euc 2 | 1 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 2} ⊆ U_v0 := fun u hu =>
    ⟨hU₂_sub hu, by dsimp [r]; nlinarith [hu.1, hu.2, hRout_le, hε0]⟩
  have hv_in_Wt : ∀ u ∈ U_v0, euc2ProdToEuc4 (q_ex, v u) ∈ W_t := fun u hu => by
    have hr2 : r ‖u‖ < 1 + 3 * ε₀ / 2 := hu.2
    exact hBox_sub ⟨(q_ex, v u), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr (by rw [hv_norm u hu.1]; change r ‖u‖ ≤ _; linarith)⟩, rfl⟩
  have hχv_in_Wt : ∀ u ∈ U_v0, euc2ProdToEuc4 (q_ex, χ3 ‖u‖ • v u) ∈ W_t := fun u hu => by
    have h0 := Real.smoothTransition.nonneg (12 * (‖u‖ - 7 / 6))
    have h1 := Real.smoothTransition.le_one (12 * (‖u‖ - 7 / 6))
    have hr2 : r ‖u‖ < 1 + 3 * ε₀ / 2 := hu.2
    have hrpos : 0 < r ‖u‖ := (hU₂_bd u hu.1).2.1
    refine hBox_sub ⟨(q_ex, χ3 ‖u‖ • v u), ⟨Metric.closedBall_subset_closedBall (by linarith) hqex,
      mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg h0, hv_norm u hu.1]
    change χ3 ‖u‖ * r ‖u‖ ≤ 1 + 2 * ε₀
    nlinarith [show χ3 ‖u‖ ≤ 1 from h1]
  have hnorm_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => ‖u‖) U_v0 := fun u hu =>
    (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith [(hU₂_bd u hu.1).1]))).contDiffWithinAt
  have hc_cd : ContDiffOn ℝ ∞ c_fun U_v0 := by
    have hχ3u : ContDiffOn ℝ ∞ (fun u : Euc 2 => χ3 ‖u‖) U_v0 := (hst _ _).comp_contDiffOn hnorm_cd
    have hT1u : ContDiffOn ℝ ∞ (fun u : Euc 2 => euc4FstCLM (T (euc2ProdToEuc4 (q_ex, v u)))) U_v0 :=
      euc4FstCLM.contDiff.comp_contDiffOn (hT_cd.comp
        (euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (contDiffOn_const.prodMk (hv_cd.mono inter_subset_left)))
        hv_in_Wt)
    exact ((contDiffOn_const.sub hχ3u).smul contDiffOn_const).add (hχ3u.smul hT1u)
  have hB_cd : ContDiffOn ℝ ∞ B_fun U_v0 := by
    have hscu : ContDiffOn ℝ ∞ (fun u : Euc 2 => sc ‖u‖) U_v0 := hsc_cd.comp_contDiffOn hnorm_cd
    have hLeft_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => sc ‖u‖ • (γ_GL (χ2 ‖u‖)).comp (tgReflY2D flipW)) U_v0 := by
      have hγu : ContDiffOn ℝ ∞ (fun u : Euc 2 => γ_GL (χ2 ‖u‖)) U_v0 := hγ_cd.comp_contDiffOn ((hst _ _).comp_contDiffOn hnorm_cd)
      exact hscu.smul (((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip (tgReflY2D flipW)).contDiff.comp_contDiffOn hγu)
    have hRight_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => sc ‖u‖ • (A_T (χ3 ‖u‖ • v u)).comp L_end) U_v0 := by
      have hTfd : ContDiffOn ℝ ∞ (fderiv ℝ T) W_t := hT_cd.fderiv_of_isOpen hWt_open (m := ∞) (by simp)
      have hχv_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (q_ex, χ3 ‖u‖ • v u)) U_v0 :=
        euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
          (contDiffOn_const.prodMk (((hst _ _).comp_contDiffOn hnorm_cd).smul (hv_cd.mono inter_subset_left)))
      have hAT_cd : ContDiffOn ℝ ∞ (fun u : Euc 2 => A_T (χ3 ‖u‖ • v u)) U_v0 := by
        let post : (Euc4 →L[ℝ] Euc4) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
          ((ContinuousLinearMap.compL ℝ (Euc 2) Euc4 (Euc 2)).flip childBAnnInl4).comp
            (ContinuousLinearMap.compL ℝ Euc4 Euc4 (Euc 2) euc4FstCLM)
        exact post.contDiff.comp_contDiffOn (hTfd.comp hχv_cd hχv_in_Wt)
      exact hscu.smul (((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2) (Euc 2)).flip L_end).contDiff.comp_contDiffOn hAT_cd)
    intro u hu
    by_cases hlt : ‖u‖ < 7 / 6
    · have hEv : B_fun =ᶠ[nhds u] fun x => sc ‖x‖ • (γ_GL (χ2 ‖x‖)).comp (tgReflY2D flipW) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt) fun x hx => by
          dsimp [B_fun]; split_ifs with hle; exact rfl; exact (hBranch_eq x (by linarith) hx.le).symm
      exact (hLeft_cd.contDiffAt (hUv0_open.mem_nhds hu) |>.congr_of_eventuallyEq hEv).contDiffWithinAt
    · have hEv : B_fun =ᶠ[nhds u] fun x => sc ‖x‖ • (A_T (χ3 ‖x‖ • v x)).comp L_end :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (by linarith : (9 / 8 : ℝ) < ‖u‖))
          fun x hx => by dsimp [B_fun]; split_ifs with hle; exact hBranch_eq x hx (by linarith); exact rfl
      exact (hRight_cd.contDiffAt (hUv0_open.mem_nhds hu) |>.congr_of_eventuallyEq hEv).contDiffWithinAt
  have hB_bij_on_ann : ∀ u : Euc 2, 1 ≤ ‖u‖ → ‖u‖ ≤ 3 / 2 → Bijective (B_fun u) := fun u h1 h2 => by
    dsimp [B_fun]; split_ifs with hle
    · have hcomp := (hγ_bij (χ2 ‖u‖) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).comp hRefl_bij
      exact ⟨fun x y h => hcomp.1 (smul_right_injective (Euc 2) (hsc_pos ‖u‖).ne' h),
        fun y => let ⟨x, hx⟩ := hcomp.2 ((sc ‖u‖)⁻¹ • y)
          ⟨x, by change sc ‖u‖ • ((γ_GL (χ2 ‖u‖) ∘ tgReflY2D flipW) x) = y
                 rw [hx, smul_smul, mul_inv_cancel₀ (hsc_pos ‖u‖).ne', one_smul]⟩⟩
    · have h0 := Real.smoothTransition.nonneg (12 * (‖u‖ - 7 / 6))
      have h1' := Real.smoothTransition.le_one (12 * (‖u‖ - 7 / 6))
      have hmem : euc2ProdToEuc4 (q_ex, χ3 ‖u‖ • v u) ∈ childBAnnProdBox p₀ δ₀ (1 + ε₀) := by
        refine ⟨(q_ex, χ3 ‖u‖ • v u), ⟨hqex, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg h0, hv_norm u (hU₂_sub ⟨h1, h2⟩)]
        have hr_le : r ‖u‖ ≤ R_out := by dsimp [r]; nlinarith
        nlinarith [(hU₂_bd u (hU₂_sub ⟨h1, h2⟩)).2.1, hRout_le]
      have hcomp := (hBox_est _ hmem).1.comp hLend_bij
      exact ⟨fun x y h => hcomp.1 (smul_right_injective (Euc 2) (hsc_pos ‖u‖).ne' h),
        fun y => let ⟨x, hx⟩ := hcomp.2 ((sc ‖u‖)⁻¹ • y)
          ⟨x, by change sc ‖u‖ • ((A_T (χ3 ‖u‖ • v u) ∘ L_end) x) = y
                 rw [hx, smul_smul, mul_inv_cancel₀ (hsc_pos ‖u‖).ne', one_smul]⟩⟩
  let U_40 : Set Euc4 := euc4FstCLM ⁻¹' U_v0
  have hU40_open : IsOpen U_40 := hUv0_open.preimage euc4FstCLM.continuous
  have hAnn_U40 : cdx25B_annulus ⊆ U_40 := fun z hz => hUv0_sub ⟨hz.1, hz.2.1⟩
  have hΦ_cd : ContDiffOn ℝ ∞ Φ U_40 := by
    have hF1_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => c_fun (euc4FstCLM z) + B_fun (euc4FstCLM z) (euc4SndCLM z)) U_40 :=
      (hc_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).add
        ((hB_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).clm_apply euc4SndCLM.contDiff.contDiffOn)
    have hF2_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => v (euc4FstCLM z)) U_40 :=
      (hv_cd.mono inter_subset_left).comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz
    exact euc2ProdToEuc4CLM.contDiff.comp_contDiffOn (hF1_cd.prodMk hF2_cd)
  have hΦ_bij_ann : ∀ z ∈ cdx25B_annulus, Bijective (fderiv ℝ Φ z) := fun z hz => by
    suffices hinj : Injective (fderiv ℝ Φ z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
    let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2
    let du := (euc4ToEuc2Prod h).1; let dw := (euc4ToEuc2Prod h).2
    have hline : HasDerivAt (fun t : ℝ => z + t • h) h 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z).congr_deriv (one_smul ℝ h)
    have hγ : HasDerivAt (fun t : ℝ => Φ (z + t • h)) 0 0 := by
      have hd : HasFDerivAt Φ (fderiv ℝ Φ z) (z + (0 : ℝ) • h) := by
        simpa using ((hΦ_cd.contDiffAt (hU40_open.mem_nhds (hAnn_U40 hz))).differentiableAt (by simp)).hasFDerivAt
      have h2 := hd.comp_hasDerivAt 0 hline; rwa [show (fderiv ℝ Φ z) h = 0 from hh] at h2
    have hdu : du = 0 := by
      have hv_d : HasFDerivAt v (fderiv ℝ v u) (u + (0 : ℝ) • du) := by
        simpa using ((hv_cd.contDiffAt (hU₂_open.mem_nhds (hU₂_sub ⟨hz.1, hz.2.1⟩))).differentiableAt (by simp)).hasFDerivAt
      have ha := hv_d.comp_hasDerivAt 0
        ((((hasDerivAt_id (0 : ℝ)).smul_const du).const_add u).congr_deriv (one_smul ℝ du))
      have hb : HasDerivAt (fun t : ℝ => v (u + t • du)) 0 0 :=
        ((euc4SndCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by
            have hz1 : (euc4ToEuc2Prod (z + t • h)).1 = u + t • du := by
              change euc4FstCLM (z + t • h) = u + t • du; rw [map_add, map_smul]; rfl
            change v (u + t • du) = euc4SndCLM (Φ (z + t • h)); simp only [Φ, childBAnn_euc4Snd_mk, hz1])).congr_deriv
          (map_zero euc4SndCLM)
      exact (injective_iff_map_eq_zero _).mp (hv_bij u (hU₂_sub ⟨hz.1, hz.2.1⟩)).1 du (ha.unique hb)
    have hdw : dw = 0 := by
      have ha : HasDerivAt (fun t : ℝ => c_fun u + B_fun u (w + t • dw)) (B_fun u dw) 0 :=
        ((B_fun u).hasFDerivAt.comp_hasDerivAt 0
          ((((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add w).congr_deriv (one_smul ℝ dw))).const_add (c_fun u)
      have hb : HasDerivAt (fun t : ℝ => c_fun u + B_fun u (w + t • dw)) 0 0 :=
        ((euc4FstCLM.hasFDerivAt.comp_hasDerivAt 0 hγ).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by
            have hz1 : (euc4ToEuc2Prod (z + t • h)).1 = u := by
              change euc4FstCLM (z + t • h) = u; rw [map_add, map_smul]; change u + t • du = u; rw [hdu, smul_zero, add_zero]
            have hz2 : (euc4ToEuc2Prod (z + t • h)).2 = w + t • dw := by
              change euc4SndCLM (z + t • h) = w + t • dw; rw [map_add, map_smul]; rfl
            change c_fun u + B_fun u (w + t • dw) = euc4FstCLM (Φ (z + t • h)); simp only [Φ, childBAnn_euc4Fst_mk, hz1, hz2])).congr_deriv
          (map_zero euc4FstCLM)
      exact (injective_iff_map_eq_zero _).mp (hB_bij_on_ann u hz.1 hz.2.1).1 dw (ha.unique hb)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod h]; change euc2ProdToEuc4 (du, dw) = 0
    rw [hdu, hdw]; exact map_zero euc2ProdToEuc4CLM
  let U_4 : Set Euc4 := {z ∈ U_40 | Bijective (fderiv ℝ Φ z)}
  have hU4_open : IsOpen U_4 := childBAnn_isOpen_bij_fderiv4D hU40_open hΦ_cd
  have hAnn_U4 : cdx25B_annulus ⊆ U_4 := fun z hz => ⟨hAnn_U40 hz, hΦ_bij_ann z hz⟩
  have hΦ_inj : InjOn Φ cdx25B_annulus := fun z₁ hz₁ z₂ hz₂ hEq => by
    have hu_eq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      hv_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ (by simpa [Φ, childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hEq)
    have h1 : c_fun (euc4ToEuc2Prod z₁).1 + B_fun (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₁).2 =
        c_fun (euc4ToEuc2Prod z₁).1 + B_fun (euc4ToEuc2Prod z₁).1 (euc4ToEuc2Prod z₂).2 := by
      simpa [Φ, hu_eq, childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hEq
    have hw_eq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      (hB_bij_on_ann _ hz₁.1 hz₁.2.1).1 (add_left_cancel h1)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext hu_eq hw_eq)
  refine ⟨{
    U := U_4, F := Φ, hU := hU4_open, hSub := hAnn_U4
    hcd := contMDiffOn_iff_contDiffOn.mpr (hΦ_cd.mono (by exact fun _ h => h.1))
    hbij := fun z hz => by simpa [chartAt, Function.comp_def] using hz.2
    hinj := hΦ_inj }, ?_, ?_, ?_⟩
  · intro q
    have h1 : (euc4ToEuc2Prod (handleToEuc4 q.1)).1 = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (handleToEuc4 q.1)).2 = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hc1 : χ1 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hc2 : χ2 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hc3 : χ3 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hc4 : χ4 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [Φ, h1, h2, c_fun, B_fun, v, r, sc, hnq, hc1, hc2, hc3, hc4, hγ_0]
    norm_num
  · intro q
    have h1 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).1 = (3 / 2 : ℝ) • q.1.1.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : (euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))).2 = q.1.2.1 := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnq : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hc1 : χ1 (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hc3 : χ3 (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hc4 : χ4 (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have hv32 : v ((3 / 2 : ℝ) • q.1.1.1) = r_mid • q.1.1.1 := by
      dsimp [v, r]; rw [hnq, smul_smul]; congr 1; ring
    have hnot : ¬ ((3 / 2 : ℝ) ≤ 55 / 48) := by norm_num
    simp only [Φ, h1, h2, c_fun, B_fun, sc, hnq, hc1, hc3, hc4, hv32, hnot, ↓reduceIte]
    simp
  · intro z hz
    let u := (euc4ToEuc2Prod z).1; let w := (euc4ToEuc2Prod z).2
    have hp1 : (euc4ToEuc2Prod (Φ z)).1 = c_fun u + B_fun u w := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hp2 : (euc4ToEuc2Prod (Φ z)).2 = v u := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hvn : ‖v u‖ = r ‖u‖ := hv_norm u (hU₂_sub ⟨hz.1, hz.2.1⟩)
    refine ⟨hp2, by rw [hp2, hvn]; dsimp [r]; nlinarith [hz.1, hz.2.1],
      by rw [hp2, hvn]; dsimp [r]; nlinarith [hz.1, hz.2.1],
      fun ho => by rw [hp2, hvn]; dsimp [r]; nlinarith [ho.2.1], fun hle => ?_, fun hge => ?_⟩
    · have hc3 : χ3 ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hc4 : χ4 ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hc_eq : c_fun u = a_exit := by dsimp [c_fun]; rw [hc3]; simp
      rw [hp1, hc_eq, mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hB_eq : B_fun u = sc ‖u‖ • (γ_GL (χ2 ‖u‖)).comp (tgReflY2D flipW) := by
        dsimp [B_fun]; split_ifs with h55
        · rfl
        · exact (hBranch_eq u (by linarith) (by linarith)).symm
      rw [hB_eq]; change ‖sc ‖u‖ • γ_GL (χ2 ‖u‖) (tgReflY2D flipW w)‖ ≤ δ_out
      rw [norm_smul, Real.norm_of_nonneg (hsc_pos ‖u‖).le]
      by_cases h13 : ‖u‖ ≤ 13 / 12
      · have hc2 : χ2 ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hc2, hγ_0]; change sc ‖u‖ * ‖tgReflY2D flipW w‖ ≤ δ_out
        rw [hRefl_norm]
        have hsc_le : sc ‖u‖ ≤ δ_out := by
          dsimp [sc]; rw [hc4]
          have := Real.smoothTransition.nonneg (24 * (‖u‖ - 49 / 48))
          nlinarith
        nlinarith [hz.2.2, norm_nonneg w, hsc_pos ‖u‖]
      · have hc1 : χ1 ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        have hsc_eq : sc ‖u‖ = δ_gl := by dsimp [sc]; rw [hc1, hc4]; ring
        have h20 := Real.smoothTransition.nonneg (24 * (‖u‖ - 13 / 12))
        have h21 := Real.smoothTransition.le_one (24 * (‖u‖ - 13 / 12))
        rw [hsc_eq]
        calc δ_gl * ‖γ_GL (χ2 ‖u‖) (tgReflY2D flipW w)‖
            ≤ δ_gl * (‖γ_GL (χ2 ‖u‖)‖ * ‖tgReflY2D flipW w‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hδgl0.le
          _ ≤ δ_gl * (C_GL * 1) := by
              rw [hRefl_norm]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hγ_bd _ h20 h21) hz.2.2 (norm_nonneg w) (by linarith)) hδgl0.le
          _ ≤ δ_out := by linarith
    · have hc1 : χ1 ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have h30 := Real.smoothTransition.nonneg (12 * (‖u‖ - 7 / 6))
      have h31 := Real.smoothTransition.le_one (12 * (‖u‖ - 7 / 6))
      have h40 := Real.smoothTransition.nonneg (12 * (‖u‖ - 31 / 24))
      have h41 := Real.smoothTransition.le_one (12 * (‖u‖ - 31 / 24))
      refine ⟨c_fun u, ⟨1 - χ3 ‖u‖, χ3 ‖u‖, by linarith, h30, by ring, rfl⟩, ?_⟩
      rw [hp1, add_sub_cancel_left]
      have hnot : ¬ (‖u‖ ≤ 55 / 48) := by linarith
      simp only [B_fun, hnot, ↓reduceIte]
      change ‖sc ‖u‖ • A_T (χ3 ‖u‖ • v u) (L_end w)‖ ≤ M_T * δ_tor
      rw [norm_smul, Real.norm_of_nonneg (hsc_pos ‖u‖).le]
      have hsc_le : sc ‖u‖ ≤ δ_tor := by dsimp [sc]; rw [hc1]; nlinarith
      have hmem : euc2ProdToEuc4 (q_ex, χ3 ‖u‖ • v u) ∈ childBAnnProdBox p₀ δ₀ (1 + ε₀) := by
        refine ⟨(q_ex, χ3 ‖u‖ • v u), ⟨hqex, mem_closedBall_zero_iff.mpr ?_⟩, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg h30, hvn]
        have hr_le : r ‖u‖ ≤ R_out := by dsimp [r]; nlinarith [hz.1]
        nlinarith [(hU₂_bd u (hU₂_sub ⟨hz.1, hz.2.1⟩)).2.1, hRout_le]
      have hAT_le : ‖A_T (χ3 ‖u‖ • v u)‖ ≤ M_T :=
        (childBAnn_opNorm_fst_inl _).trans (hBox_est _ hmem).2
      calc sc ‖u‖ * ‖A_T (χ3 ‖u‖ • v u) (L_end w)‖
          ≤ sc ‖u‖ * (‖A_T (χ3 ‖u‖ • v u)‖ * ‖L_end w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (hsc_pos ‖u‖).le
        _ ≤ δ_tor * (M_T * 1) := by
            rw [hLend_norm]
            exact mul_le_mul hsc_le (mul_le_mul hAT_le hz.2.2 (norm_nonneg w) (by linarith))
              (by positivity) hδtor0.le
        _ = M_T * δ_tor := by ring

#print axioms cdx25B2_exists_gl2_pos_path
#print axioms cdx25B2_radialReverse2D_props
#print axioms cdx25B2_seamBridge_phaseA

end Poincare4DModern.Core
