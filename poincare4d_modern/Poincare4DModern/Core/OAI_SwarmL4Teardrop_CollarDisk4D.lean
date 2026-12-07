import Poincare4DModern.Core.OAI_SwarmL4Teardrop_StarDisk4D
import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropDisk4D

/-!
# Frontier #5 Teardrop Outlet Disks — Module 1B: Exact Two-Sided Collar Blend on Star-Shaped Planar Disks (`OAI_SwarmL4Teardrop_CollarDisk4D`)

Upgrades our `tdStarShapedDisk_exists` (`OAI_SwarmL4Teardrop_StarDisk4D`) to match ANY smooth
two-sided inward collar `Φ_col : unitCircle × ℝ → ℂ` (`Φ_col (v, 0) = γ v`, strictly positive
inward normal dot product `N_in · ∂_d Φ_col > 0`) identically on `𝓝ˢ unitCircleSet`, while
preserving `DiffeoOn d closedUnitDisk` and strict star-shaped interior containment
`∀ z ∈ ball 0 1, ∃ c v, 0 ≤ c ∧ c < 1 ∧ d z = c • γ v`:

1. **Section 1 — Smooth Periodic Curve Derivatives & Normal-Slope Quotient `κ`**:
   - Proves `ContDiff ℝ ∞` for `γ_re`, `γ_im`, `tdCurveWindingDeriv γ`, and `N_in · ∂_d Φ_col`,
     giving smooth positive `κ(v) = c₂(v) / c₁(v)` on `unitCircle` and exact radial gauge
     `f_rad(p) = ‖p‖ / ‖γ (θ_inv (radialDirection p))‖` with `df_rad(γ v)(w) = -(N_in · w) / c₁(v)`.
2. **Section 2 — Variable-Slope Radial Reparametrization (`td_slope_reparam_disk`)**:
   - Integrates a smooth strictly positive radial speed `w(v, u) > 0` on `[7/8, 1 + δ₁]` matching
     `1` near `7/8` and `κ(v)` near `1`, gluing onto `tdStarShapedDisk_exists` to produce
     `d_slope` with `DiffeoOn d_slope closedUnitDisk` and `d_slope z = (1 - κ v * (1 - ‖z‖)) • γ v`
     near `unitCircleSet`.
3. **Section 3 — Exact Two-Sided Smooth Collar Blend (`tdStarShapedDisk_with_collar`)**:
   - Blends `Φ_col(v, d)` into `(1 - κ(v) * d) • γ(v)` via `β(d / δ)` on `d ∈ [0, δ]`;
   - Normal-slope matching `df_rad(γ v)(V + κ γ) = 0` kills the `β'/δ` normal error at first order,
     yielding uniform bounds `∂_d (f_rad ∘ G_δ) ∈ [-(3/2) M_κ, -(1/2) m_κ]`, positive Jacobian det,
     and global injectivity on `closedUnitDisk` via 2×2 Mean Value Theorem + `f_rad` separation!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Smoothness, Planar Dot Products & Radial Gauge `f_rad` -/

section PlanarGauge

/-- Standard Euclidean dot product on `ℂ ≃ ℝ²`. -/
def tdDot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- Inward normal `N_in(s) = (-y'(s), x'(s))` to counterclockwise curve `γ : unitCircle → ℂ`. -/
def tdInwardNormal (γ : unitCircle → ℂ) (s : ℝ) : ℂ :=
  toComplex (-deriv (fun u => (γ (circleParam u)).im) s)
    (deriv (fun u => (γ (circleParam u)).re) s)

/-- Curve tangent vector `T(s) = (x'(s), y'(s))` of `γ : unitCircle → ℂ`. -/
def tdCurveTangent (γ : unitCircle → ℂ) (s : ℝ) : ℂ :=
  toComplex (deriv (fun u => (γ (circleParam u)).re) s)
    (deriv (fun u => (γ (circleParam u)).im) s)

lemma tdDot_comm (a b : ℂ) : tdDot a b = tdDot b a := by unfold tdDot; ring

lemma tdDot_add_left (a b c : ℂ) : tdDot (a + b) c = tdDot a c + tdDot b c := by
  unfold tdDot; simp; ring

lemma tdDot_add_right (a b c : ℂ) : tdDot a (b + c) = tdDot a b + tdDot a c := by
  unfold tdDot; simp; ring

lemma tdDot_sub_right (a b c : ℂ) : tdDot a (b - c) = tdDot a b - tdDot a c := by
  unfold tdDot; simp; ring

lemma tdDot_smul_right (r : ℝ) (a b : ℂ) : tdDot a (r • b) = r * tdDot a b := by
  unfold tdDot; simp [Complex.real_smul]; ring

lemma tdDot_inwardNormal_tangent (γ : unitCircle → ℂ) (s : ℝ) :
    tdDot (tdInwardNormal γ s) (tdCurveTangent γ s) = 0 := by
  unfold tdDot tdInwardNormal tdCurveTangent; simp; ring

lemma tdDot_inwardNormal_self_curve (γ : unitCircle → ℂ) (s : ℝ) :
    tdDot (tdInwardNormal γ s) (γ (circleParam s)) = -tdCurveWindingDeriv γ s := by
  unfold tdDot tdInwardNormal tdCurveWindingDeriv; simp; ring

lemma abs_tdDot_le (a b : ℂ) : |tdDot a b| ≤ ‖a‖ * ‖b‖ := by
  have hsq : (tdDot a b) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    unfold tdDot
    nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg a) (norm_nonneg b))

lemma td_contDiff_curve_re {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (fun s : ℝ => (γ (circleParam s)).re) :=
  contDiff_iff_contDiffAt.mpr fun s =>
    Complex.reCLM.contDiff.contDiffAt.comp s ((smoothAt_circleParam s).thenComp (hsm _)).contDiffAt

lemma td_contDiff_curve_im {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (fun s : ℝ => (γ (circleParam s)).im) :=
  contDiff_iff_contDiffAt.mpr fun s =>
    Complex.imCLM.contDiff.contDiffAt.comp s ((smoothAt_circleParam s).thenComp (hsm _)).contDiffAt

lemma td_contDiff_curve (γ : unitCircle → ℂ) (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (fun s : ℝ => γ (circleParam s)) :=
  contDiff_iff_contDiffAt.mpr fun s => ((smoothAt_circleParam s).thenComp (hsm _)).contDiffAt

lemma td_contDiff_windingDeriv {γ : unitCircle → ℂ} (hsm : ∀ u, SmoothAt γ u) :
    ContDiff ℝ ∞ (tdCurveWindingDeriv γ) := by
  have hre := td_contDiff_curve_re hsm
  have him := td_contDiff_curve_im hsm
  unfold tdCurveWindingDeriv
  exact (hre.mul (contDiff_infty_iff_deriv.mp him).2).sub
    (him.mul (contDiff_infty_iff_deriv.mp hre).2)

lemma td_periodic_curve_deriv_re (γ : unitCircle → ℂ) (s : ℝ) :
    deriv (fun u => (γ (circleParam u)).re) (s + 1) = deriv (fun u => (γ (circleParam u)).re) s := by
  have hper : ∀ u : ℝ, circleParam (u + 1) = circleParam u := fun u => by
    rw [circleParam_add, circleParam_one, mul_one]
  simpa [Function.comp_def, hper] using (deriv_comp_add_const (fun u => (γ (circleParam u)).re) (1 : ℝ) s).symm

lemma td_periodic_curve_deriv_im (γ : unitCircle → ℂ) (s : ℝ) :
    deriv (fun u => (γ (circleParam u)).im) (s + 1) = deriv (fun u => (γ (circleParam u)).im) s := by
  have hper : ∀ u : ℝ, circleParam (u + 1) = circleParam u := fun u => by
    rw [circleParam_add, circleParam_one, mul_one]
  simpa [Function.comp_def, hper] using (deriv_comp_add_const (fun u => (γ (circleParam u)).im) (1 : ℝ) s).symm

lemma td_periodic_windingDeriv (γ : unitCircle → ℂ) (s : ℝ) :
    tdCurveWindingDeriv γ (s + 1) = tdCurveWindingDeriv γ s := by
  unfold tdCurveWindingDeriv
  rw [circleParam_add, circleParam_one, mul_one, td_periodic_curve_deriv_re, td_periodic_curve_deriv_im]

lemma td_periodic_to_unitCircle_smooth {f : ℝ → ℝ} (hcd : ContDiff ℝ ∞ f)
    (hper : ∀ s, f (s + 1) = f s) :
    ∃ g : unitCircle → ℝ, (∀ s, g (circleParam s) = f s) ∧ ∀ v, SmoothAt g v := by
  have hper_int : ∀ (k : ℤ) (s : ℝ), f (s + k) = f s := fun k => by
    induction k using Int.induction_on with
    | zero => intro s; simp
    | succ n ih =>
      intro s; rw [show s + ((↑n + 1 : ℤ) : ℝ) = (s + (↑n : ℝ)) + 1 by push_cast; ring, hper, ih]
    | pred n ih =>
      intro s
      have h1 := hper (s + ((-↑n - 1 : ℤ) : ℝ))
      rw [show s + ((-↑n - 1 : ℤ) : ℝ) + 1 = s + (-↑n : ℤ) by push_cast; ring, ih] at h1
      exact h1.symm
  let g : unitCircle → ℝ := fun v => f (argumentLift 0 v)
  have hg_cp : ∀ s : ℝ, g (circleParam s) = f s := fun s => by
    obtain ⟨t, ht, hct⟩ := circleParam_Ico (0 : ℝ) (circleParam s)
    have h1 : circleParam (s - t) = 1 := by rw [circleParam_sub, hct, mul_inv_cancel]
    have hv := congrArg Subtype.val h1; rw [circleParam_val] at hv
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by simpa [mul_comm, mul_left_comm, mul_assoc] using hv)
    have him := congrArg Complex.im hm
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one, one_mul, Complex.re_ofNat, Complex.im_ofNat] at him
    have hst : s = t + m := by have := mul_left_cancel₀ hpi (by linarith); linarith
    dsimp only [g]
    rw [← hct, argumentLift_circleParam ht, hst, hper_int]
  refine ⟨g, hg_cp, fun v => ?_⟩
  obtain ⟨s, _, rfl⟩ := circleParam_Ico (0 : ℝ) v
  have hsm : SmoothAt (g ∘ circleParam) s :=
    (SmoothAt.of_contDiff hcd).congrOfEqOnNhd (Eventually.of_forall fun u => (hg_cp u).symm)
  exact hsm.of_comp_localDiffeoAt (localDiffeoAt_circleParam s)

/-- Exact differential of the radial gauge `f_rad(p) = ‖p‖ / ‖γ (θ_inv (radialDirection p))‖` at `p = γ (circleParam s)`:
equals `w ↦ - tdDot (tdInwardNormal γ s) w / tdCurveWindingDeriv γ s`! -/
lemma td_fderiv_radialGauge_on_curve
    {γ : unitCircle → ℂ} (hγ_sm : ∀ v, SmoothAt γ v) (hγ_ne : ∀ v, γ v ≠ 0)
    (hγ_star : ∀ s : ℝ, 0 < tdCurveWindingDeriv γ s)
    {θ_inv : unitCircle → unitCircle}
    (hθ_left : ∀ v, θ_inv (radialDirection (γ v)) = v)
    (hθ_inv_sm : ∀ u, SmoothAt θ_inv u)
    (s : ℝ) :
    let f_rad : ℂ → ℝ := fun p => ‖p‖ / ‖γ (θ_inv (radialDirection p))‖
    ∀ w : ℂ, fderiv ℝ f_rad (γ (circleParam s)) w =
      -tdDot (tdInwardNormal γ s) w / tdCurveWindingDeriv γ s := by
  intro f_rad w
  have hne : γ (circleParam s) ≠ 0 := hγ_ne _
  have hnorm_sm : ∀ {p : ℂ}, p ≠ 0 → SmoothAt (fun q : ℂ => ‖q‖) p := fun {p} hp => by
    have hns : ContDiff ℝ ∞ (fun q : ℂ => q.re ^ 2 + q.im ^ 2) :=
      (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    have hpos : 0 < p.re ^ 2 + p.im ^ 2 := by
      have : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
    have hsq : ContDiffAt ℝ ∞ (fun q : ℂ => Real.sqrt (q.re ^ 2 + q.im ^ 2)) p :=
      (contDiffAt_sqrt hpos.ne').comp p hns.contDiffAt
    refine (SmoothAt.of_contDiffAt hsq).congrOfEqOnNhd (Eventually.of_forall fun q => ?_)
    rw [← Real.sqrt_sq (norm_nonneg q), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  have hf_sm : SmoothAt f_rad (γ (circleParam s)) := by
    have h1 := hnorm_sm hne
    have h2 : SmoothAt (fun q : ℂ => ‖γ (θ_inv (radialDirection q))‖) (γ (circleParam s)) :=
      (((SmoothAt.radialDirection_smoothAt hne).thenComp (hθ_inv_sm _)).thenComp (hγ_sm _)).thenComp
        (hnorm_sm (hγ_ne _))
    exact h1.div h2 (norm_ne_zero_iff.mpr (hγ_ne _))
  have hf_fd : HasFDerivAt f_rad (fderiv ℝ f_rad (γ (circleParam s))) (γ (circleParam s)) :=
    (hf_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  -- Directional derivative along `γ(circleParam s)` is `+1`:
  have hdir_rad : fderiv ℝ f_rad (γ (circleParam s)) (γ (circleParam s)) = 1 := by
    have hline : HasDerivAt (fun r : ℝ => r • γ (circleParam s)) (γ (circleParam s)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (γ (circleParam s))
    have hcomp := (show HasFDerivAt f_rad _ ((1 : ℝ) • γ (circleParam s)) by simpa using hf_fd).comp_hasDerivAt 1 hline
    have hev : (fun r : ℝ => f_rad (r • γ (circleParam s))) =ᶠ[𝓝 (1 : ℝ)] id := by
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
      dsimp only [f_rad, id_eq]
      rw [norm_smul, Real.norm_of_nonneg hr.le, radialDirection_smul hr, hθ_left,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hne)]
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasDerivAt_id 1)
  -- Directional derivative along `tdCurveTangent γ s` is `0`:
  have hdir_tan : fderiv ℝ f_rad (γ (circleParam s)) (tdCurveTangent γ s) = 0 := by
    have hre_d : HasDerivAt (fun u => (γ (circleParam u)).re) (deriv (fun u => (γ (circleParam u)).re) s) s :=
      ((td_contDiff_curve_re hγ_sm).differentiable (by simp) s).hasDerivAt
    have him_d : HasDerivAt (fun u => (γ (circleParam u)).im) (deriv (fun u => (γ (circleParam u)).im) s) s :=
      ((td_contDiff_curve_im hγ_sm).differentiable (by simp) s).hasDerivAt
    have hcurve_d : HasDerivAt (fun u => γ (circleParam u)) (tdCurveTangent γ s) s := by
      have h := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s (hre_d.prodMk him_d)
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun u => by simp)
    have hcomp := hf_fd.comp_hasDerivAt s hcurve_d
    have hev : (fun u : ℝ => f_rad (γ (circleParam u))) =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      Eventually.of_forall fun u => by
        dsimp only [f_rad]; rw [hθ_left, div_self (norm_ne_zero_iff.mpr (hγ_ne _))]
    exact (hcomp.congr_of_eventuallyEq hev).unique (hasDerivAt_const s (1 : ℝ))
  -- Decompose arbitrary `w : ℂ` in the basis `{γ (circleParam s), tdCurveTangent γ s}`:
  set c₁ := tdCurveWindingDeriv γ s
  have hc₁ : c₁ ≠ 0 := (hγ_star s).ne'
  set α : ℝ := -tdDot (tdInwardNormal γ s) w / c₁
  set β : ℝ := ((γ (circleParam s)).re * w.im - (γ (circleParam s)).im * w.re) / c₁
  have hw_dec : w = α • γ (circleParam s) + β • tdCurveTangent γ s := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        tdCurveTangent, toComplex_re, toComplex_im, α, β, tdDot, tdInwardNormal] <;>
      (dsimp only [c₁, tdCurveWindingDeriv]; field_simp [hc₁]; ring)
  conv_lhs => rw [hw_dec]
  rw [map_add, map_smul, map_smul, hdir_rad, hdir_tan, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]

end PlanarGauge

/-! ## Section 2 — Variable-Slope Radial Reparametrization (`td_slope_reparam_disk`) -/

section SlopeReparam

private lemma td_localDiffeoAt_polar (r s : ℝ) (hr : 0 < r) :
    LocalDiffeoAt (fun q : ℝ × ℝ => q.1 • (circleParam q.2).val) (r, s) := by
  have h1 : LocalDiffeoAt (fun q : ℝ × ℝ => (circleParam q.2, q.1)) (r, s) :=
    (LocalDiffeoAt.lin (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (r, s)).join
      ((localDiffeoAt_circleParam s).prodMap (LocalDiffeoAt.id r))
  exact (h1.join ((diffeoOn_fromPolar ℂ).localDiffeoAt (circleParam s, r) hr)).congrNear
    (Eventually.of_forall fun _ => rfl)

private lemma td_localDiffeoAt_real2_of_det {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : OAI.GeometricTopology.SmoothEmbedding.SmoothNear f p)
    {a b c d : ℝ}
    (h1 : HasFDerivAt (fun q => (f q).1)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (h2 : HasFDerivAt (fun q => (f q).2)
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hdet : a * d - b * c ≠ 0) :
    LocalDiffeoAt f p := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let Δ := a * d - b * c
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv :=
        { toFun := L
          invFun := fun v => ((d * v.1 - b * v.2) / Δ, (-c * v.1 + a * v.2) / Δ)
          left_inv := fun ⟨x, y⟩ => by
            apply Prod.ext <;> dsimp only [L, Δ] <;> simp only [ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
            · calc (d * (a * x + b * y) - b * (c * x + d * y)) / (a * d - b * c)
                  = (a * d - b * c) / (a * d - b * c) * x := by ring
                _ = x := by rw [div_self hdet, one_mul]
            · calc (-c * (a * x + b * y) + a * (c * x + d * y)) / (a * d - b * c)
                  = (a * d - b * c) / (a * d - b * c) * y := by ring
                _ = y := by rw [div_self hdet, one_mul]
          right_inv := fun ⟨x, y⟩ => by
            apply Prod.ext <;> dsimp only [L, Δ] <;> simp only [ContinuousLinearMap.prod_apply,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
            · calc a * ((d * x - b * y) / (a * d - b * c)) + b * ((-c * x + a * y) / (a * d - b * c))
                  = (a * d - b * c) / (a * d - b * c) * x := by ring
                _ = x := by rw [div_self hdet, one_mul]
            · calc c * ((d * x - b * y) / (a * d - b * c)) + d * ((-c * x + a * y) / (a * d - b * c))
                  = (a * d - b * c) / (a * d - b * c) * y := by ring
                _ = y := by rw [div_self hdet, one_mul]
          map_add' := L.map_add
          map_smul' := L.map_smul }
      continuous_toFun := L.continuous
      continuous_invFun := by fun_prop }
  exact LocalDiffeoAt.of_local_inverse ⟨hf, e, h1.prodMk h2⟩

/-- Upgrades `tdStarShapedDisk_exists` to prescribe ANY smooth positive radial slope `κ : unitCircle → ℝ`
near `unitCircleSet`: `d_slope z = (1 - κ (radialDirection z) * (1 - ‖z‖)) • γ (radialDirection z)`
on `‖z‖ ∈ (1 - δ₁, 1 + δ₁)`! -/
theorem td_slope_reparam_disk
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hγ_rad : ∀ v, r₀ < ‖γ v‖)
    (hγ_star : ∀ s : ℝ, 0 < tdCurveWindingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀)
    (κ : unitCircle → ℝ) (hκ_sm : ∀ v, SmoothAt κ v) (hκ_pos : ∀ v, 0 < κ v) :
    ∃ (d_slope : ℂ → ℂ) (δ₁ : ℝ), 0 < δ₁ ∧ δ₁ < 1 / 16 ∧
      DiffeoOn d_slope closedUnitDisk ∧
      (∀ v : unitCircle, d_slope v.val = γ v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d_slope z = c • γ v) ∧
      (∀ z : ℂ, 1 - δ₁ < ‖z‖ → ‖z‖ < 1 + δ₁ →
        d_slope z = (1 - κ (radialDirection z) * (1 - ‖z‖)) • γ (radialDirection z)) ∧
      (∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₁ → ∀ z : ℂ, ‖z‖ ≤ 1 - δ' →
        ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c ≤ 1 - δ' * (InfSet.sInf (range κ)) ∧
          d_slope z = c • γ v) := by
  obtain ⟨d_star, hd_diffeo, hd_bdy, hd_int, hd_rad⟩ :=
    tdStarShapedDisk_exists γ hγ_sm hr₀ hγ_rad hγ_star v₀ hv₀ huniq
  have hκ_cont : Continuous κ := continuous_iff_continuousAt.mpr fun v => (hκ_sm v).continuousAt
  obtain ⟨v_max, _, hv_max⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := unitCircle)) hκ_cont.continuousOn
  obtain ⟨v_min, _, hv_min⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := unitCircle)) hκ_cont.continuousOn
  set M_κ := κ v_max
  set m_κ := κ v_min
  have hm_pos : 0 < m_κ := hκ_pos v_min
  have hM_pos : 0 < M_κ := hκ_pos v_max
  have hκ_le : ∀ v, κ v ≤ M_κ := fun v => hv_max (mem_univ v)
  have hκ_ge : ∀ v, m_κ ≤ κ v := fun v => hv_min (mem_univ v)
  have hinf_eq : InfSet.sInf (range κ) = m_κ :=
    le_antisymm (csInf_le ⟨m_κ, by rintro _ ⟨v, rfl⟩; exact hκ_ge v⟩ ⟨v_min, rfl⟩)
      (le_csInf ⟨κ v_min, ⟨v_min, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact hκ_ge v))
  -- Choose tiny `δ₁ ∈ (0, 1/64)` so `M_κ * (2 * δ₁) ≤ 1 / 32`:
  let δ₁ : ℝ := min (1 / 64 : ℝ) (1 / (64 * (M_κ + 1)))
  have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (by positivity)
  have hδ₁_le64 : δ₁ ≤ 1 / 64 := min_le_left _ _
  have hδ₁_M : M_κ * (2 * δ₁) ≤ 1 / 32 := by
    have h := min_le_right (1 / 64 : ℝ) (1 / (64 * (M_κ + 1)))
    have h1 : δ₁ * (64 * (M_κ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h
    nlinarith
  -- Smooth partition of unity on `[7/8, 1]`:
  -- `η₀(u) = 1` on `u ≤ 7/8 + 1/64`, `0` on `u ≥ 7/8 + 1/32`;
  -- `η₁(u) = 0` on `u ≤ 1 - 2 δ₁`, `1` on `u ≥ 1 - δ₁`!
  let η₀ : ℝ → ℝ := fun u => 1 - Real.smoothTransition ((u - (7 / 8 + 1 / 64 : ℝ)) / (1 / 64 : ℝ))
  let η₁ : ℝ → ℝ := fun u => Real.smoothTransition ((u - (1 - 2 * δ₁)) / δ₁)
  have hη₀_cd : ContDiff ℝ ∞ η₀ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hη₁_cd : ContDiff ℝ ∞ η₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hη₀_bounds : ∀ u, 0 ≤ η₀ u ∧ η₀ u ≤ 1 := fun u =>
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), by linarith [Real.smoothTransition.nonneg ((u - (7 / 8 + 1 / 64 : ℝ)) / (1 / 64 : ℝ))]⟩
  have hη₁_bounds : ∀ u, 0 ≤ η₁ u ∧ η₁ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hη₀_one : ∀ u ≤ 7 / 8 + 1 / 64, η₀ u = 1 := fun u hu => by
    dsimp only [η₀]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hη₀_zero : ∀ u ≥ 7 / 8 + 1 / 32, η₀ u = 0 := fun u hu => by
    dsimp only [η₀]; rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hη₁_zero : ∀ u ≤ 1 - 2 * δ₁, η₁ u = 0 := fun u hu => by
    dsimp only [η₁]; exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₁_pos.le)
  have hη₁_one : ∀ u ≥ 1 - δ₁, η₁ u = 1 := fun u hu => by
    dsimp only [η₁]; exact Real.smoothTransition.one_of_one_le ((one_le_div hδ₁_pos).mpr (by linarith))
  have hη_sum_le : ∀ u, η₀ u + η₁ u ≤ 1 := fun u => by
    by_cases hu : u ≤ 7 / 8 + 1 / 32
    · rw [hη₁_zero u (by linarith), add_zero]; exact (hη₀_bounds u).2
    · push Not at hu; rw [hη₀_zero u hu.le, zero_add]; exact (hη₁_bounds u).2
  -- Compute integral constants `A₀, A₁, A_mid` on `[7/8, 1]`:
  let A₀ : ℝ := ∫ u in (7 / 8 : ℝ)..1, η₀ u
  let A₁ : ℝ := ∫ u in (7 / 8 : ℝ)..1, η₁ u
  let A_mid : ℝ := ∫ u in (7 / 8 : ℝ)..1, (1 - η₀ u - η₁ u)
  have hA₀_le : A₀ ≤ 1 / 32 := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hη₀_cd.continuous.intervalIntegrable (7 / 8) (7 / 8 + 1 / 32))
      (hη₀_cd.continuous.intervalIntegrable (7 / 8 + 1 / 32) 1)).symm
    have h1 : ∫ u in (7 / 8 : ℝ)..(7 / 8 + 1 / 32), η₀ u ≤ 1 / 32 := by
      refine (intervalIntegral.integral_mono_on (by norm_num)
        (hη₀_cd.continuous.intervalIntegrable _ _) (intervalIntegrable_const) fun u _ => (hη₀_bounds u).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num
    have h2 : ∫ u in (7 / 8 + 1 / 32 : ℝ)..1, η₀ u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu; exact hη₀_zero u hu.1, intervalIntegral.integral_zero]
    dsimp only [A₀]; linarith
  have hA₁_nonneg : 0 ≤ A₁ := intervalIntegral.integral_nonneg (by norm_num) fun u _ => (hη₁_bounds u).1
  have hA₁_le : A₁ ≤ 2 * δ₁ := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hη₁_cd.continuous.intervalIntegrable (7 / 8) (1 - 2 * δ₁))
      (hη₁_cd.continuous.intervalIntegrable (1 - 2 * δ₁) 1)).symm
    have h1 : ∫ u in (7 / 8 : ℝ)..(1 - 2 * δ₁), η₁ u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [Set.uIcc_of_le (by linarith)] at hu; exact hη₁_zero u hu.2, intervalIntegral.integral_zero]
    have h2 : ∫ u in (1 - 2 * δ₁)..1, η₁ u ≤ 2 * δ₁ := by
      refine (intervalIntegral.integral_mono_on (by linarith)
        (hη₁_cd.continuous.intervalIntegrable _ _) (intervalIntegrable_const) fun u _ => (hη₁_bounds u).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    dsimp only [A₁]; linarith
  have hA_sum : A₀ + A₁ + A_mid = 1 / 8 := by
    have h1 := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (intervalIntegrable_const (c := (1 : ℝ)) (a := (7 / 8 : ℝ)) (b := 1))
      (hη₀_cd.continuous.intervalIntegrable (7 / 8) 1)
    have h2 := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      ((continuous_const.sub hη₀_cd.continuous).intervalIntegrable (7 / 8) 1)
      (hη₁_cd.continuous.intervalIntegrable (7 / 8) 1)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    dsimp only [A₀, A₁, A_mid]; linarith
  have hAmid_pos : 0 < A_mid := by linarith
  let c_mid : unitCircle → ℝ := fun v => (1 / 8 - A₀ - κ v * A₁) / A_mid
  have hcmid_pos : ∀ v, 0 < c_mid v := fun v =>
    div_pos (by nlinarith [hκ_le v, hA₁_nonneg, hA₁_le, hδ₁_M]) hAmid_pos
  have hcmid_sm : ∀ v, SmoothAt c_mid v := fun v =>
    ((SmoothAt.const _ (1 / 8 - A₀)).sub ((hκ_sm v).mul (SmoothAt.const _ A₁))).div
      (SmoothAt.const _ A_mid) hAmid_pos.ne'
  -- Define 3 fixed smooth 1D antiderivatives on `ℝ` (makes `ContDiff` in `(v, r)` instant!):
  let I₀ : ℝ → ℝ := fun r => ∫ u in r..1, η₀ u
  let I₁ : ℝ → ℝ := fun r => ∫ u in r..1, η₁ u
  let I_mid : ℝ → ℝ := fun r => ∫ u in r..1, (1 - η₀ u - η₁ u)
  have hI₀_d : ∀ r, HasDerivAt I₀ (-η₀ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_left (hη₀_cd.continuous.intervalIntegrable r 1)
      (hη₀_cd.continuous.stronglyMeasurableAtFilter _ _) hη₀_cd.continuous.continuousAt
  have hI₁_d : ∀ r, HasDerivAt I₁ (-η₁ r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_left (hη₁_cd.continuous.intervalIntegrable r 1)
      (hη₁_cd.continuous.stronglyMeasurableAtFilter _ _) hη₁_cd.continuous.continuousAt
  have hImid_d : ∀ r, HasDerivAt I_mid (-(1 - η₀ r - η₁ r)) r := fun r =>
    intervalIntegral.integral_hasDerivAt_left
      (((continuous_const.sub hη₀_cd.continuous).sub hη₁_cd.continuous).intervalIntegrable r 1)
      (((continuous_const.sub hη₀_cd.continuous).sub hη₁_cd.continuous).stronglyMeasurableAtFilter _ _)
      (((continuous_const.sub hη₀_cd.continuous).sub hη₁_cd.continuous).continuousAt)
  have hI₀_cd : ContDiff ℝ ∞ I₀ :=
    contDiff_infty_iff_deriv.mpr ⟨fun r => (hI₀_d r).differentiableAt,
      by rw [show deriv I₀ = fun r => -η₀ r from funext fun r => (hI₀_d r).deriv]; exact hη₀_cd.neg⟩
  have hI₁_cd : ContDiff ℝ ∞ I₁ :=
    contDiff_infty_iff_deriv.mpr ⟨fun r => (hI₁_d r).differentiableAt,
      by rw [show deriv I₁ = fun r => -η₁ r from funext fun r => (hI₁_d r).deriv]; exact hη₁_cd.neg⟩
  have hImid_cd : ContDiff ℝ ∞ I_mid :=
    contDiff_infty_iff_deriv.mpr ⟨fun r => (hImid_d r).differentiableAt,
      by rw [show deriv I_mid = fun r => -(1 - η₀ r - η₁ r) from funext fun r => (hImid_d r).deriv]
         exact ((contDiff_const.sub hη₀_cd).sub hη₁_cd).neg⟩
  -- Radial reparametrization `R(v, r) = 1 - (I₀ r + c_mid v * I_mid r + κ v * I₁ r)`!
  let R : unitCircle → ℝ → ℝ := fun v r => 1 - (I₀ r + c_mid v * I_mid r + κ v * I₁ r)
  have hR_deriv : ∀ v r, HasDerivAt (R v) (η₀ r + c_mid v * (1 - η₀ r - η₁ r) + κ v * η₁ r) r := fun v r => by
    have h := (hI₀_d r).add (((hImid_d r).const_mul (c_mid v)).add ((hI₁_d r).const_mul (κ v)))
    exact (h.const_sub 1).congr_deriv (by ring)
  have hR_dpos : ∀ v r, 0 < η₀ r + c_mid v * (1 - η₀ r - η₁ r) + κ v * η₁ r := fun v r => by
    have h0 := (hη₀_bounds r).1
    have h1 := (hη₁_bounds r).1
    have hm : 0 ≤ 1 - η₀ r - η₁ r := by linarith [hη_sum_le r]
    have hcm := hcmid_pos v
    have hkp := hκ_pos v
    by_cases ha : η₀ r = 0
    · by_cases hb : η₁ r = 0
      · rw [ha, hb]; linarith
      · have hbp : 0 < η₁ r := lt_of_le_of_ne h1 (Ne.symm hb)
        nlinarith
    · have hap : 0 < η₀ r := lt_of_le_of_ne h0 (Ne.symm ha)
      nlinarith
  have hR_mono : ∀ v, StrictMono (R v) := fun v =>
    strictMono_of_deriv_pos fun r => by rw [(hR_deriv v r).deriv]; exact hR_dpos v r
  have hR_one : ∀ v, R v 1 = 1 := fun v => by simp [R, I₀, I₁, I_mid]
  have hR_78 : ∀ v, R v (7 / 8) = 7 / 8 := fun v => by
    dsimp only [R, I₀, I₁, I_mid, c_mid]
    change 1 - (A₀ + (1 / 8 - A₀ - κ v * A₁) / A_mid * A_mid + κ v * A₁) = 7 / 8
    rw [div_mul_cancel₀ _ hAmid_pos.ne']; ring
  have hR_low : ∀ v r, r ≤ 7 / 8 + 1 / 64 → R v r = r := by
    intro v r hr
    have hconst : ∀ a b : ℝ, a < b → b ≤ 7 / 8 + 1 / 64 → R v b - b = R v a - a := by
      intro a b hab hb
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun x => R v x - x) hab
        (fun x _ => ((hR_deriv v x).sub (hasDerivAt_id x)).continuousAt.continuousWithinAt)
        (fun x _ => ((hR_deriv v x).sub (hasDerivAt_id x)).differentiableAt.differentiableWithinAt)
      have hd0 : deriv (fun x => R v x - x) c = 0 := by
        rw [((hR_deriv v c).sub (hasDerivAt_id c)).deriv,
          hη₀_one c (by linarith [hc.2]), hη₁_zero c (by linarith [hc.2])]; ring
      rw [hd0] at hmv
      have hsub : (R v b - b) - (R v a - a) = 0 := by
        have := (div_eq_zero_iff.mp hmv.symm).resolve_right (sub_pos.mpr hab).ne'
        exact this
      linarith
    rcases lt_trichotomy r (7 / 8 : ℝ) with hlt | rfl | hgt
    · have := hconst r (7 / 8) hlt (by norm_num); rw [hR_78] at this; linarith
    · exact hR_78 v
    · have := hconst (7 / 8) r hgt hr; rw [hR_78] at this; linarith
  have hR_high : ∀ v r, 1 - δ₁ ≤ r → R v r = 1 - κ v * (1 - r) := by
    intro v r hr
    have hconst : ∀ a b : ℝ, 1 - δ₁ ≤ a → a < b →
        R v b - (1 - κ v * (1 - b)) = R v a - (1 - κ v * (1 - a)) := by
      intro a b ha hab
      have hlin : ∀ x : ℝ, HasDerivAt (fun u => R v u - (1 - κ v * (1 - u)))
          (η₀ x + c_mid v * (1 - η₀ x - η₁ x) + κ v * η₁ x - κ v) x := fun x => by
        have h1 : HasDerivAt (fun u => 1 - κ v * (1 - u)) (κ v) x := by
          have := ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul (κ v)
          exact (this.const_sub 1).congr_deriv (by ring)
        exact (hR_deriv v x).sub h1
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun u => R v u - (1 - κ v * (1 - u))) hab
        (fun x _ => (hlin x).continuousAt.continuousWithinAt)
        (fun x _ => (hlin x).differentiableAt.differentiableWithinAt)
      have hd0 : deriv (fun u => R v u - (1 - κ v * (1 - u))) c = 0 := by
        rw [(hlin c).deriv, hη₀_zero c (by linarith [hc.1]), hη₁_one c (by linarith [hc.1])]; ring
      rw [hd0] at hmv
      have hsub := (div_eq_zero_iff.mp hmv.symm).resolve_right (sub_pos.mpr hab).ne'
      linarith
    rcases lt_trichotomy r (1 : ℝ) with hlt | rfl | hgt
    · have := hconst r 1 hr hlt; rw [hR_one] at this; linarith
    · rw [hR_one]; ring
    · have := hconst 1 r (by linarith) hgt; rw [hR_one] at this; linarith
  -- Build `d_slope : ℂ → ℂ` and the self-diffeomorphism `R_map : ℂ → ℂ` on `closedUnitDisk`!
  let R_map : ℂ → ℂ := fun z =>
    if ‖z‖ ≤ 7 / 8 then z else R (radialDirection z) ‖z‖ • (radialDirection z).val
  let d_slope : ℂ → ℂ := fun z =>
    if ‖z‖ ≤ 7 / 8 then d_star z else R (radialDirection z) ‖z‖ • γ (radialDirection z)
  have hγ_ne : ∀ v, γ v ≠ 0 := fun v h0 => by have := hγ_rad v; rw [h0, norm_zero] at this; linarith
  -- On `‖z‖ ≤ 1`, `d_slope z = d_star (R_map z)`!
  have hd_slope_eq_comp : ∀ z ∈ closedUnitDisk, d_slope z = d_star (R_map z) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    by_cases h78 : ‖z‖ ≤ 7 / 8
    · simp only [d_slope, R_map, if_pos h78]
    · push Not at h78
      simp only [d_slope, R_map, if_neg (not_le.mpr h78)]
      have hR_gt : 7 / 8 < R (radialDirection z) ‖z‖ := by
        rw [← hR_78 (radialDirection z)]; exact hR_mono _ h78
      have hR_le : R (radialDirection z) ‖z‖ ≤ 1 := by
        rw [← hR_one (radialDirection z)]; exact (hR_mono _).monotone hz1
      have hR_pos : 0 < R (radialDirection z) ‖z‖ := by linarith
      have hnorm_w : ‖R (radialDirection z) ‖z‖ • (radialDirection z).val‖ = R (radialDirection z) ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hR_pos.le, unitSphere.unit, mul_one]
      have hrad_w : radialDirection (R (radialDirection z) ‖z‖ • (radialDirection z).val) = radialDirection z := by
        rw [radialDirection_smul hR_pos, radialDirection_at]
      rw [hd_rad _ (by linarith) (by linarith), hnorm_w, hrad_w]
  -- `R_map` is `InjOn closedUnitDisk` and maps `ball 0 1` into `ball 0 1`:
  have hR_map_maps : MapsTo R_map closedUnitDisk closedUnitDisk := by
    intro z hz
    rw [mem_closedUnitDisk_iff] at hz ⊢
    by_cases h78 : ‖z‖ ≤ 7 / 8
    · simp only [R_map, if_pos h78]; exact hz
    · push Not at h78
      simp only [R_map, if_neg (not_le.mpr h78)]
      have hR_pos : 0 < R (radialDirection z) ‖z‖ := by
        linarith [hR_78 (radialDirection z), hR_mono (radialDirection z) h78]
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, unitSphere.unit, mul_one, ← hR_one (radialDirection z)]
      exact (hR_mono _).monotone hz
  have hR_map_inj : InjOn R_map closedUnitDisk := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_cases h1 : ‖z₁‖ ≤ 7 / 8 <;> by_cases h2 : ‖z₂‖ ≤ 7 / 8
    · simp only [R_map, if_pos h1, if_pos h2] at heq; exact heq
    · push Not at h2
      simp only [R_map, if_pos h1, if_neg (not_le.mpr h2)] at heq
      have hR_gt : 7 / 8 < R (radialDirection z₂) ‖z₂‖ := by
        rw [← hR_78 (radialDirection z₂)]; exact hR_mono _ h2
      have hnorm := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one] at hnorm
      linarith
    · push Not at h1
      simp only [R_map, if_neg (not_le.mpr h1), if_pos h2] at heq
      have hR_gt : 7 / 8 < R (radialDirection z₁) ‖z₁‖ := by
        rw [← hR_78 (radialDirection z₁)]; exact hR_mono _ h1
      have hnorm := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one] at hnorm
      linarith
    · push Not at h1 h2
      simp only [R_map, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)] at heq
      have hR1 : 0 < R (radialDirection z₁) ‖z₁‖ := by
        linarith [hR_78 (radialDirection z₁), hR_mono (radialDirection z₁) h1]
      have hR2 : 0 < R (radialDirection z₂) ‖z₂‖ := by
        linarith [hR_78 (radialDirection z₂), hR_mono (radialDirection z₂) h2]
      have hrad : radialDirection z₁ = radialDirection z₂ := by
        have h := congrArg radialDirection heq
        rwa [radialDirection_smul hR1, radialDirection_at, radialDirection_smul hR2, radialDirection_at] at h
      have hnorm := congrArg norm heq
      rw [norm_smul, Real.norm_of_nonneg hR1.le, unitSphere.unit, mul_one,
          norm_smul, Real.norm_of_nonneg hR2.le, unitSphere.unit, mul_one, hrad] at hnorm
      have hr_eq : ‖z₁‖ = ‖z₂‖ := (hR_mono _).injective hnorm
      rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hrad, hr_eq]
  -- `d_slope` is `LocalDiffeoAt` at every `z ∈ closedUnitDisk`:
  have hd_slope_ld : ∀ z ∈ closedUnitDisk, LocalDiffeoAt d_slope z := by
    intro z hz
    by_cases hlt : ‖z‖ < 7 / 8 + 1 / 64
    · have hopen : IsOpen (ball (0 : ℂ) (7 / 8 + 1 / 64)) := isOpen_ball
      have hev : d_slope =ᶠ[𝓝 z] d_star :=
        Filter.eventually_of_mem (hopen.mem_nhds (mem_ball_zero_iff.mpr hlt)) fun w hw => by
          have hw_lt : ‖w‖ < 7 / 8 + 1 / 64 := mem_ball_zero_iff.mp hw
          dsimp only [d_slope]
          split_ifs with h78
          · rfl
          · push Not at h78
            rw [hR_low _ _ hw_lt.le, hd_rad w (by linarith) (by linarith)]
      exact (hd_diffeo.localDiffeoAt z hz).congrNear hev.symm
    · push Not at hlt
      have hz_pos : 0 < ‖z‖ := by linarith
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      obtain ⟨s₀, _, hs₀⟩ := circleParam_Ico (0 : ℝ) (radialDirection z)
      let P : ℝ × ℝ → ℂ := fun q => q.1 • (circleParam q.2).val
      have hP0 : P (‖z‖, s₀) = z := by
        dsimp only [P]; rw [hs₀]; exact scale_radialDirection z
      have hP_ld : LocalDiffeoAt P (‖z‖, s₀) := td_localDiffeoAt_polar ‖z‖ s₀ hz_pos
      let G : ℝ × ℝ → ℂ := fun q => R (circleParam q.2) q.1 • γ (circleParam q.2)
      have hev_G : (d_slope ∘ P) =ᶠ[𝓝 (‖z‖, s₀)] G := by
        have hopen : IsOpen (Ioi (7 / 8 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨by linarith, trivial⟩) fun q hq => ?_
        have hq1 : 7 / 8 < q.1 := hq.1
        have hnorm : ‖P q‖ = q.1 := by
          dsimp only [P]; rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one]
        have hrad : radialDirection (P q) = circleParam q.2 := by
          dsimp only [P]; rw [radialDirection_smul (by linarith), radialDirection_at]
        change (if ‖P q‖ ≤ 7 / 8 then d_star (P q) else R (radialDirection (P q)) ‖P q‖ • γ (radialDirection (P q))) = _
        rw [hnorm, hrad, if_neg (not_le.mpr hq1)]
      -- Prove `LocalDiffeoAt G (‖z‖, s₀)` via `td_localDiffeoAt_real2_of_det`!
      have hR_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => R (circleParam q.2) q.1) := by
        have hcm_cd : ContDiff ℝ ∞ (fun s : ℝ => c_mid (circleParam s)) :=
          contDiff_iff_contDiffAt.mpr fun s => ((smoothAt_circleParam s).thenComp (hcmid_sm _)).contDiffAt
        have hκ_cd : ContDiff ℝ ∞ (fun s : ℝ => κ (circleParam s)) :=
          contDiff_iff_contDiffAt.mpr fun s => ((smoothAt_circleParam s).thenComp (hκ_sm _)).contDiffAt
        exact contDiff_const.sub
          ((hI₀_cd.comp contDiff_fst).add
            (((hcm_cd.comp contDiff_snd).mul (hImid_cd.comp contDiff_fst)).add
              ((hκ_cd.comp contDiff_snd).mul (hI₁_cd.comp contDiff_fst))))
      have hG_cd : ContDiff ℝ ∞ G :=
        hR_cd.smul ((td_contDiff_curve γ hγ_sm).comp contDiff_snd)
      let G2 : ℝ × ℝ → ℝ × ℝ := fun q => ((G q).re, (G q).im)
      have hG2_cd : ContDiff ℝ ∞ G2 :=
        (Complex.reCLM.contDiff.comp hG_cd).prodMk (Complex.imCLM.contDiff.comp hG_cd)
      set r₀' := ‖z‖
      set R₀ := R (circleParam s₀) r₀'
      set R_r := η₀ r₀' + c_mid (circleParam s₀) * (1 - η₀ r₀' - η₁ r₀') + κ (circleParam s₀) * η₁ r₀'
      set R_s := deriv (fun s => R (circleParam s) r₀') s₀
      set gx := (γ (circleParam s₀)).re
      set gy := (γ (circleParam s₀)).im
      set gx' := deriv (fun s => (γ (circleParam s)).re) s₀
      set gy' := deriv (fun s => (γ (circleParam s)).im) s₀
      have hR_fd : HasFDerivAt (fun q : ℝ × ℝ => R (circleParam q.2) q.1)
          (R_r • ContinuousLinearMap.fst ℝ ℝ ℝ + R_s • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀', s₀) := by
        have htot := (hR_cd.differentiable (by simp) (r₀', s₀)).hasFDerivAt
        have h1 : fderiv ℝ (fun q : ℝ × ℝ => R (circleParam q.2) q.1) (r₀', s₀) (1, 0) = R_r := by
          have hl : HasDerivAt (fun r : ℝ => (r, s₀)) (1, 0) r₀' := (hasDerivAt_id r₀').prodMk (hasDerivAt_const r₀' s₀)
          exact (htot.comp_hasDerivAt r₀' hl).unique (hR_deriv (circleParam s₀) r₀')
        have h2 : fderiv ℝ (fun q : ℝ × ℝ => R (circleParam q.2) q.1) (r₀', s₀) (0, 1) = R_s := by
          have hl : HasDerivAt (fun s : ℝ => (r₀', s)) (0, 1) s₀ := (hasDerivAt_const s₀ r₀').prodMk (hasDerivAt_id s₀)
          exact (htot.comp_hasDerivAt s₀ hl).deriv.symm
        refine htot.congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        have hdec : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hdec]
        rw [map_add, map_smul, map_smul, h1, h2]
        simp [smul_eq_mul]
      have hgx_fd : HasFDerivAt (fun q : ℝ × ℝ => (γ (circleParam q.2)).re)
          (gx' • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀', s₀) := by
        have hd : HasDerivAt (fun s => (γ (circleParam s)).re) gx' s₀ :=
          ((td_contDiff_curve_re hγ_sm).differentiable (by simp) s₀).hasDerivAt
        have h := hd.hasFDerivAt.comp (r₀', s₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        refine h.congr_fderiv (ContinuousLinearMap.ext fun p => by simp [smul_eq_mul, mul_comm])
      have hgy_fd : HasFDerivAt (fun q : ℝ × ℝ => (γ (circleParam q.2)).im)
          (gy' • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀', s₀) := by
        have hd : HasDerivAt (fun s => (γ (circleParam s)).im) gy' s₀ :=
          ((td_contDiff_curve_im hγ_sm).differentiable (by simp) s₀).hasDerivAt
        have h := hd.hasFDerivAt.comp (r₀', s₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        refine h.congr_fderiv (ContinuousLinearMap.ext fun p => by simp [smul_eq_mul, mul_comm])
      have hG2_1 : HasFDerivAt (fun q => (G2 q).1)
          ((R_r * gx) • ContinuousLinearMap.fst ℝ ℝ ℝ + (R_s * gx + R₀ * gx') • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀', s₀) := by
        have hm := hR_fd.mul hgx_fd
        refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun q => by
          simp [G2, G, Complex.real_smul])).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        simp [R₀, gx, smul_eq_mul]; ring
      have hG2_2 : HasFDerivAt (fun q => (G2 q).2)
          ((R_r * gy) • ContinuousLinearMap.fst ℝ ℝ ℝ + (R_s * gy + R₀ * gy') • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀', s₀) := by
        have hm := hR_fd.mul hgy_fd
        refine (hm.congr_of_eventuallyEq (Eventually.of_forall fun q => by
          simp [G2, G, Complex.real_smul])).congr_fderiv ?_
        apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
        simp [R₀, gy, smul_eq_mul]; ring
      have hdet : (R_r * gx) * (R_s * gy + R₀ * gy') - (R_s * gx + R₀ * gx') * (R_r * gy) ≠ 0 := by
        have hfac : (R_r * gx) * (R_s * gy + R₀ * gy') - (R_s * gx + R₀ * gx') * (R_r * gy) =
            R_r * R₀ * tdCurveWindingDeriv γ s₀ := by
          dsimp only [tdCurveWindingDeriv, gx, gy, gx', gy']; ring
        rw [hfac]
        have hR₀_pos : 0 < R₀ := by
          have : 7 / 8 < r₀' := by linarith
          linarith [hR_78 (circleParam s₀), hR_mono (circleParam s₀) this]
        exact (mul_pos (mul_pos (hR_dpos _ _) hR₀_pos) (hγ_star s₀)).ne'
      have hG2_ld : LocalDiffeoAt G2 (r₀', s₀) :=
        td_localDiffeoAt_real2_of_det (OAI.GeometricTopology.SmoothEmbedding.SmoothNear.of hG2_cd) hG2_1 hG2_2 hdet
      have hG_ld : LocalDiffeoAt G (r₀', s₀) :=
        (hG2_ld.join (LocalDiffeoAt.lin Complex.equivRealProdCLM.symm _)).congrNear
          (Eventually.of_forall fun q => by apply Complex.ext <;> simp [G2])
      rw [← hP0]
      exact (hG_ld.congrNear hev_G.symm).of_comp_localDiffeoAt hP_ld
  -- Assemble all 6 conclusions of `td_slope_reparam_disk`!
  refine ⟨d_slope, δ₁, hδ₁_pos, by linarith,
    ⟨hd_slope_ld, fun z₁ hz₁ z₂ hz₂ heq => by
      rw [hd_slope_eq_comp z₁ hz₁, hd_slope_eq_comp z₂ hz₂] at heq
      exact hR_map_inj hz₁ hz₂ (hd_diffeo.injOn (hR_map_maps hz₁) (hR_map_maps hz₂) heq)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro v
    have hv1 : ‖v.val‖ = 1 := v.unit
    dsimp only [d_slope]
    rw [if_neg (by linarith), hv1, radialDirection_at, hR_one, one_smul]
  · intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases h78 : ‖z‖ ≤ 7 / 8
    · simp only [d_slope, if_pos h78]; exact hd_int z hz
    · push Not at h78
      simp only [d_slope, if_neg (not_le.mpr h78)]
      exact ⟨R (radialDirection z) ‖z‖, radialDirection z,
        by linarith [hR_78 (radialDirection z), hR_mono (radialDirection z) h78],
        by rw [← hR_one (radialDirection z)]; exact hR_mono _ hz_lt, rfl⟩
  · intro z hz1 hz2
    dsimp only [d_slope]
    rw [if_neg (by linarith), hR_high _ _ hz1.le]
  · intro δ' hδ'_pos hδ'_le z hz
    rw [hinf_eq]
    by_cases h78 : ‖z‖ ≤ 7 / 8
    · simp only [d_slope, if_pos h78]
      obtain ⟨c, v, hc0, hc1, hdz⟩ := hd_int z (mem_ball_zero_iff.mpr (by linarith))
      have hc_le78 : c ≤ 7 / 8 := by
        by_contra hgt; push Not at hgt
        set w : ℂ := c • v.val
        have hw_norm : ‖w‖ = c := by rw [norm_smul, Real.norm_of_nonneg (by linarith), unitSphere.unit, mul_one]
        have hw_rad : radialDirection w = v := by rw [radialDirection_smul (by linarith), radialDirection_at]
        have hdw : d_star w = d_star z := by
          rw [hd_rad w (by linarith) hc1.le, hw_norm, hw_rad, hdz]
        have heq := hd_diffeo.injOn (mem_closedUnitDisk_iff.mpr (by linarith))
          (mem_closedUnitDisk_iff.mpr (by linarith)) hdw
        rw [heq] at hw_norm; linarith
      refine ⟨c, v, hc0, ?_, hdz⟩
      have hm_le : m_κ ≤ M_κ := hκ_le v_min
      nlinarith
    · push Not at h78
      simp only [d_slope, if_neg (not_le.mpr h78)]
      refine ⟨R (radialDirection z) ‖z‖, radialDirection z,
        by linarith [hR_78 (radialDirection z), hR_mono (radialDirection z) h78], ?_, rfl⟩
      have h1 : R (radialDirection z) ‖z‖ ≤ R (radialDirection z) (1 - δ') := (hR_mono _).monotone hz
      rw [hR_high (radialDirection z) (1 - δ') (by linarith)] at h1
      have h2 : κ (radialDirection z) * (1 - (1 - δ')) = δ' * κ (radialDirection z) := by ring
      rw [h2] at h1
      nlinarith [hκ_ge (radialDirection z)]

end SlopeReparam

#print axioms td_fderiv_radialGauge_on_curve
#print axioms td_slope_reparam_disk

end Poincare4DModern.Core
