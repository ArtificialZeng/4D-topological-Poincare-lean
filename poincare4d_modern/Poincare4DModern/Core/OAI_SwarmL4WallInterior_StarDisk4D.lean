import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropChart4D
import Poincare4DModern.Core.OAI_SwarmL4BodyPush_SymSlit4D

/-!
# Frontier #5 Wall/Interior Route — Module 2: Star-Shaped Planar Teardrop Disk & Flat 4D Plane Thickening (`OAI_SwarmL4WallInterior_StarDisk4D`)

Self-contained, `< 900L`, instance-free smooth star-shaped disk engine directly atop AGY #17's
compiled `OAI_SwarmTower_FinalSeal_TeardropChart4D` (5.4M `.olean`) and AGY #27's compiled
`OAI_SwarmL4BodyPush_SymSlit4D`:

1. **Section 1 — Polar & 2D Local-Diffeomorphism Helpers**: `l4WI_polarMap`, `l4WI_localDiffeoAt_real2`,
   `l4WI_localDiffeoAt_polar`, `l4WI_localDiffeoAt_of_polar_conj`.
2. **Section 2 — `C^∞` Circle Diffeomorphism & 1-Periodic Lift (`l4WI_starCurve_angleLift`)**.
3. **Section 3 — Explicit `C^∞` Star-Shaped Planar Disk Builder (`l4WI_starShapedDisk_exists`)**:
   factors `d = Φ ∘ Θ`, yielding `DiffeoOn d closedUnitDisk`, exact boundary `d v = γ v`,
   open star-hull containment, and radial collar `d z = ‖z‖ • γ (radialDirection z)` on `3/4 < ‖z‖ ≤ 1`.
4. **Section 4 — Flat 4D Teardrop-Plane Thickening (`l4WI_flatTeardropThickening`)** and centered
   builder `l4WI_teardropPlane_starDisk_exists`.

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `instance`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold Real

/-! ## Section 1 — Polar Coordinates & 2D Jacobian Helpers -/

section PolarHelpers

/-- Planar polar coordinate map `(r, s) ↦ r • circleParam s` (angle `s` in turns). -/
def l4WI_polarMap (p : ℝ × ℝ) : ℂ := p.1 • (circleParam p.2).val

lemma l4WI_localDiffeoAt_of_bij {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (hsm : SmoothAt f x) (hbij : Bijective (fderiv ℝ f x)) :
    LocalDiffeoAt f x :=
  LocalDiffeoAt.of_iso hsm (by rw [differential_eq_fderiv]; exact make_iso hbij)

lemma l4WI_localDiffeoAt_real2 {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h1 : SmoothAt f₁ p) (h2 : SmoothAt f₂ p) {a b c d : ℝ}
    (hd1 : HasFDerivAt f₁ (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hd2 : HasFDerivAt f₂ (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) p)
    (hdet : a * d - b * c ≠ 0) : LocalDiffeoAt (fun q => (f₁ q, f₂ q)) p := by
  refine LocalDiffeoAt.of_iso (h1.mk h2) ?_
  rw [differential_eq_fderiv, (hd1.prodMk hd2).fderiv]
  refine iso_inj fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => ?_
  have hfst : a * x₁ + b * y₁ = a * x₂ + b * y₂ := by simpa [smul_eq_mul] using congrArg Prod.fst h
  have hsnd : c * x₁ + d * y₁ = c * x₂ + d * y₂ := by simpa [smul_eq_mul] using congrArg Prod.snd h
  have hx : (a * d - b * c) * (x₁ - x₂) = 0 := by linear_combination d * hfst - b * hsnd
  have hy : (a * d - b * c) * (y₁ - y₂) = 0 := by linear_combination a * hsnd - c * hfst
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet))

lemma l4WI_localDiffeoAt_polar {r s : ℝ} (hr : 0 < r) : LocalDiffeoAt l4WI_polarMap (r, s) := by
  have heq : l4WI_polarMap = Complex.equivRealProdCLM.symm ∘
      fun q : ℝ × ℝ => (q.1 * Real.cos (2 * π * q.2), q.1 * Real.sin (2 * π * q.2)) := by
    funext ⟨r', s'⟩
    simp only [Function.comp_apply, l4WI_polarMap, Complex.real_smul]
    have hcp : (circleParam s').val =
        (Real.cos (2 * π * s') : ℂ) + (Real.sin (2 * π * s') : ℂ) * Complex.I := by
      rw [circleParam_val, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hcp]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.equivRealProdCLM_symm_apply]; ring
    · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.equivRealProdCLM_symm_apply]; ring
  rw [heq]
  have hcs : HasDerivAt (fun x : ℝ => Real.cos (2 * π * x)) (-Real.sin (2 * π * s) * (2 * π)) s :=
    (Real.hasDerivAt_cos (2 * π * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (2 * π))
  have hsn : HasDerivAt (fun x : ℝ => Real.sin (2 * π * x)) (Real.cos (2 * π * s) * (2 * π)) s :=
    (Real.hasDerivAt_sin (2 * π * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (2 * π))
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos (2 * π * q.2))
      (Real.cos (2 * π * s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(2 * π * r * Real.sin (2 * π * s))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r, s))).mul
      (hcs.hasFDerivAt.comp (r, s) hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin (2 * π * q.2))
      (Real.sin (2 * π * s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * π * r * Real.cos (2 * π * s)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r, s))).mul
      (hsn.hasFDerivAt.comp (r, s) hasFDerivAt_snd)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
  have hdet : Real.cos (2 * π * s) * (2 * π * r * Real.cos (2 * π * s)) -
      (-(2 * π * r * Real.sin (2 * π * s))) * Real.sin (2 * π * s) ≠ 0 := by
    rw [show Real.cos (2 * π * s) * (2 * π * r * Real.cos (2 * π * s)) -
        (-(2 * π * r * Real.sin (2 * π * s))) * Real.sin (2 * π * s) = 2 * π * r by
      linear_combination 2 * π * r * Real.cos_sq_add_sin_sq (2 * π * s)]
    positivity
  exact (l4WI_localDiffeoAt_real2
    (SmoothAt.of_contDiff (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * Real.cos (2 * π * q.2)))
    (SmoothAt.of_contDiff (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 * Real.sin (2 * π * q.2)))
    h1 h2 hdet).join (LocalDiffeoAt.lin Complex.equivRealProdCLM.symm _)

lemma l4WI_localDiffeoAt_of_polar_conj {F : ℂ → ℂ} {F_pol : ℝ × ℝ → ℝ × ℝ} {r s : ℝ}
    (hr : 0 < r) (hr' : 0 < (F_pol (r, s)).1) (hFpol : LocalDiffeoAt F_pol (r, s))
    (hconj : ∀ᶠ q in 𝓝 (r, s), F (l4WI_polarMap q) = l4WI_polarMap (F_pol q)) :
    LocalDiffeoAt F (l4WI_polarMap (r, s)) := by
  obtain ⟨Pinv, hinv⟩ := (l4WI_localDiffeoAt_polar (s := s) hr).inverseGerms
  have hpi_eq : Pinv (l4WI_polarMap (r, s)) = (r, s) := hinv.leftInverseNear.self_of_nhds
  have hcomp : LocalDiffeoAt ((l4WI_polarMap ∘ F_pol) ∘ Pinv) (l4WI_polarMap (r, s)) :=
    hinv.flip.localDiffeoAt.join (hpi_eq.symm ▸ (hFpol.join (l4WI_localDiffeoAt_polar hr')))
  have htend : Tendsto Pinv (𝓝 (l4WI_polarMap (r, s))) (𝓝 (r, s)) :=
    hinv.flip.smoothAt.continuousAt.tendsto.mono_right (by rw [hpi_eq])
  refine hcomp.congrNear ?_
  filter_upwards [hinv.rightInverseNear, htend.eventually hconj] with z hz1 hz2
  change F z = l4WI_polarMap (F_pol (Pinv z))
  dsimp only [Function.comp_apply, id_eq] at hz1
  rw [← hz2, hz1]

end PolarHelpers

/-! ## Section 2 — Circle Diffeomorphism & Periodic Lift for Star-Shaped Curves -/

section AngleLift

/-- Planar star-shaped angular velocity `γ.re * γ.im' - γ.im * γ.re'` (parameter in turns). -/
def l4WI_windingDeriv (γ : unitCircle → ℂ) (s : ℝ) : ℝ :=
  (γ (circleParam s)).re * deriv (fun u => (γ (circleParam u)).im) s -
    (γ (circleParam s)).im * deriv (fun u => (γ (circleParam u)).re) s

lemma l4WI_hasDerivAt_radialDirection {γ : unitCircle → ℂ} {s : ℝ}
    (hsm : ∀ u, SmoothAt γ u) (hne : γ (circleParam s) ≠ 0) :
    let z := γ (circleParam s)
    let vel := l4WI_windingDeriv γ s
    HasDerivAt (fun u => (radialDirection (γ (circleParam u))).val)
      (((vel / ‖z‖ ^ 2 : ℝ) : ℂ) * ((radialDirection z).val * Complex.I)) s := by
  intro z vel
  have hγ_cd : ContDiffAt ℝ ∞ (fun u : ℝ => γ (circleParam u)) s :=
    ((smoothAt_circleParam s).thenComp (hsm (circleParam s))).contDiffAt
  have hr_d : HasDerivAt (fun u => (γ (circleParam u)).re)
      (deriv (fun u => (γ (circleParam u)).re) s) s :=
    ((Complex.reCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp)).hasDerivAt
  have hi_d : HasDerivAt (fun u => (γ (circleParam u)).im)
      (deriv (fun u => (γ (circleParam u)).im) s) s :=
    ((Complex.imCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp)).hasDerivAt
  have hns : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hns_pos : 0 < z.re ^ 2 + z.im ^ 2 := by rw [← hns z]; exact pow_pos (norm_pos_iff.mpr hne) 2
  have hn_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hnorm_d : HasDerivAt (fun u => ‖γ (circleParam u)‖)
      ((z.re * deriv (fun u => (γ (circleParam u)).re) s +
        z.im * deriv (fun u => (γ (circleParam u)).im) s) / ‖z‖) s := by
    have hsq : HasDerivAt (fun u => (γ (circleParam u)).re ^ 2 + (γ (circleParam u)).im ^ 2)
        (2 * z.re * deriv (fun u => (γ (circleParam u)).re) s +
          2 * z.im * deriv (fun u => (γ (circleParam u)).im) s) s :=
      ((hr_d.pow 2).add (hi_d.pow 2)).congr_deriv (by ring)
    refine ((hsq.sqrt hns_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun u => by
      dsimp only; rw [← hns, Real.sqrt_sq (norm_nonneg _)])).congr_deriv ?_
    rw [← hns z, Real.sqrt_sq (norm_nonneg z)]; field_simp [hn_ne]
  have hre_d : HasDerivAt (fun u => (γ (circleParam u)).re / ‖γ (circleParam u)‖)
      (-z.im * vel / ‖z‖ ^ 3) s :=
    (hr_d.div hnorm_d hn_ne).congr_deriv (by
      dsimp only [vel, l4WI_windingDeriv, z]; field_simp [hn_ne]; rw [hns (γ (circleParam s))]; ring)
  have him_d : HasDerivAt (fun u => (γ (circleParam u)).im / ‖γ (circleParam u)‖)
      (z.re * vel / ‖z‖ ^ 3) s :=
    (hi_d.div hnorm_d hn_ne).congr_deriv (by
      dsimp only [vel, l4WI_windingDeriv, z]; field_simp [hn_ne]; rw [hns (γ (circleParam s))]; ring)
  have hne_ev : ∀ᶠ u in 𝓝 s, γ (circleParam u) ≠ 0 :=
    hγ_cd.continuousAt.eventually (isOpen_ne.mem_nhds hne)
  refine ((Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s
      (hre_d.prodMk him_d)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hne_ev] with u hu
    dsimp only [Function.comp_apply]
    simp only [radialDirection_val hu, Complex.real_smul, div_eq_inv_mul]
    apply Complex.ext <;> simp [mul_comm]
  · dsimp only [z]
    rw [radialDirection_val hne]
    apply Complex.ext
    · simp only [ContinuousLinearEquiv.coe_coe, Complex.real_smul, Complex.equivRealProdCLM_symm_apply,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_sub]
      field_simp [hn_ne]
    · simp only [ContinuousLinearEquiv.coe_coe, Complex.real_smul, Complex.equivRealProdCLM_symm_apply,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
      field_simp [hn_ne]

lemma l4WI_hasDerivAt_argLift_comp {γ : unitCircle → ℂ} {a s : ℝ}
    (hsm : ∀ u, SmoothAt γ u) (hne : γ (circleParam s) ≠ 0)
    (havoid : radialDirection (γ (circleParam s)) ≠ circleParam a) :
    HasDerivAt (fun u => argumentLift a (radialDirection (γ (circleParam u))))
      (l4WI_windingDeriv γ s / (2 * π * ‖γ (circleParam s)‖ ^ 2)) s := by
  let g : ℝ → ℝ := fun u => argumentLift a (radialDirection (γ (circleParam u)))
  have hg_sm : SmoothAt g s :=
    ((smoothAt_circleParam s).thenComp
      ((hsm (circleParam s)).thenComp (SmoothAt.radialDirection_smoothAt hne))).thenComp
      (smoothAt_argumentLift havoid)
  have hg_d : HasDerivAt g (deriv g s) s := (hg_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hcomp1 : HasDerivAt (fun u => (circleParam (g u)).val)
      (deriv g s • ((circleParam (g s)).val * ((2 * π : ℝ) * Complex.I))) s :=
    (der_circleParam (g s)).scomp s hg_d
  have hcomp2 : HasDerivAt (fun u => (circleParam (g u)).val)
      (((l4WI_windingDeriv γ s / ‖γ (circleParam s)‖ ^ 2 : ℝ) : ℂ) *
        ((radialDirection (γ (circleParam s))).val * Complex.I)) s :=
    (l4WI_hasDerivAt_radialDirection hsm hne).congr_of_eventuallyEq
      (Eventually.of_forall fun u => by simp [g])
  have heq := hcomp1.unique hcomp2
  rw [show (circleParam (g s)).val = (radialDirection (γ (circleParam s))).val by simp [g]] at heq
  have hu_ne : (radialDirection (γ (circleParam s))).val * Complex.I ≠ 0 :=
    mul_ne_zero (unitSphere.ne _) Complex.I_ne_zero
  have hreal : 2 * π * deriv g s = l4WI_windingDeriv γ s / ‖γ (circleParam s)‖ ^ 2 := by
    apply Complex.ofReal_injective; apply mul_right_cancel₀ hu_ne
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at heq ⊢
    linear_combination heq
  have hval : deriv g s = l4WI_windingDeriv γ s / (2 * π * ‖γ (circleParam s)‖ ^ 2) := by
    have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
    have hn : ‖γ (circleParam s)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    field_simp [h2pi, hn] at hreal ⊢; linarith
  rwa [← hval]

/-- **Global `C^∞` Circle Diffeomorphism & 1-Periodic Lift (`l4WI_starCurve_angleLift`)**. -/
theorem l4WI_starCurve_angleLift
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    (hγ_ne : ∀ v, γ v ≠ 0) (hγ_star : ∀ s : ℝ, 0 < l4WI_windingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀) :
    let θ : unitCircle → unitCircle := fun v => radialDirection (γ v)
    ∃ (θ_inv : unitCircle → unitCircle) (L : ℝ → ℝ),
      (∀ u, SmoothAt θ_inv u) ∧ (∀ v, θ_inv (θ v) = v) ∧ (∀ u, θ (θ_inv u) = u) ∧
      ContDiff ℝ ∞ L ∧ (∀ s, 0 < deriv L s) ∧
      (∀ s, circleParam (L s) = θ (circleParam s)) ∧ (∀ s, L (s + 1) = L s + 1) := by
  intro θ
  have hθ_sm : ∀ v, SmoothAt θ v := fun v => (hγ_sm v).thenComp (SmoothAt.radialDirection_smoothAt (hγ_ne v))
  obtain ⟨s₀, _, hs₀⟩ := circleParam_Ico (0 : ℝ) v₀
  have hθ_s0 : θ (circleParam s₀) = 1 := hs₀.symm ▸ hv₀
  have hne1 : ∀ x ∈ Ioo (0 : ℝ) 1, θ (circleParam (s₀ + x)) ≠ circleParam 0 := fun x hx h => by
    rw [circleParam_zero] at h
    have hcl : |(s₀ + x) - s₀| < 1 := by rw [add_sub_cancel_left, abs_of_pos hx.1]; exact hx.2
    linarith [(circleParam_eq_of_close hcl).mp ((huniq _ h).trans hs₀.symm), hx.1]
  let α : ℝ → ℝ := fun x => argumentLift 0 (θ (circleParam (s₀ + x)))
  have hα_d : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt α (l4WI_windingDeriv γ (s₀ + x) / (2 * π * ‖γ (circleParam (s₀ + x))‖ ^ 2)) x := by
    intro x hx
    have h := (l4WI_hasDerivAt_argLift_comp hγ_sm (hγ_ne _) (hne1 x hx)).comp x
      ((hasDerivAt_id x).const_add s₀)
    exact h.congr_deriv (mul_one _)
  have hα_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv α x := fun x hx => by
    rw [(hα_d x hx).deriv]
    exact div_pos (hγ_star _) (by have := norm_pos_iff.mpr (hγ_ne (circleParam (s₀ + x))); positivity)
  have hne_half : θ (circleParam s₀) ≠ circleParam (-1 / 2) := by
    rw [hθ_s0, ← circleParam_zero]; intro h
    have := (circleParam_eq_of_close (by norm_num : |(0 : ℝ) - (-1 / 2)| < 1)).mp h; norm_num at this
  let β : ℝ → ℝ := fun x => argumentLift (-1 / 2) (θ (circleParam (s₀ + x)))
  have hβ_0 : β 0 = 0 := by
    dsimp only [β]; rw [add_zero, hθ_s0, ← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
  have hβ_cd : ContDiffAt ℝ ∞ β 0 :=
    (((((SmoothAt.of_contDiff (contDiff_const.add contDiff_id) (x := (0 : ℝ))).thenComp
      (smoothAt_circleParam (s₀ + 0))).thenComp (hθ_sm _)).thenComp
      (smoothAt_argumentLift (by simpa [add_zero] using hne_half))).contDiffAt)
  have hβ_hd : HasDerivAt β (l4WI_windingDeriv γ s₀ / (2 * π * ‖γ (circleParam s₀)‖ ^ 2)) 0 := by
    have hadd : HasDerivAt (fun x : ℝ => s₀ + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s₀
    have hout : HasDerivAt (fun u => argumentLift (-1 / 2) (radialDirection (γ (circleParam u))))
        (l4WI_windingDeriv γ s₀ / (2 * π * ‖γ (circleParam s₀)‖ ^ 2)) (s₀ + 0) := by
      simpa [add_zero] using l4WI_hasDerivAt_argLift_comp hγ_sm (hγ_ne (circleParam s₀)) hne_half
    exact (hout.comp (0 : ℝ) hadd).congr_deriv (mul_one _)
  have hβ_d0 : 0 < deriv β 0 := by
    rw [hβ_hd.deriv]
    have hn : 0 < ‖γ (circleParam s₀)‖ := norm_pos_iff.mpr (hγ_ne (circleParam s₀))
    exact div_pos (hγ_star s₀) (by positivity)
  let L0 : ℝ → ℝ := fun x =>
    (Int.floor x : ℝ) + if x = (Int.floor x : ℝ) then 0 else α (x - Int.floor x)
  have hL0_per : ∀ x, L0 (x + 1) = L0 x + 1 := fun x => by
    dsimp only [L0]; rw [Int.floor_add_one]; push_cast
    rw [show x + 1 - ((Int.floor x : ℝ) + 1) = x - Int.floor x by ring]
    by_cases hx : x = Int.floor x
    · rw [ite_eq_left (by linarith), ite_eq_left hx]; ring
    · rw [ite_eq_right (fun h => hx (by linarith)), ite_eq_right hx]; ring
  have hL0_per_int : ∀ (m : ℤ) (x : ℝ), L0 (x + m) = L0 x + m := fun m => by
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x; push_cast; rw [← add_assoc, hL0_per]
      have h := ih x; push_cast at h; linarith
    | pred k ih =>
      intro x; push_cast
      have h := hL0_per (x - (k : ℝ) - 1)
      have h1 : x - (k : ℝ) - 1 + 1 = x + -(k : ℝ) := by ring
      have h2 := ih x; push_cast at h2
      rw [h1, h2] at h
      rw [show x + (-(k : ℝ) - 1) = x - (k : ℝ) - 1 by ring]; linarith
  have hL0_cp : ∀ x, circleParam (L0 x) = θ (circleParam (s₀ + x)) := fun x => by
    dsimp only [L0]; rw [circleParam_add, circleParam_int, one_mul]
    by_cases hx : x = Int.floor x
    · rw [ite_eq_left hx, circleParam_zero, hx, circleParam_add, circleParam_int, mul_one, hθ_s0]
    · rw [ite_eq_right hx]; simp only [α, circleParam_argumentLift]
      congr 1; rw [show s₀ + (x - Int.floor x) = (s₀ + x) + (-(Int.floor x) : ℤ) by push_cast; ring,
        circleParam_add, circleParam_int, mul_one]
  have hL0_eq_β0 : L0 =ᶠ[𝓝 (0 : ℝ)] β := by
    have hsm0 : ∀ᶠ x in 𝓝 (0 : ℝ), |β x| < 1 / 4 :=
      hβ_cd.continuousAt.eventually (show {y : ℝ | |y| < 1 / 4} ∈ 𝓝 (β 0) by
        rw [hβ_0]; simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4))
    have hdp : HasDerivAt β (deriv β 0) 0 := hβ_hd.deriv ▸ hβ_hd
    have hsr : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < β x := by
      filter_upwards [hdp.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hβ_d0),
        self_mem_nhdsWithin] with x hx hxp
      rw [zero_add, hβ_0, sub_zero, smul_eq_mul] at hx
      have hmul := mul_pos (show (0 : ℝ) < x from hxp) hx
      rwa [mul_inv_cancel_left₀ (ne_of_gt hxp)] at hmul
    have hsl : ∀ᶠ x in 𝓝[<] (0 : ℝ), β x < 0 := by
      filter_upwards [hdp.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hβ_d0),
        self_mem_nhdsWithin] with x hx hxn
      rw [zero_add, hβ_0, sub_zero, smul_eq_mul] at hx
      have hmul := mul_neg_of_neg_of_pos (show x < (0 : ℝ) from hxn) hx
      rwa [mul_inv_cancel_left₀ (ne_of_lt hxn)] at hmul
    obtain ⟨δr, hδr, hsr'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsr)
    obtain ⟨δl, hδl, hsl'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsl)
    obtain ⟨δ0, hδ0, hsm0'⟩ := Metric.eventually_nhds_iff.mp hsm0
    refine Metric.eventually_nhds_iff.mpr
      ⟨min (min δr δl) (min δ0 (1 / 2)), by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    have hxa : |x| < 1 / 2 :=
      lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _))
    have hba : |β x| < 1 / 4 := hsm0' (by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _)))
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · have hbx : β x < 0 := hsl' (by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_right _ _))) hxn
      have hfl : Int.floor x = -1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [(abs_lt.mp hxa).1], by norm_num; exact hxn⟩
      have hne_fl : x ≠ (Int.floor x : ℝ) := by rw [hfl]; push_cast; linarith [(abs_lt.mp hxa).1]
      dsimp only [L0]; rw [ite_eq_right hne_fl, hfl]; push_cast
      have hcp : θ (circleParam (s₀ + (x - -1))) = circleParam (β x + 1) := by
        conv_lhs => rw [show s₀ + (x - -1) = (s₀ + x) + (1 : ℝ) by ring, circleParam_add, circleParam_one, mul_one]
        conv_rhs => rw [circleParam_add, circleParam_one, mul_one]
        simp [β]
      have hae : α (x - -1) = β x + 1 := by
        dsimp only [α]; rw [hcp]; exact argumentLift_circleParam ⟨by linarith [(abs_lt.mp hba).1], by linarith⟩
      linarith
    · show L0 0 = β 0; simp [L0, hβ_0]
    · have hbx : 0 < β x := hsr' (by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_lt_of_le hx (le_trans (min_le_left _ _) (min_le_left _ _))) hxp
      have hfl : Int.floor x = 0 := Int.floor_eq_iff.mpr
        ⟨by push_cast; exact le_of_lt hxp, by push_cast; linarith [(abs_lt.mp hxa).2]⟩
      dsimp only [L0]; rw [ite_eq_right (by rw [hfl]; push_cast; exact ne_of_gt hxp), hfl]; push_cast
      rw [zero_add, sub_zero]; dsimp only [α]; rw [show θ (circleParam (s₀ + x)) = circleParam (β x) by simp [β]]
      exact argumentLift_circleParam ⟨hbx.le, by linarith [(abs_lt.mp hba).2]⟩
  have hL0_cd_d : ∀ x : ℝ, ContDiffAt ℝ ∞ L0 x ∧ 0 < deriv L0 x := fun x => by
    set m : ℤ := Int.floor x
    by_cases hx : x = (m : ℝ)
    · have hsub0 : x - (m : ℝ) = 0 := by linarith
      have htend : Tendsto (fun y : ℝ => y - (m : ℝ)) (𝓝 x) (𝓝 0) := by
        have hcont : Continuous (fun y : ℝ => y - (m : ℝ)) := by fun_prop
        exact hcont.continuousAt.tendsto.mono_right (by rw [hsub0])
      have hev : L0 =ᶠ[𝓝 x] fun y => β (y - m) + m := by
        filter_upwards [htend.eventually hL0_eq_β0] with y hy
        have hp := hL0_per_int m (y - m); rw [sub_add_cancel] at hp; linarith
      have hβ_at : ContDiffAt ℝ ∞ β (x - (m : ℝ)) := by rwa [hsub0]
      have hcd : ContDiffAt ℝ ∞ (fun y => β (y - m) + (m : ℝ)) x :=
        (hβ_at.comp x (contDiff_id.sub contDiff_const).contDiffAt).add contDiffAt_const
      refine ⟨hcd.congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq]
      have hbd : HasDerivAt β (deriv β 0) (x - (m : ℝ)) := by
        rw [hsub0]; exact (hβ_cd.differentiableAt (by simp)).hasDerivAt
      have hsub_d : HasDerivAt (fun y : ℝ => y - (m : ℝ)) 1 x := (hasDerivAt_id x).sub_const (m : ℝ)
      have hc := hbd.comp x hsub_d
      have hd : HasDerivAt (fun y => β (y - m) + (m : ℝ)) (deriv β 0) x :=
        (hc.add_const (m : ℝ)).congr_deriv (mul_one _)
      rw [hd.deriv]; exact hβ_d0
    · have hxm : x - m ∈ Ioo (0 : ℝ) 1 :=
        ⟨sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx)), by linarith [Int.lt_floor_add_one x]⟩
      have hev : L0 =ᶠ[𝓝 x] fun y => (m : ℝ) + α (y - m) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (m : ℝ) (m + 1) from
          ⟨by linarith [hxm.1], by linarith [hxm.2]⟩)] with y ⟨hy0, hy1⟩
        have hfl : Int.floor y = m := Int.floor_eq_iff.mpr ⟨hy0.le, hy1⟩
        dsimp only [L0]; rw [hfl, ite_eq_right hy0.ne']
      have hα_cd : ContDiffAt ℝ ∞ α (x - m) :=
        (((SmoothAt.of_contDiff (contDiff_const.add contDiff_id) (x := x - m)).thenComp
          (smoothAt_circleParam _)).thenComp (hθ_sm _)).thenComp
          (smoothAt_argumentLift (hne1 (x - m) hxm)) |>.contDiffAt
      refine ⟨(contDiffAt_const.add (hα_cd.comp x (contDiff_id.sub contDiff_const).contDiffAt)).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.deriv_eq]
      have hsub_d : HasDerivAt (fun y : ℝ => y - (m : ℝ)) 1 x := (hasDerivAt_id x).sub_const (m : ℝ)
      have hc := ((hα_cd.differentiableAt (by simp)).hasDerivAt).comp x hsub_d
      have hd : HasDerivAt (fun y => (m : ℝ) + α (y - m)) (deriv α (x - m)) x :=
        (hc.const_add (m : ℝ)).congr_deriv (mul_one _)
      rw [hd.deriv]; exact hα_pos (x - m) hxm
  let L : ℝ → ℝ := fun s => L0 (s - s₀)
  have hL_cd : ContDiff ℝ ∞ L := contDiff_iff_contDiffAt.mpr fun s =>
    (hL0_cd_d (s - s₀)).1.comp s (contDiff_id.sub contDiff_const).contDiffAt
  have hL_pos : ∀ s, 0 < deriv L s := fun s => by
    have hsub_d : HasDerivAt (fun y : ℝ => y - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
    have hc := ((hL0_cd_d (s - s₀)).1.differentiableAt (by simp)).hasDerivAt.comp s hsub_d
    have h1 : HasDerivAt L (deriv L0 (s - s₀)) s := hc.congr_deriv (mul_one _)
    rw [h1.deriv]; exact (hL0_cd_d (s - s₀)).2
  have hL_cp : ∀ s, circleParam (L s) = θ (circleParam s) := fun s => by dsimp [L]; rw [hL0_cp, add_sub_cancel]
  have hL_per : ∀ s, L (s + 1) = L s + 1 := fun s => by
    dsimp [L]; rw [show s + 1 - s₀ = (s - s₀) + 1 by ring, hL0_per]
  have hL_per_int : ∀ (m : ℤ) (s : ℝ), L (s + m) = L s + m := fun m s => by
    dsimp [L]; rw [show s + m - s₀ = (s - s₀) + m by ring, hL0_per_int]
  have hL_mono : StrictMono L := strictMono_of_deriv_pos hL_pos
  have hL_surj : Surjective L := fun y => by
    obtain ⟨m, hm⟩ := exists_int_gt (|y - L 0| + 1)
    have hmp : (0 : ℝ) < m := by linarith [abs_nonneg (y - L 0)]
    have hab := abs_le.mp (show |y - L 0| ≤ m by linarith)
    have hlo : L (-m : ℤ) ≤ y := by
      have := hL_per_int (-m) 0; rw [zero_add] at this; push_cast at this ⊢; linarith
    have hhi : y ≤ L (m : ℤ) := by
      have := hL_per_int m 0; rw [zero_add] at this; linarith
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show ((-m : ℤ) : ℝ) ≤ m by push_cast; linarith)
      hL_cd.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨s, hs⟩
  have hθ_bij : Bijective θ := ⟨fun v₁ v₂ heq => by
      obtain ⟨s₁, rfl⟩ := circleParam_surj v₁; obtain ⟨s₂, rfl⟩ := circleParam_surj v₂
      rw [← hL_cp s₁, ← hL_cp s₂] at heq
      obtain ⟨m, hm⟩ := circleParam_eq.mp heq
      exact circleParam_eq.mpr ⟨m, hL_mono.injective (by rw [hm, hL_per_int])⟩,
    fun u => let ⟨y, hy⟩ := circleParam_surj u; let ⟨s, hs⟩ := hL_surj y; ⟨circleParam s, by rw [← hL_cp, hs, hy]⟩⟩
  let θ_inv : unitCircle → unitCircle := Function.surjInv hθ_bij.2
  have hθ_r : ∀ u, θ (θ_inv u) = u := Function.surjInv_eq hθ_bij.2
  have hθ_l : ∀ v, θ_inv (θ v) = v := fun v => hθ_bij.1 (hθ_r (θ v))
  refine ⟨θ_inv, L, fun u => ?_, hθ_l, hθ_r, hL_cd, hL_pos, hL_cp, hL_per⟩
  obtain ⟨y, rfl⟩ := circleParam_surj u; obtain ⟨s, hs⟩ := hL_surj y
  have hL_ld : LocalDiffeoAt L s := l4WI_localDiffeoAt_of_bij (SmoothAt.of_contDiff hL_cd) (by
    rw [(hL_cd.differentiable (by simp) s).hasDerivAt.hasFDerivAt.fderiv]
    exact ⟨fun a b h => mul_right_cancel₀ (hL_pos s).ne' (by simpa [smul_eq_mul, mul_comm] using h),
      fun b => ⟨b / deriv L s, by simp [smul_eq_mul, div_mul_cancel₀ _ (hL_pos s).ne']⟩⟩)
  obtain ⟨Linv, hLinv⟩ := hL_ld.inverseGerms
  obtain ⟨a, ha⟩ : ∃ a : ℝ, circleParam y ≠ circleParam a :=
    if h0 : circleParam y = circleParam 0 then
      ⟨1 / 2, fun h => by
        have := (circleParam_eq_of_close (by norm_num : |(0 : ℝ) - 1 / 2| < 1)).mp (h0.symm.trans h)
        norm_num at this⟩
    else ⟨0, h0⟩
  obtain ⟨m, hm⟩ := circleParam_eq.mp (circleParam_argumentLift a (circleParam y))
  have hsub_eq : argumentLift a (circleParam y) - m = L s := by linarith
  have hsm_arg : SmoothAt (fun w : unitCircle => argumentLift a w - (m : ℝ)) (circleParam y) :=
    (smoothAt_argumentLift ha).thenComp (SmoothAt.of_contDiff (contDiff_id.sub contDiff_const))
  have hsm_linv : SmoothAt Linv (argumentLift a (circleParam y) - (m : ℝ)) :=
    hsub_eq.symm ▸ hLinv.flip.smoothAt
  have hsm_loc : SmoothAt (fun w => circleParam (Linv (argumentLift a w - m))) (circleParam y) :=
    (hsm_arg.thenComp hsm_linv).thenComp (smoothAt_circleParam _)
  have htend_arg : Tendsto (fun w : unitCircle => argumentLift a w - (m : ℝ)) (𝓝 (circleParam y)) (𝓝 (L s)) :=
    hsub_eq ▸ hsm_arg.continuousAt.tendsto
  refine hsm_loc.congrOfEqOnNhd ?_
  filter_upwards [htend_arg.eventually hLinv.rightInverseNear] with w hw
  dsimp only [Function.comp_apply, id_eq] at hw
  apply hθ_bij.1
  rw [hθ_r w, ← hL_cp, hw, show argumentLift a w - m = argumentLift a w + ((-m : ℤ) : ℝ) by push_cast; ring,
    circleParam_add, circleParam_int, mul_one, circleParam_argumentLift]

end AngleLift

/-! ## Section 3 — Explicit `C^∞` Star-Shaped Planar Disk Builder -/

section StarShapedDisk

/-- **Explicit `C^∞` Star-Shaped Planar Disk Builder (`l4WI_starShapedDisk_exists`)**. -/
theorem l4WI_starShapedDisk_exists
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hγ_rad : ∀ v, r₀ < ‖γ v‖)
    (hγ_star : ∀ s : ℝ, 0 < l4WI_windingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀) :
    ∃ d : ℂ → ℂ,
      DiffeoOn d closedUnitDisk ∧
      (∀ v : unitCircle, d v.val = γ v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v) ∧
      (∀ z : ℂ, 3 / 4 < ‖z‖ → ‖z‖ ≤ 1 → d z = ‖z‖ • γ (radialDirection z)) := by
  have hγ_ne : ∀ v, γ v ≠ 0 := fun v h0 => by have := hγ_rad v; rw [h0, norm_zero] at this; linarith
  obtain ⟨θ_inv, L, hθinv_sm, hθ_l, hθ_r, hL_cd, hL_pos, hL_cp, hL_per⟩ :=
    l4WI_starCurve_angleLift γ hγ_sm hγ_ne hγ_star v₀ hv₀ huniq
  have hL_per_int : ∀ (m : ℤ) (s : ℝ), L (s + m) = L s + m := fun m => by
    induction m using Int.induction_on with
    | zero => intro s; simp
    | succ k ih =>
      intro s; push_cast; rw [← add_assoc, hL_per]
      have h := ih s; push_cast at h; linarith
    | pred k ih =>
      intro s; push_cast
      have h := hL_per (s - (k : ℝ) - 1)
      have h1 : s - (k : ℝ) - 1 + 1 = s + -(k : ℝ) := by ring
      have h2 := ih s; push_cast at h2; rw [h1, h2] at h
      rw [show s + (-(k : ℝ) - 1) = s - (k : ℝ) - 1 by ring]; linarith
  let β₁ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 1)
  let β₂ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 2)
  let ang : ℝ → ℝ → ℝ := fun r s => (1 - β₁ r) * s + β₁ r * L s
  have hβ₁_cd : ContDiff ℝ ∞ β₁ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hβ₂_cd : ContDiff ℝ ∞ β₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hang_per : ∀ (r : ℝ) (m : ℤ) (s : ℝ), ang r (s + m) = ang r s + m := fun r m s => by
    dsimp only [ang]; rw [hL_per_int]; ring
  have hang_ds : ∀ r s, HasDerivAt (ang r) ((1 - β₁ r) + β₁ r * deriv L s) s := fun r s =>
    (((hasDerivAt_id s).const_mul (1 - β₁ r)).add
      ((hL_cd.differentiable (by simp) s).hasDerivAt.const_mul (β₁ r))).congr_deriv (by ring)
  have hang_ds_pos : ∀ r s, 0 < (1 - β₁ r) + β₁ r * deriv L s := fun r s => by
    have h0 := Real.smoothTransition.nonneg (4 * r - 1)
    have h1 := Real.smoothTransition.le_one (4 * r - 1)
    have hLp := hL_pos s
    by_cases hb : β₁ r = 0
    · rw [hb]; norm_num
    · have : 0 < β₁ r := lt_of_le_of_ne h0 (Ne.symm hb); nlinarith
  let Θ : ℂ → ℂ := fun z =>
    if z = 0 then 0 else ‖z‖ • (circleParam (ang ‖z‖ (argumentLift 0 (radialDirection z)))).val
  have hΘ_pol : ∀ {r s : ℝ}, 0 < r → Θ (l4WI_polarMap (r, s)) = l4WI_polarMap (r, ang r s) := by
    intro r s hr
    have hne : l4WI_polarMap (r, s) ≠ 0 := smul_ne_zero hr.ne' (unitSphere.ne _)
    have hn : ‖l4WI_polarMap (r, s)‖ = r := by
      dsimp only [l4WI_polarMap]; rw [norm_smul, Real.norm_of_nonneg hr.le, unitSphere.unit, mul_one]
    have hrad : radialDirection (l4WI_polarMap (r, s)) = circleParam s := by
      dsimp only [l4WI_polarMap]; rw [radialDirection_smul hr _, radialDirection_at]
    dsimp only [Θ]; rw [ite_eq_right hne, hn, hrad]; dsimp only [l4WI_polarMap]
    obtain ⟨m, hm⟩ := circleParam_eq.mp (circleParam_argumentLift 0 (circleParam s))
    rw [hm, hang_per, circleParam_add, circleParam_int, mul_one]
  have hΘ_norm : ∀ z, ‖Θ z‖ = ‖z‖ := fun z => by
    by_cases h0 : z = 0
    · simp [Θ, h0]
    · simp only [Θ, ite_eq_right h0, norm_smul, norm_norm, unitSphere.unit, mul_one]
  have hΘ_in : ∀ z, ‖z‖ ≤ 1 / 4 → Θ z = z := fun z hz => by
    by_cases h0 : z = 0
    · simp [Θ, h0]
    · simp only [Θ, ite_eq_right h0, ang, show β₁ ‖z‖ = 0 from Real.smoothTransition.zero_of_nonpos (by linarith),
        sub_zero, one_mul, zero_mul, add_zero, circleParam_argumentLift]; exact scale_radialDirection z
  have hΘ_out : ∀ z, 1 / 2 ≤ ‖z‖ → Θ z = ‖z‖ • (radialDirection (γ (radialDirection z))).val := fun z hz => by
    simp only [Θ, ite_eq_right (norm_pos_iff.mp (by linarith)), ang,
      show β₁ ‖z‖ = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      sub_self, zero_mul, one_mul, zero_add, hL_cp, circleParam_argumentLift]
  have hΘ_ld : ∀ z, LocalDiffeoAt Θ z := fun z => by
    by_cases hz : ‖z‖ < 1 / 4
    · exact (LocalDiffeoAt.id z).congrNear (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)) fun w hw =>
        hΘ_in w (mem_ball_zero_iff.mp hw).le)
    · have hr : 0 < ‖z‖ := by linarith [not_lt.mp hz]
      obtain ⟨s, hs⟩ := circleParam_surj (radialDirection z)
      have hzp : l4WI_polarMap (‖z‖, s) = z := by dsimp only [l4WI_polarMap]; rw [hs]; exact scale_radialDirection z
      rw [← hzp]
      refine l4WI_localDiffeoAt_of_polar_conj (F_pol := fun q => (q.1, ang q.1 q.2)) hr hr ?_
        (by filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hr] with q hq; exact hΘ_pol hq)
      have hβ_c := (hβ₁_cd.differentiable (by simp) ‖z‖).hasDerivAt.hasFDerivAt.comp (‖z‖, s)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (‖z‖, s)))
      have hβ_d : HasFDerivAt (fun q : ℝ × ℝ => β₁ q.1)
          (deriv β₁ ‖z‖ • ContinuousLinearMap.fst ℝ ℝ ℝ) (‖z‖, s) :=
        hβ_c.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
      have hL_c := (hL_cd.differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (‖z‖, s)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (‖z‖, s)))
      have hL_d : HasFDerivAt (fun q : ℝ × ℝ => L q.2)
          (deriv L s • ContinuousLinearMap.snd ℝ ℝ ℝ) (‖z‖, s) :=
        hL_c.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
      have ht1 : HasFDerivAt (fun q : ℝ × ℝ => (1 - β₁ q.1) * q.2)
          (((1 - β₁ ‖z‖) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (s • (-(deriv β₁ ‖z‖ • ContinuousLinearMap.fst ℝ ℝ ℝ)))) (‖z‖, s) :=
        ((hasFDerivAt_const (1 : ℝ) (‖z‖, s)).fun_sub hβ_d).fun_mul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (‖z‖, s))) |>.congr_fderiv
          (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul])
      have ht2 : HasFDerivAt (fun q : ℝ × ℝ => β₁ q.1 * L q.2)
          ((β₁ ‖z‖ • (deriv L s • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            (L s • (deriv β₁ ‖z‖ • ContinuousLinearMap.fst ℝ ℝ ℝ))) (‖z‖, s) :=
        (hβ_d.fun_mul hL_d).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul])
      have hd2 : HasFDerivAt (fun q : ℝ × ℝ => ang q.1 q.2)
          ((deriv β₁ ‖z‖ * (L s - s)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ((1 - β₁ ‖z‖) + β₁ ‖z‖ * deriv L s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (‖z‖, s) :=
        (ht1.fun_add ht2).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
      refine l4WI_localDiffeoAt_real2 (a := 1) (b := 0) (SmoothAt.of_contDiff contDiff_fst)
        (SmoothAt.of_contDiff
          (((contDiff_const.sub (hβ₁_cd.comp contDiff_fst)).mul contDiff_snd).add
            ((hβ₁_cd.comp contDiff_fst).mul (hL_cd.comp contDiff_snd))))
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (‖z‖, s))).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp))
        hd2 (by linarith [hang_ds_pos ‖z‖ s])
  have hΘ_inj : Injective Θ := fun z₁ z₂ heq => by
    have hn : ‖z₁‖ = ‖z₂‖ := by rw [← hΘ_norm z₁, ← hΘ_norm z₂, heq]
    by_cases h1 : z₁ = 0
    · rw [h1, norm_zero] at hn; exact h1.trans (norm_eq_zero.mp hn.symm).symm
    · have hr : 0 < ‖z₁‖ := norm_pos_iff.mpr h1
      obtain ⟨s₁, hs₁⟩ := circleParam_surj (radialDirection z₁)
      obtain ⟨s₂, hs₂⟩ := circleParam_surj (radialDirection z₂)
      have hz1 : z₁ = l4WI_polarMap (‖z₁‖, s₁) := by dsimp only [l4WI_polarMap]; rw [hs₁]; exact (scale_radialDirection z₁).symm
      have hz2 : z₂ = l4WI_polarMap (‖z₁‖, s₂) := by dsimp only [l4WI_polarMap]; rw [hs₂, hn]; exact (scale_radialDirection z₂).symm
      rw [hz1, hz2, hΘ_pol hr, hΘ_pol hr] at heq
      dsimp only [l4WI_polarMap] at heq
      obtain ⟨m, hm⟩ := circleParam_eq.mp (Subtype.ext (smul_right_injective ℂ hr.ne' heq))
      have hmono := strictMono_of_deriv_pos fun s => by rw [(hang_ds ‖z₁‖ s).deriv]; exact hang_ds_pos ‖z₁‖ s
      have hs_eq : s₁ = s₂ + m := hmono.injective (by rw [hm, hang_per])
      rw [hz1, hz2]; dsimp only [l4WI_polarMap]; rw [circleParam_eq.mpr ⟨m, hs_eq⟩]
  let R_rad : unitCircle → ℝ := fun u => ‖γ (θ_inv u)‖
  have hR_sm : ∀ s : ℝ, SmoothAt (fun t => R_rad (circleParam t)) s := fun s =>
    (((smoothAt_circleParam s).thenComp (hθinv_sm _)).thenComp (hγ_sm _)).thenComp
      (SmoothAt.of_contDiffOn (fun w hw => (contDiffAt_norm ℝ hw).contDiffWithinAt)
        (isOpen_ne.mem_nhds (hγ_ne _)))
  let F_rad : ℝ → ℝ → ℝ := fun r s => r * ((1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s))
  have hF_dr_pos : ∀ {r s : ℝ}, 0 < r →
      0 < ((1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s)) +
        r * (deriv β₂ r * (R_rad (circleParam s) - r₀)) := fun {r s} hr => by
    have h0 : 0 ≤ β₂ r := Real.smoothTransition.nonneg (4 * r - 2)
    have h1 : β₂ r ≤ 1 := Real.smoothTransition.le_one (4 * r - 2)
    have hRg : r₀ < R_rad (circleParam s) := hγ_rad (θ_inv (circleParam s))
    have hd : 0 ≤ deriv β₂ r := by
      have hlin : HasDerivAt (fun x : ℝ => 4 * x - 2) 4 r := by
        simpa using ((hasDerivAt_id r).const_mul (4 : ℝ)).sub_const (2 : ℝ)
      have hbd := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r hlin
      rw [show deriv β₂ r = deriv Real.smoothTransition (4 * r - 2) * 4 from hbd.deriv]
      exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)
    have hbase : 0 < (1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s) := by nlinarith
    have hterm : 0 ≤ r * (deriv β₂ r * (R_rad (circleParam s) - r₀)) :=
      mul_nonneg hr.le (mul_nonneg hd (by linarith))
    linarith
  have hF_pos : ∀ {r s : ℝ}, 0 < r → 0 < F_rad r s := fun {r s} hr => by
    have h0 : 0 ≤ β₂ r := Real.smoothTransition.nonneg (4 * r - 2)
    have h1 : β₂ r ≤ 1 := Real.smoothTransition.le_one (4 * r - 2)
    have hRg : r₀ < R_rad (circleParam s) := hγ_rad (θ_inv (circleParam s))
    have hbase : 0 < (1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s) := by nlinarith
    exact mul_pos hr hbase
  let Φ : ℂ → ℂ := fun w =>
    if w = 0 then 0 else ((1 - β₂ ‖w‖) * r₀ + β₂ ‖w‖ * R_rad (radialDirection w)) • w
  have hΦ_pol : ∀ {r s : ℝ}, 0 < r → Φ (l4WI_polarMap (r, s)) = l4WI_polarMap (F_rad r s, s) := by
    intro r s hr
    have hne : l4WI_polarMap (r, s) ≠ 0 := smul_ne_zero hr.ne' (unitSphere.ne _)
    have hn : ‖l4WI_polarMap (r, s)‖ = r := by
      dsimp only [l4WI_polarMap]; rw [norm_smul, Real.norm_of_nonneg hr.le, unitSphere.unit, mul_one]
    have hrad : radialDirection (l4WI_polarMap (r, s)) = circleParam s := by
      dsimp only [l4WI_polarMap]; rw [radialDirection_smul hr _, radialDirection_at]
    dsimp only [Φ]; rw [ite_eq_right hne, hn, hrad]; dsimp only [l4WI_polarMap, F_rad]
    rw [smul_smul]; congr 1; ring
  have hΦ_in : ∀ w, ‖w‖ ≤ 1 / 2 → Φ w = r₀ • w := fun w hw => by
    by_cases h0 : w = 0
    · simp [Φ, h0]
    · simp [Φ, ite_eq_right h0, show β₂ ‖w‖ = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
  have hΦ_out : ∀ w, 3 / 4 ≤ ‖w‖ → Φ w = R_rad (radialDirection w) • w := fun w hw => by
    simp [Φ, ite_eq_right (norm_pos_iff.mp (by linarith)),
      show β₂ ‖w‖ = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
  have hΦ_ld : ∀ w, LocalDiffeoAt Φ w := fun w => by
    by_cases hw : ‖w‖ < 1 / 2
    · have hsm_in : SmoothAt (fun z : ℂ => r₀ • z) w :=
        SmoothAt.of_contDiff (by fun_prop : ContDiff ℝ ∞ fun z : ℂ => r₀ • z)
      have hfd_in : HasFDerivAt (fun z : ℂ => r₀ • z) (r₀ • ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).const_smul r₀
      exact (l4WI_localDiffeoAt_of_bij hsm_in (by
        rw [hfd_in.fderiv]
        exact ⟨smul_right_injective ℂ hr₀.ne', fun y => ⟨r₀⁻¹ • y, by simp [hr₀.ne']⟩⟩)).congrNear
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw)) fun z hz =>
          hΦ_in z (mem_ball_zero_iff.mp hz).le)
    · have hr : 0 < ‖w‖ := by linarith [not_lt.mp hw]
      obtain ⟨s, hs⟩ := circleParam_surj (radialDirection w)
      have hwp : l4WI_polarMap (‖w‖, s) = w := by dsimp only [l4WI_polarMap]; rw [hs]; exact scale_radialDirection w
      rw [← hwp]
      refine l4WI_localDiffeoAt_of_polar_conj (F_pol := fun q => (F_rad q.1 q.2, q.2)) hr (hF_pos hr) ?_
        (by filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hr] with q hq; exact hΦ_pol hq)
      have hβ_c := (hβ₂_cd.differentiable (by simp) ‖w‖).hasDerivAt.hasFDerivAt.comp (‖w‖, s)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (‖w‖, s)))
      have hβ_f : HasFDerivAt (fun q : ℝ × ℝ => β₂ q.1)
          (deriv β₂ ‖w‖ • ContinuousLinearMap.fst ℝ ℝ ℝ) (‖w‖, s) :=
        hβ_c.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
      have hR_c := ((hR_sm s).contDiffAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.comp (‖w‖, s)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (‖w‖, s)))
      have hR_f : HasFDerivAt (fun q : ℝ × ℝ => R_rad (circleParam q.2))
          (deriv (fun t => R_rad (circleParam t)) s • ContinuousLinearMap.snd ℝ ℝ ℝ) (‖w‖, s) :=
        hR_c.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
      have hsm_β : SmoothAt (fun q : ℝ × ℝ => β₂ q.1) (‖w‖, s) :=
        SmoothAt.of_contDiff (hβ₂_cd.comp contDiff_fst)
      have hsm_R : SmoothAt (fun q : ℝ × ℝ => R_rad (circleParam q.2)) (‖w‖, s) :=
        (SmoothAt.snd (‖w‖, s)).thenComp (hR_sm s)
      have hsm1 : SmoothAt (fun q : ℝ × ℝ => F_rad q.1 q.2) (‖w‖, s) :=
        (SmoothAt.fst (‖w‖, s)).smul
          ((((SmoothAt.const (‖w‖, s) (1 : ℝ)).sub hsm_β).smul (SmoothAt.const _ r₀)).add
            (hsm_β.smul hsm_R))
      have hd1 : HasFDerivAt (fun q : ℝ × ℝ => F_rad q.1 q.2)
          ((((1 - β₂ ‖w‖) * r₀ + β₂ ‖w‖ * R_rad (circleParam s)) +
              ‖w‖ * (deriv β₂ ‖w‖ * (R_rad (circleParam s) - r₀))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (‖w‖ * β₂ ‖w‖ * deriv (fun t => R_rad (circleParam t)) s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (‖w‖, s) :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (‖w‖, s))).fun_mul
          ((((hasFDerivAt_const (1 : ℝ) (‖w‖, s)).fun_sub hβ_f).mul_const r₀).fun_add
            (hβ_f.fun_mul hR_f))).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp [smul_eq_mul]; ring)
      refine l4WI_localDiffeoAt_real2 (c := 0) (d := 1) hsm1 (SmoothAt.snd (‖w‖, s)) hd1
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (‖w‖, s))).congr_fderiv
          (ContinuousLinearMap.ext fun ⟨u, v⟩ => by simp))
        (by linarith [hF_dr_pos (s := s) hr])
  have hΦ_inj : Injective Φ := fun w₁ w₂ heq => by
    have hfp : ∀ w, 0 < (1 - β₂ ‖w‖) * r₀ + β₂ ‖w‖ * R_rad (radialDirection w) := fun w => by
      have h0 : 0 ≤ β₂ ‖w‖ := Real.smoothTransition.nonneg (4 * ‖w‖ - 2)
      have h1 : β₂ ‖w‖ ≤ 1 := Real.smoothTransition.le_one (4 * ‖w‖ - 2)
      have hRg : r₀ < R_rad (radialDirection w) := hγ_rad (θ_inv (radialDirection w))
      nlinarith
    by_cases h1 : w₁ = 0
    · subst h1; symm; by_contra h2
      exact smul_ne_zero (hfp w₂).ne' h2 (by simpa [Φ, ite_eq_right h2] using heq.symm)
    · have h2 : w₂ ≠ 0 := fun h => by
        subst h; exact smul_ne_zero (hfp w₁).ne' h1 (by simpa [Φ, ite_eq_right h1] using heq)
      have hrad : radialDirection w₁ = radialDirection w₂ := by
        have r1 : radialDirection (Φ w₁) = radialDirection w₁ := by
          simp only [Φ, ite_eq_right h1]; exact radialDirection_smul (hfp w₁) w₁
        have r2 : radialDirection (Φ w₂) = radialDirection w₂ := by
          simp only [Φ, ite_eq_right h2]; exact radialDirection_smul (hfp w₂) w₂
        rw [← r1, ← r2, heq]
      obtain ⟨s, hs⟩ := circleParam_surj (radialDirection w₁)
      have hmono : StrictMonoOn (fun r => F_rad r s) (Ioi 0) :=
        strictMonoOn_of_deriv_pos (convex_Ioi 0)
          ((continuous_id.mul (((continuous_const.sub hβ₂_cd.continuous).mul continuous_const).add
            (hβ₂_cd.continuous.mul continuous_const))).continuousOn)
          fun r hr => by
            rw [interior_Ioi] at hr
            have hβ_d := (hβ₂_cd.differentiable (by simp) r).hasDerivAt
            have hd : HasDerivAt (fun t => F_rad t s)
                (((1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s)) +
                  r * (deriv β₂ r * (R_rad (circleParam s) - r₀))) r :=
              ((hasDerivAt_id' r).fun_mul ((((hasDerivAt_const r (1 : ℝ)).fun_sub hβ_d).mul_const r₀).fun_add
                (hβ_d.mul_const (R_rad (circleParam s))))).congr_deriv (by ring)
            rw [hd.deriv]; exact hF_dr_pos hr
      have hn1 : ‖Φ w₁‖ = F_rad ‖w₁‖ s := by
        dsimp only [Φ, F_rad]; rw [ite_eq_right h1, norm_smul, Real.norm_of_nonneg (hfp w₁).le, hs]; ring
      have hn2 : ‖Φ w₂‖ = F_rad ‖w₂‖ s := by
        dsimp only [Φ, F_rad]; rw [ite_eq_right h2, norm_smul, Real.norm_of_nonneg (hfp w₂).le, ← hrad, hs]; ring
      rw [← scale_radialDirection w₁, ← scale_radialDirection w₂,
        hmono.injOn (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2) (by rw [← hn1, ← hn2, heq]), hrad]
  refine ⟨Φ ∘ Θ, ⟨fun z _ => (hΘ_ld z).join (hΦ_ld (Θ z)), (hΦ_inj.comp hΘ_inj).injOn⟩, ?_, ?_, ?_⟩
  · intro v; change Φ (Θ v.val) = γ v
    rw [hΘ_out v.val (by rw [v.unit]; norm_num), v.unit, one_smul, radialDirection_at v,
      hΦ_out _ (by rw [unitSphere.unit]; norm_num), radialDirection_at]
    dsimp [R_rad]; rw [hθ_l]; exact scale_radialDirection (γ v)
  · intro z hz
    have hz_lt := mem_ball_zero_iff.mp hz
    by_cases h0 : z = 0
    · exact ⟨0, v₀, le_rfl, zero_lt_one, by simp [h0, Θ, Φ]⟩
    · set w := Θ z; have hwn := hΘ_norm z; have hwne : w ≠ 0 := norm_pos_iff.mp (hwn ▸ norm_pos_iff.mpr h0)
      set u := radialDirection w
      set v := θ_inv u; have hRp := norm_pos_iff.mpr (hγ_ne v)
      have h0b : 0 ≤ β₂ ‖z‖ := Real.smoothTransition.nonneg (4 * ‖z‖ - 2)
      have h1b : β₂ ‖z‖ ≤ 1 := Real.smoothTransition.le_one (4 * ‖z‖ - 2)
      have hfpos : 0 < (1 - β₂ ‖z‖) * r₀ + β₂ ‖z‖ * ‖γ v‖ := by nlinarith [hγ_rad v]
      have hfle : (1 - β₂ ‖z‖) * r₀ + β₂ ‖z‖ * ‖γ v‖ ≤ ‖γ v‖ := by nlinarith [hγ_rad v]
      refine ⟨‖z‖ * ((1 - β₂ ‖z‖) * r₀ + β₂ ‖z‖ * ‖γ v‖) / ‖γ v‖, v,
        div_nonneg (mul_nonneg (norm_nonneg z) hfpos.le) hRp.le,
        (div_lt_one hRp).mpr (by nlinarith [norm_nonneg z]), ?_⟩
      change Φ w = _; simp only [Φ, ite_eq_right hwne]
      have hw_sc : w = ‖z‖ • u.val := hwn ▸ (scale_radialDirection w).symm
      have hγ_sc : γ v = ‖γ v‖ • u.val := by
        have hu_eq : radialDirection (γ v) = u := hθ_r u
        rw [← hu_eq]; exact (scale_radialDirection (γ v)).symm
      change ((1 - β₂ ‖w‖) * r₀ + β₂ ‖w‖ * R_rad u) • w = _
      rw [hwn]
      conv_lhs => rhs; rw [hw_sc]
      conv_rhs => rhs; rw [hγ_sc]
      rw [smul_smul, smul_smul]
      congr 1; dsimp only [R_rad]; field_simp [hRp.ne']; rfl
  · intro z hgt _
    change Φ (Θ z) = ‖z‖ • γ (radialDirection z)
    rw [hΘ_out z (by linarith), hΦ_out _ (by rw [norm_smul, norm_norm, unitSphere.unit, mul_one]; linarith),
      radialDirection_smul (by linarith) _, radialDirection_at]
    dsimp only [R_rad]; rw [hθ_l, smul_smul, mul_comm, ← smul_smul, scale_radialDirection]

end StarShapedDisk

/-! ## Section 4 — Flat 4D Teardrop-Plane Thickening (`l4WI_flatTeardropThickening`) -/

section FlatTeardropThickening

/-- Embeds a planar disk `d : ℂ → ℂ` into `fsKinkTeardropPlane` with orthogonal normal frame. -/
def l4WI_flatTeardropThickening (d : ℂ → ℂ) (p : complexTwoSpace) : complexTwoSpace :=
  (toComplex p.2.re (d p.1).im, toComplex (d p.1).re p.2.im)

/-- Core map `z ↦ (toComplex 0 (d z).im, toComplex (d z).re 0)` into `fsKinkTeardropPlane`. -/
def l4WI_flatTeardropCore (d : ℂ → ℂ) (z : ℂ) : complexTwoSpace :=
  (toComplex 0 (d z).im, toComplex (d z).re 0)

/-- Constant orthogonal permutation CLE `(u, w) ↦ (toComplex w.re u.im, toComplex u.re w.im)`. -/
def l4WI_teardropPlanePerm : complexTwoSpace ≃L[ℝ] complexTwoSpace :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (toComplex p.2.re p.1.im, toComplex p.1.re p.2.im)
      invFun := fun q => (toComplex q.2.re q.1.im, toComplex q.1.re q.2.im)
      map_add' := fun p q => by apply Prod.ext <;> apply Complex.ext <;> simp
      map_smul' := fun c p => by apply Prod.ext <;> apply Complex.ext <;> simp
      left_inv := fun p => by apply Prod.ext <;> apply Complex.ext <;> simp
      right_inv := fun q => by apply Prod.ext <;> apply Complex.ext <;> simp }

theorem l4WI_flatTeardropThickening_diffeoOn {d : ℂ → ℂ} {S : Set ℂ} (hd : DiffeoOn d S) :
    DiffeoOn (l4WI_flatTeardropThickening d) (S ×ˢ (univ : Set ℂ)) :=
  (hd.prodMap (DiffeoOn.id univ)).join
    ⟨fun q _ => LocalDiffeoAt.lin l4WI_teardropPlanePerm q, l4WI_teardropPlanePerm.injective.injOn⟩
    (mapsTo_univ _ _)

theorem l4WI_flatTeardropThickening_thickeningAt {d : ℂ → ℂ} {S : Set ℂ} (hd : DiffeoOn d S)
    {z : ℂ} (hz : z ∈ S) :
    ThickeningAt (l4WI_flatTeardropThickening d) (l4WI_flatTeardropCore d) z :=
  ⟨(l4WI_flatTeardropThickening_diffeoOn hd).localDiffeoAt (z, 0) ⟨hz, trivial⟩,
   Eventually.of_forall fun _ => rfl⟩

theorem l4WI_flatTeardropCore_embeddingOn {d : ℂ → ℂ} {S : Set ℂ} (hd : DiffeoOn d S) :
    EmbeddingOn (l4WI_flatTeardropCore d) S :=
  ⟨fun _ hz => (l4WI_flatTeardropThickening_thickeningAt hd hz).immersionAt,
   fun z₁ hz₁ z₂ hz₂ h => hd.injOn hz₁ hz₂ (Complex.ext
     (by simpa [l4WI_flatTeardropCore] using congrArg (fun p : complexTwoSpace => p.2.re) h)
     (by simpa [l4WI_flatTeardropCore] using congrArg (fun p : complexTwoSpace => p.1.im) h))⟩

theorem l4WI_flatTeardropThickening_hasNullFrameLoop {d : ℂ → ℂ} (hd : DiffeoOn d closedUnitDisk) :
    HasNullFrameLoop (l4WI_flatTeardropThickening d) :=
  (show FramedDisk (l4WI_flatTeardropThickening d) univ from
    ⟨fun z hz => (l4WI_flatTeardropThickening_diffeoOn hd).localDiffeoAt z ⟨hz.1, trivial⟩,
     fun _ _ => trivial⟩).nullFrameLoop

/-- **Centered Teardrop-Plane Star-Shaped Outlet Disk Builder (`l4WI_teardropPlane_starDisk_exists`)**. -/
theorem l4WI_teardropPlane_starDisk_exists
    (c₀ : ℂ) (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hγ_rad : ∀ v, r₀ < ‖γ v - c₀‖)
    (hγ_star : ∀ s : ℝ, 0 < l4WI_windingDeriv (fun v => γ v - c₀) s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀ - c₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v - c₀) = 1 → v = v₀) :
    ∃ d_pl : ℂ → ℂ,
      let d₂ := l4WI_flatTeardropCore d_pl
      let w₂ := l4WI_flatTeardropThickening d_pl
      DiffeoOn d_pl closedUnitDisk ∧
      EmbeddingOn d₂ closedUnitDisk ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂ d₂ z) ∧
      HasNullFrameLoop w₂ ∧
      (∀ v : unitCircle, d_pl v.val = γ v) ∧
      (∀ z, d₂ z ∈ fsKinkTeardropPlane) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧
        d_pl z = c₀ + c • (γ v - c₀)) ∧
      (∀ z : ℂ, 3 / 4 < ‖z‖ → ‖z‖ ≤ 1 →
        d_pl z = c₀ + ‖z‖ • (γ (radialDirection z) - c₀)) := by
  obtain ⟨d0, hd0_dif, hd0_bdy, hd0_int, hd0_col⟩ :=
    l4WI_starShapedDisk_exists (fun v => γ v - c₀)
      (fun v => (hγ_sm v).thenComp (SmoothAt.of_contDiff (contDiff_id.sub contDiff_const)))
      hr₀ hγ_rad hγ_star v₀ hv₀ huniq
  let d_pl : ℂ → ℂ := fun z => c₀ + d0 z
  have htr : DiffeoOn (fun w : ℂ => c₀ + w) univ :=
    ⟨fun w _ => l4WI_localDiffeoAt_of_bij (SmoothAt.of_contDiff (contDiff_const.add contDiff_id)) (by
      have hf : HasFDerivAt (fun w : ℂ => c₀ + w) (ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).const_add c₀
      rw [hf.fderiv]; exact bijective_id),
     (add_right_injective c₀).injOn⟩
  have hd_dif : DiffeoOn d_pl closedUnitDisk := hd0_dif.join htr (mapsTo_univ _ _)
  refine ⟨d_pl, hd_dif, l4WI_flatTeardropCore_embeddingOn hd_dif,
    fun z hz => l4WI_flatTeardropThickening_thickeningAt hd_dif hz,
    l4WI_flatTeardropThickening_hasNullFrameLoop hd_dif,
    fun v => by dsimp only [d_pl]; rw [hd0_bdy v]; ring,
    fun z => ⟨by simp [l4WI_flatTeardropCore], by simp [l4WI_flatTeardropCore]⟩,
    fun z hz => let ⟨c, v, hc0, hc1, h⟩ := hd0_int z hz; ⟨c, v, hc0, hc1, by dsimp only [d_pl]; rw [h]⟩,
    fun z h1 h2 => by dsimp only [d_pl]; rw [hd0_col z h1 h2]⟩

end FlatTeardropThickening

#print axioms l4WI_localDiffeoAt_polar
#print axioms l4WI_starCurve_angleLift
#print axioms l4WI_starShapedDisk_exists
#print axioms l4WI_flatTeardropThickening_diffeoOn
#print axioms l4WI_flatTeardropThickening_hasNullFrameLoop
#print axioms l4WI_teardropPlane_starDisk_exists

end Poincare4DModern.Core
