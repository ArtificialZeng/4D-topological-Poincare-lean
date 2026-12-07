import Poincare4DModern.Core.OAI_SwarmL4Teardrop_ModelStage4D

/-!
# Frontier #5 Teardrop Model Outlet Disks — Module 1B: Explicit `C^∞` Star-Shaped Planar Disk Builder (`OAI_SwarmL4Teardrop_StarDisk4D`)

Constructs an explicit `C^∞` diffeomorphism `d : ℂ → ℂ` on `closedUnitDisk` for any smooth
star-shaped closed curve `γ : unitCircle → ℂ` with `r₀ < ‖γ v‖`, positive winding velocity
`0 < tdCurveWindingDeriv γ s`, and unique positive-real crossing `v₀`, factoring as
`d = Φ_disk ∘ Θ_disk` (angular twist on `[1/4, 1/2]` + radial stretch on `[1/2, 3/4]`),
matching `γ` identically on `unitCircleSet` and radially `‖z‖ • γ (radialDirection z)` on `3/4 < ‖z‖ ≤ 1`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 3 — Explicit `C^∞` Star-Shaped Planar Disk Builder (`tdStarShapedDisk`) -/

section StarShapedPlanarDisk

private lemma td_radialDirection_val_ne {w : ℂ} (hw : w ≠ 0) :
    (radialDirection w).val = (‖w‖⁻¹ : ℝ) • w := by
  have h := scale_radialDirection w
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  calc (radialDirection w).val
      = (‖w‖⁻¹ * ‖w‖) • (radialDirection w).val := by rw [inv_mul_cancel₀ hn, one_smul]
    _ = (‖w‖⁻¹ : ℝ) • (‖w‖ • (radialDirection w).val) := by rw [smul_smul]
    _ = (‖w‖⁻¹ : ℝ) • w := by rw [h]

private lemma td_circleParam_surjective : Surjective circleParam := fun v =>
  let ⟨s, _, hs⟩ := circleParam_Ico (0 : ℝ) v
  ⟨s, hs⟩

private lemma td_norm_smoothAt {z : ℂ} (hz : z ≠ 0) : SmoothAt (fun w : ℂ => ‖w‖) z := by
  have hns : ContDiffOn ℝ ∞ (fun w : ℂ => w.re ^ 2 + w.im ^ 2) {w : ℂ | w ≠ 0} :=
    ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffOn
  have hcd : ContDiffOn ℝ ∞ (fun w : ℂ => Real.sqrt (w.re ^ 2 + w.im ^ 2)) {w : ℂ | w ≠ 0} :=
    hns.sqrt fun w hw => by
      have := Complex.normSq_pos.mpr hw
      simpa [Complex.normSq_apply, sq] using this.ne'
  have heq : (fun w : ℂ => Real.sqrt (w.re ^ 2 + w.im ^ 2)) = fun w : ℂ => ‖w‖ := by
    funext w
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  rw [heq] at hcd
  exact SmoothAt.of_contDiffOn hcd (isOpen_ne.mem_nhds hz)

/-- Planar angular velocity `γ.re * γ.im' - γ.im * γ.re'` along a `C^∞` curve `γ : unitCircle → ℂ`. -/
def tdCurveWindingDeriv (γ : unitCircle → ℂ) (s : ℝ) : ℝ :=
  (γ (circleParam s)).re * deriv (fun u => (γ (circleParam u)).im) s -
    (γ (circleParam s)).im * deriv (fun u => (γ (circleParam u)).re) s

lemma hasDerivAt_radialArg_of_curve {γ : unitCircle → ℂ} {s : ℝ}
    (hsm : ∀ u, SmoothAt γ u) (hne : γ (circleParam s) ≠ 0) :
    let z := γ (circleParam s)
    let r' := deriv (fun u => (γ (circleParam u)).re) s
    let i' := deriv (fun u => (γ (circleParam u)).im) s
    HasDerivAt (fun u => (radialDirection (γ (circleParam u))).val)
      (toComplex (-z.im * (z.re * i' - z.im * r') / ‖z‖ ^ 3)
        (z.re * (z.re * i' - z.im * r') / ‖z‖ ^ 3)) s := by
  intro z r' i'
  have hγ_cd : ContDiffAt ℝ ∞ (fun u : ℝ => γ (circleParam u)) s :=
    ((smoothAt_circleParam s).thenComp (hsm (circleParam s))).contDiffAt
  have hr_d : HasDerivAt (fun u => (γ (circleParam u)).re) r' s :=
    (Complex.reCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp) |>.hasDerivAt
  have hi_d : HasDerivAt (fun u => (γ (circleParam u)).im) i' s :=
    (Complex.imCLM.contDiff.contDiffAt.comp s hγ_cd).differentiableAt (by simp) |>.hasDerivAt
  have hns_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
    have := Complex.normSq_pos.mpr hne
    simpa [Complex.normSq_apply, sq] using this
  have hns_eq : ∀ w : ℂ, ‖w‖ = Real.sqrt (w.re ^ 2 + w.im ^ 2) := fun w => by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring_nf
  have hnorm_d : HasDerivAt (fun u => ‖γ (circleParam u)‖)
      ((z.re * r' + z.im * i') / ‖z‖) s := by
    have hsq : HasDerivAt (fun u => (γ (circleParam u)).re ^ 2 + (γ (circleParam u)).im ^ 2)
        (2 * z.re * r' + 2 * z.im * i') s :=
      ((hr_d.pow 2).add (hi_d.pow 2)).congr_deriv (by ring)
    have hrt : HasDerivAt (fun u => ‖γ (circleParam u)‖)
        ((2 * z.re * r' + 2 * z.im * i') / (2 * Real.sqrt (z.re ^ 2 + z.im ^ 2))) s :=
      (hsq.sqrt hns_pos.ne').congr_of_eventuallyEq (Eventually.of_forall fun u => hns_eq _)
    refine hrt.congr_deriv ?_
    rw [← hns_eq z]
    have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    field_simp [hn0]
  have hre_div : HasDerivAt (fun u => (γ (circleParam u)).re / ‖γ (circleParam u)‖)
      (-z.im * (z.re * i' - z.im * r') / ‖z‖ ^ 3) s := by
    have h := hr_d.div hnorm_d (norm_ne_zero_iff.mpr hne)
    refine h.congr_deriv ?_
    change (r' * ‖z‖ - z.re * ((z.re * r' + z.im * i') / ‖z‖)) / ‖z‖ ^ 2 = _
    have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    field_simp [hn0]; rw [hns]; ring
  have him_div : HasDerivAt (fun u => (γ (circleParam u)).im / ‖γ (circleParam u)‖)
      (z.re * (z.re * i' - z.im * r') / ‖z‖ ^ 3) s := by
    have h := hi_d.div hnorm_d (norm_ne_zero_iff.mpr hne)
    refine h.congr_deriv ?_
    change (i' * ‖z‖ - z.im * ((z.re * r' + z.im * i') / ‖z‖)) / ‖z‖ ^ 2 = _
    have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    field_simp [hn0]; rw [hns]; ring
  have htc := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt s (hre_div.prodMk him_div)
  have hev_ne : ∀ᶠ u in 𝓝 s, γ (circleParam u) ≠ 0 :=
    hγ_cd.continuousAt.eventually (isOpen_ne.mem_nhds hne)
  refine htc.congr_of_eventuallyEq (hev_ne.mono fun u h0 => ?_)
  change (radialDirection (γ (circleParam u))).val =
    toComplex ((γ (circleParam u)).re / ‖γ (circleParam u)‖) ((γ (circleParam u)).im / ‖γ (circleParam u)‖)
  rw [td_radialDirection_val_ne h0]
  apply Complex.ext <;>
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero, add_zero, div_eq_inv_mul]

/-- Any local smooth real lift `f` of `u ↦ radialDirection (γ (circleParam u))` near `s` has
strictly positive derivative `d = tdCurveWindingDeriv γ s / (2π ‖γ (circleParam s)‖²) > 0`. -/
private lemma td_argLift_deriv_pos {γ : unitCircle → ℂ} (hγ_sm : ∀ v, SmoothAt γ v)
    {s d : ℝ} (hne : γ (circleParam s) ≠ 0) (hstar : 0 < tdCurveWindingDeriv γ s)
    {f : ℝ → ℝ} (hfd : HasDerivAt f d s)
    (hev : (fun u => circleParam (f u)) =ᶠ[𝓝 s] fun u => radialDirection (γ (circleParam u))) :
    0 < d := by
  have hfs : circleParam (f s) = radialDirection (γ (circleParam s)) := hev.eq_of_nhds
  have hval1 : HasDerivAt (fun u : ℝ => (circleParam (f u)).val)
      ((2 * Real.pi * d) • (Complex.I * (radialDirection (γ (circleParam s))).val)) s := by
    have hlin : HasDerivAt (fun u : ℝ => ((2 * Real.pi * f u : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi * d : ℝ) : ℂ) * Complex.I) s :=
      ((hfd.const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
    refine (hlin.cexp.congr_of_eventuallyEq (Eventually.of_forall fun u => by rw [circleParam_val])).congr_deriv ?_
    rw [← circleParam_val, hfs]
    simp only [Complex.real_smul]
    ring
  have hval2 := hasDerivAt_radialArg_of_curve hγ_sm hne
  have hval_ev : (fun u : ℝ => (radialDirection (γ (circleParam u))).val) =ᶠ[𝓝 s]
      (fun u : ℝ => (circleParam (f u)).val) :=
    hev.symm.mono fun u hu => congrArg Subtype.val hu
  have hderiv_eq := (hval1.congr_of_eventuallyEq hval_ev).unique hval2
  set z := γ (circleParam s)
  set w := tdCurveWindingDeriv γ s
  have hre := congrArg Complex.re hderiv_eq
  have him := congrArg Complex.im hderiv_eq
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hne
  have hn0 : ‖z‖ ≠ 0 := hnz.ne'
  rw [td_radialDirection_val_ne hne] at hre him
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, one_mul,
    zero_sub, add_zero, zero_add] at hre him
  have hre' : -(2 * Real.pi * d * (‖z‖⁻¹ * z.im)) = -z.im * w / ‖z‖ ^ 3 := by
    dsimp only [w, tdCurveWindingDeriv]; linarith
  have him' : 2 * Real.pi * d * (‖z‖⁻¹ * z.re) = z.re * w / ‖z‖ ^ 3 := by
    dsimp only [w, tdCurveWindingDeriv]; linarith
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hcomb : (2 * Real.pi * d) * (‖z‖⁻¹ * ‖z‖ ^ 2) = ‖z‖ ^ 2 * w / ‖z‖ ^ 3 := by
    rw [← hsq]
    have h1 : (2 * Real.pi * d) * (‖z‖⁻¹ * z.im ^ 2) = z.im ^ 2 * w / ‖z‖ ^ 3 := by
      calc (2 * Real.pi * d) * (‖z‖⁻¹ * z.im ^ 2)
          = (-z.im) * -(2 * Real.pi * d * (‖z‖⁻¹ * z.im)) := by ring
        _ = (-z.im) * (-z.im * w / ‖z‖ ^ 3) := congrArg ((-z.im) * ·) hre'
        _ = z.im ^ 2 * w / ‖z‖ ^ 3 := by ring
    have h2 : (2 * Real.pi * d) * (‖z‖⁻¹ * z.re ^ 2) = z.re ^ 2 * w / ‖z‖ ^ 3 := by
      calc (2 * Real.pi * d) * (‖z‖⁻¹ * z.re ^ 2)
          = z.re * (2 * Real.pi * d * (‖z‖⁻¹ * z.re)) := by ring
        _ = z.re * (z.re * w / ‖z‖ ^ 3) := congrArg (z.re * ·) him'
        _ = z.re ^ 2 * w / ‖z‖ ^ 3 := by ring
    calc (2 * Real.pi * d) * (‖z‖⁻¹ * (z.re ^ 2 + z.im ^ 2))
        = (2 * Real.pi * d) * (‖z‖⁻¹ * z.re ^ 2) + (2 * Real.pi * d) * (‖z‖⁻¹ * z.im ^ 2) := by ring
      _ = z.re ^ 2 * w / ‖z‖ ^ 3 + z.im ^ 2 * w / ‖z‖ ^ 3 := by rw [h2, h1]
      _ = (z.re ^ 2 + z.im ^ 2) * w / ‖z‖ ^ 3 := by ring
  have hA : ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ := by field_simp [hn0]
  have hB : ‖z‖ ^ 2 * w / ‖z‖ ^ 3 = w / ‖z‖ := by field_simp [hn0]
  rw [hA, hB] at hcomb
  have hpos : 0 < w / ‖z‖ := div_pos hstar hnz
  have hpd : 0 < 2 * Real.pi * d := by nlinarith
  nlinarith [Real.pi_pos]

/-- Helper 1: Given a star-shaped smooth curve `γ`, constructs its degree-1 smooth covering lift
`Ψ : ℝ → ℝ` with `Ψ(s+1) = Ψ s + 1`, `circleParam (Ψ s) = radialDirection (γ (circleParam s))`,
`0 < deriv Ψ s`, and smooth inverse `θ_inv` of `θ v = radialDirection (γ v)`. -/
private lemma td_starShaped_angularLift
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v) (hγ_ne : ∀ v, γ v ≠ 0)
    (hγ_star : ∀ s : ℝ, 0 < tdCurveWindingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀) :
    let θ : unitCircle → unitCircle := fun v => radialDirection (γ v)
    ∃ (Ψ : ℝ → ℝ) (θ_inv : unitCircle → unitCircle),
      (∀ x, Ψ (x + 1) = Ψ x + 1) ∧
      (∀ x, circleParam (Ψ x) = θ (circleParam x)) ∧
      (∀ x, SmoothAt Ψ x ∧ 0 < deriv Ψ x) ∧
      LeftInverse θ_inv θ ∧ RightInverse θ_inv θ ∧ (∀ u, SmoothAt θ_inv u) := by
  intro θ
  have hθ_sm : ∀ v, SmoothAt θ v := fun v =>
    (hγ_sm v).thenComp (SmoothAt.radialDirection_smoothAt (hγ_ne v))
  obtain ⟨s₀, _, hs₀_eq⟩ := circleParam_Ico (0 : ℝ) v₀
  have hθ_ld : ∀ v : unitCircle, LocalDiffeoAt θ v := by
    intro v
    obtain ⟨s, rfl⟩ := td_circleParam_surjective v
    obtain ⟨a, ha_ne⟩ : ∃ a : ℝ, θ (circleParam s) ≠ circleParam a := by
      by_cases h1 : θ (circleParam s) = circleParam 0
      · refine ⟨1 / 2, ?_⟩
        rw [h1]
        intro he
        have := (circleParam_eq_of_close (by norm_num : |(0 : ℝ) - 1 / 2| < 1)).mp he
        norm_num at this
      · exact ⟨0, h1⟩
    have hf_sm : SmoothAt (fun u : ℝ => argumentLift a (θ (circleParam u))) s :=
      ((smoothAt_circleParam s).thenComp (hθ_sm (circleParam s))).thenComp (smoothAt_argumentLift ha_ne)
    set α' : ℝ := deriv (fun u : ℝ => argumentLift a (θ (circleParam u))) s
    have hα_d : HasDerivAt (fun u : ℝ => argumentLift a (θ (circleParam u))) α' s :=
      (hf_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
    have hα_pos : 0 < α' :=
      td_argLift_deriv_pos hγ_sm (hγ_ne _) (hγ_star s) hα_d
        (Eventually.of_forall fun u => circleParam_argumentLift a (θ (circleParam u)))
    have hcomp_ld : LocalDiffeoAt (fun u : ℝ => argumentLift a (θ (circleParam u))) s := by
      refine LocalDiffeoAt.of_iso hf_sm ?_
      rw [differential_eq_fderiv]
      have hfd : fderiv ℝ (fun u : ℝ => argumentLift a (θ (circleParam u))) s =
          α' • (1 : ℝ →L[ℝ] ℝ) := by
        apply ContinuousLinearMap.ext; intro x
        simp [hα_d.hasFDerivAt.fderiv, mul_comm]
      rw [hfd]
      refine make_iso ⟨?_, ?_⟩
      · intro x y hxy
        change α' * x = α' * y at hxy
        exact mul_left_cancel₀ hα_pos.ne' hxy
      · intro y
        refine ⟨α'⁻¹ * y, ?_⟩
        simp [mul_inv_cancel_left₀ hα_pos.ne']
    obtain ⟨g_cp, hg_cp⟩ := (localDiffeoAt_circleParam s).inverseGerms
    obtain ⟨g_arg, hg_arg⟩ := (localDiffeoAt_argumentLift ha_ne).inverseGerms
    have hθ_eq : θ =ᶠ[𝓝 (circleParam s)] g_arg ∘ (fun u : ℝ => argumentLift a (θ (circleParam u))) ∘ g_cp := by
      filter_upwards [hg_cp.rightInverseNear,
        ((hθ_sm (circleParam s)).continuousAt.tendsto.eventually hg_arg.leftInverseNear)] with w hw1 hw2
      simp only [Function.comp_apply, id_eq] at hw1 hw2 ⊢
      rw [hw1, hw2]
    have h_inner : LocalDiffeoAt ((fun u : ℝ => argumentLift a (θ (circleParam u))) ∘ g_cp) (circleParam s) :=
      hg_cp.flip.localDiffeoAt.join (by rw [hg_cp.leftInverse_apply]; exact hcomp_ld)
    exact (h_inner.join (by
      simp only [Function.comp_apply, hg_cp.leftInverse_apply]; exact hg_arg.flip.localDiffeoAt)).congrNear hθ_eq
  have hθ_s0 : θ (circleParam s₀) = 1 := hs₀_eq.symm ▸ hv₀
  have hθ_ne1 : ∀ x ∈ Ioo (0 : ℝ) 1, θ (circleParam (s₀ + x)) ≠ 1 := by
    intro x hx h1
    have hv := huniq (circleParam (s₀ + x)) h1
    rw [← hs₀_eq] at hv
    have heq : s₀ + x = s₀ := (circleParam_eq_of_close (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])).mp hv
    linarith [hx.1]
  let ψ : ℝ → ℝ := fun x => argumentLift 0 (θ (circleParam (s₀ + x)))
  have hψ_sm_pos : ∀ x ∈ Ioo (0 : ℝ) 1, SmoothAt ψ x ∧ 0 < deriv ψ x := by
    intro x hx
    have hne1 : θ (circleParam (s₀ + x)) ≠ circleParam 0 := by simpa using hθ_ne1 x hx
    have hsm_ψ : SmoothAt ψ x :=
      ((SmoothAt.of_contDiff (contDiff_const.add contDiff_id)).thenComp
        (smoothAt_circleParam (s₀ + x))).thenComp ((hθ_sm _).thenComp (smoothAt_argumentLift hne1))
    refine ⟨hsm_ψ, ?_⟩
    have hfd_shift : HasDerivAt (fun u : ℝ => ψ (u - s₀)) (deriv ψ x) (s₀ + x) := by
      have h1 : HasDerivAt ψ (deriv ψ x) x := (hsm_ψ.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => u - s₀) 1 (s₀ + x) := (hasDerivAt_id (s₀ + x)).sub_const s₀
      have h1' : HasDerivAt ψ (deriv ψ x) ((s₀ + x) - s₀) := by simpa [add_sub_cancel_left] using h1
      exact (HasDerivAt.comp (h := fun u => u - s₀) (s₀ + x) h1' h2).congr_deriv (mul_one _)
    exact td_argLift_deriv_pos hγ_sm (hγ_ne _) (hγ_star (s₀ + x)) hfd_shift
      (Eventually.of_forall fun u => by
        dsimp only [ψ]; rw [add_sub_cancel]; exact circleParam_argumentLift 0 (θ (circleParam u)))
  have hψ_strict : StrictMonoOn ψ (Ioo (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (hψ_sm_pos x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hψ_sm_pos x (interior_subset hx)).2)
  have hθ_inj : Injective θ := by
    intro v₁ v₂ h12
    by_cases hv1 : v₁ = v₀
    · subst hv1; exact (huniq v₂ (h12.symm.trans hv₀)).symm
    · have hv2 : v₂ ≠ v₀ := fun h => hv1 (huniq v₁ (h12.trans (h ▸ hv₀)))
      obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := circleParam_Ico s₀ v₁
      obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := circleParam_Ico s₀ v₂
      have hx1_Ioo : x₁ - s₀ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (sub_nonneg.mpr hx₁_mem.1) ?_, by linarith [hx₁_mem.2]⟩
        intro h0; exact hv1 (hx₁_eq.symm.trans ((show x₁ = s₀ by linarith) ▸ hs₀_eq))
      have hx2_Ioo : x₂ - s₀ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne (sub_nonneg.mpr hx₂_mem.1) ?_, by linarith [hx₂_mem.2]⟩
        intro h0; exact hv2 (hx₂_eq.symm.trans ((show x₂ = s₀ by linarith) ▸ hs₀_eq))
      have hψ_eq : ψ (x₁ - s₀) = ψ (x₂ - s₀) := by
        dsimp only [ψ]; rw [add_sub_cancel, add_sub_cancel, hx₁_eq, hx₂_eq, h12]
      have hx_eq : x₁ - s₀ = x₂ - s₀ := hψ_strict.injOn hx1_Ioo hx2_Ioo hψ_eq
      rw [← hx₁_eq, ← hx₂_eq, show x₁ = x₂ by linarith]
  have hθ_surj : Surjective θ := by
    have hθ_open : IsOpen (range θ) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨v, rfl⟩
      exact mem_of_superset ((hθ_ld v).image_mem_nhds univ_mem) (by rintro _ ⟨w, _, rfl⟩; exact mem_range_self w)
    have hθ_closed : IsClosed (range θ) := by
      rw [← image_univ]
      exact (isCompact_univ.image (continuous_iff_continuousAt.mpr fun v => (hθ_sm v).continuousAt)).isClosed
    have hconn : IsConnected (univ : Set unitCircle) := by
      have : (univ : Set unitCircle) = circleParam '' univ := by
        rw [image_univ, Set.range_eq_univ.mpr td_circleParam_surjective]
      rw [this]
      exact isConnected_univ.image _ (continuous_iff_continuousAt.mpr fun s => (smoothAt_circleParam s).continuousAt).continuousOn
    have hclopen : IsClopen (range θ) := ⟨hθ_closed, hθ_open⟩
    exact Set.range_eq_univ.mp (hclopen.eq_univ ⟨θ v₀, mem_range_self v₀⟩)
  let θ_inv : unitCircle → unitCircle := Function.surjInv hθ_surj
  have hθ_right : RightInverse θ_inv θ := Function.rightInverse_surjInv hθ_surj
  have hθ_left : LeftInverse θ_inv θ := fun v => hθ_inj (hθ_right (θ v))
  have hθ_inv_sm : ∀ u, SmoothAt θ_inv u := fun u => by
    obtain ⟨g, hg⟩ := (hθ_ld (θ_inv u)).inverseGerms
    obtain ⟨U, hUs, hUo, hUm⟩ := _root_.mem_nhds_iff.mp hg.leftInverseNear
    have hImg : θ '' U ∈ 𝓝 u :=
      hθ_right u ▸ (hθ_ld (θ_inv u)).image_mem_nhds (hUo.mem_nhds hUm)
    have heq : θ_inv =ᶠ[𝓝 u] g :=
      Filter.eventually_of_mem hImg fun y hy => by
        rcases hy with ⟨w, hw, rfl⟩
        have hgw : (g ∘ θ) w = id w := hUs hw
        simp only [Function.comp_apply, id_eq] at hgw
        rw [hθ_left w, hgw]
    exact (hθ_right u ▸ hg.inverseSmoothAt).congrOfEqOnNhd heq
  have h1_ne_half : (1 : unitCircle) ≠ circleParam (-1 / 2 : ℝ) := by
    rw [← circleParam_zero]
    intro h
    have := (circleParam_eq_of_close (by norm_num : |(0 : ℝ) - (-1 / 2)| < 1)).mp h
    norm_num at this
  have hψ_near0 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      ∀ x : ℝ, |x| < δ₀ →
        θ (circleParam (s₀ + x)) ≠ circleParam (-1 / 2 : ℝ) ∧
        (0 < x → argumentLift (-1 / 2) (θ (circleParam (s₀ + x))) = ψ x) ∧
        (x < 0 → argumentLift (-1 / 2) (θ (circleParam (s₀ + x))) = ψ (x + 1) - 1) := by
    let α₀ : ℝ → ℝ := fun x => argumentLift (-1 / 2) (θ (circleParam (s₀ + x)))
    have hα0_sm : SmoothAt α₀ 0 :=
      ((SmoothAt.of_contDiff (contDiff_const.add contDiff_id)).thenComp
        (smoothAt_circleParam (s₀ + 0))).thenComp
        ((hθ_sm _).thenComp (smoothAt_argumentLift (by simpa [hθ_s0] using h1_ne_half)))
    have hα0_0 : α₀ 0 = 0 := by
      dsimp only [α₀]
      rw [add_zero, hθ_s0, ← circleParam_zero,
        argumentLift_circleParam (by norm_num : (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1))]
    have hα0_pos : 0 < deriv α₀ 0 := by
      have h1 : HasDerivAt α₀ (deriv α₀ 0) 0 := (hα0_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun u : ℝ => u - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
      have h1' : HasDerivAt α₀ (deriv α₀ 0) (s₀ - s₀) := by simpa [sub_self] using h1
      have hfd : HasDerivAt (fun u : ℝ => α₀ (u - s₀)) (deriv α₀ 0) s₀ :=
        (HasDerivAt.comp (h := fun u => u - s₀) s₀ h1' h2).congr_deriv (mul_one _)
      exact td_argLift_deriv_pos hγ_sm (hγ_ne _) (hγ_star s₀) hfd
        (Eventually.of_forall fun u => by
          dsimp only [α₀]; rw [add_sub_cancel]; exact circleParam_argumentLift (-1 / 2) (θ (circleParam u)))
    have hcont_θ : ContinuousAt (fun x : ℝ => θ (circleParam (s₀ + x))) 0 :=
      (((SmoothAt.of_contDiff (contDiff_const.add contDiff_id)).thenComp
        (smoothAt_circleParam (s₀ + 0))).thenComp (hθ_sm _)).continuousAt
    have hev_ne : ∀ᶠ x in 𝓝 (0 : ℝ), θ (circleParam (s₀ + x)) ≠ circleParam (-1 / 2 : ℝ) :=
      hcont_θ.eventually (isOpen_ne.mem_nhds (by simpa [hθ_s0] using h1_ne_half))
    have hev_bd : ∀ᶠ x in 𝓝 (0 : ℝ), |α₀ x| < 1 / 4 :=
      hα0_sm.continuousAt.eventually (by
        rw [hα0_0]
        exact (isOpen_lt continuous_abs (continuous_const (y := (1 / 4 : ℝ)))).mem_nhds (by norm_num))
    have hev_sign : ∀ᶠ x in 𝓝 (0 : ℝ), (0 < x → 0 < α₀ x) ∧ (x < 0 → α₀ x < 0) := by
      have hslope : Tendsto (fun x : ℝ => (α₀ x - α₀ 0) / (x - 0)) (𝓝[≠] 0) (𝓝 (deriv α₀ 0)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hα0_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt).congr
          (fun x => by simp [div_eq_inv_mul])
      have hpos_ev := hslope.eventually (Ioi_mem_nhds hα0_pos)
      rw [eventually_nhdsWithin_iff] at hpos_ev
      filter_upwards [hpos_ev] with x hx
      refine ⟨fun hxp => ?_, fun hxn => ?_⟩
      · have h := hx (mem_compl_singleton_iff.mpr hxp.ne')
        rw [hα0_0, sub_zero, sub_zero] at h
        exact (div_pos_iff_of_pos_right hxp).mp h
      · have h := hx (mem_compl_singleton_iff.mpr hxn.ne)
        rw [hα0_0, sub_zero, sub_zero] at h
        by_contra hge
        push Not at hge
        linarith [div_nonpos_of_nonneg_of_nonpos hge hxn.le]
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.mp (hev_ne.and (hev_bd.and hev_sign))
    refine ⟨min δ₀ (1 / 8), lt_min hδ₀_pos (by norm_num), by linarith [min_le_right δ₀ (1 / 8)], fun x hx => ?_⟩
    have hxd : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]; exact hx.trans_le (min_le_left _ _)
    obtain ⟨hne, hbd, hsp, hsn⟩ := hδ₀_ball hxd
    refine ⟨hne, fun hxp => ?_, fun hxn => ?_⟩
    · have ha_mem : α₀ x ∈ Ico (0 : ℝ) (0 + 1) := ⟨(hsp hxp).le, by linarith [(abs_lt.mp hbd).2]⟩
      change α₀ x = argumentLift 0 (θ (circleParam (s₀ + x)))
      conv_rhs => rw [← circleParam_argumentLift (-1 / 2) (θ (circleParam (s₀ + x)))]
      exact (argumentLift_circleParam ha_mem).symm
    · have ha_mem : α₀ x + 1 ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [(abs_lt.mp hbd).1], by linarith [hsn hxn]⟩
      have hcp_eq : θ (circleParam (s₀ + (x + 1))) = circleParam (α₀ x + 1) := by
        have h1 : circleParam (s₀ + (x + 1)) = circleParam (s₀ + x) := by
          rw [show s₀ + (x + 1) = (s₀ + x) + 1 by ring, circleParam_add, circleParam_one, mul_one]
        rw [h1]
        conv_rhs => rw [circleParam_add, circleParam_one, mul_one, circleParam_argumentLift]
      dsimp only [ψ]
      rw [hcp_eq, argumentLift_circleParam ha_mem]
      ring
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hψ_near⟩ := hψ_near0
  let Ψ : ℝ → ℝ := fun x =>
    (⌊x - s₀⌋ : ℝ) + argumentLift 0 (θ (circleParam (s₀ + (x - s₀ - ⌊x - s₀⌋))))
  have hΨ_shift : ∀ x : ℝ, Ψ (x + 1) = Ψ x + 1 := fun x => by
    dsimp only [Ψ]
    rw [show x + 1 - s₀ = (x - s₀) + 1 by ring, Int.floor_add_one]
    push_cast
    ring_nf
  have hΨ_cp : ∀ x : ℝ, circleParam (Ψ x) = θ (circleParam x) := fun x => by
    dsimp only [Ψ]
    rw [circleParam_add, circleParam_int, one_mul, circleParam_argumentLift]
    have hx : s₀ + (x - s₀ - ⌊x - s₀⌋) = x + ((-⌊x - s₀⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [hx, circleParam_add, circleParam_int, mul_one]
  have hΨ_sm_and_pos : ∀ x : ℝ, SmoothAt Ψ x ∧ 0 < deriv Ψ x := by
    intro x
    set n : ℤ := ⌊x - s₀⌋
    set y : ℝ := x - s₀ - (n : ℝ)
    have hy_mem : y ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg (x - s₀), Int.fract_lt_one (x - s₀)⟩
    by_cases hy0 : y = 0
    · have hx_eq : x = s₀ + (n : ℝ) := by linarith [show x - s₀ - (n : ℝ) = 0 from hy0]
      let g_loc : ℝ → ℝ := fun u => (n : ℝ) + argumentLift (-1 / 2) (θ (circleParam (s₀ + (u - x))))
      have hev : Ψ =ᶠ[𝓝 x] g_loc := by
        filter_upwards [Metric.ball_mem_nhds x hδ₀_pos] with u hu
        have hux : |u - x| < δ₀ := by simpa [Real.dist_eq] using hu
        have hnr := hψ_near (u - x) hux
        dsimp only [Ψ, g_loc]
        rcases lt_trichotomy (u - x) 0 with hlt | heq | hgt
        · have hfl : ⌊u - s₀⌋ = n - 1 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [(abs_lt.mp hux).1, hδ₀_lt]
          rw [hfl, hnr.2.2 hlt]
          push_cast
          have he : s₀ + (u - s₀ - ((n : ℝ) - 1)) = s₀ + (u - x + 1) := by linarith
          dsimp only [ψ]; rw [he]; ring
        · have hux0 : u = x := by linarith
          rw [hux0]
          have hfl : ⌊x - s₀⌋ = n := rfl
          rw [hfl, show x - s₀ - (n : ℝ) = 0 from hy0, add_zero, sub_self, add_zero, hθ_s0]
          rw [← circleParam_zero, argumentLift_circleParam (by norm_num : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + 1)),
            argumentLift_circleParam (by norm_num : (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1))]
        · have hfl : ⌊u - s₀⌋ = n := by
            rw [Int.floor_eq_iff]; constructor <;> linarith [(abs_lt.mp hux).2, hδ₀_lt]
          rw [hfl, hnr.2.1 hgt]
          have he : s₀ + (u - s₀ - (n : ℝ)) = s₀ + (u - x) := by linarith
          dsimp only [ψ]; rw [he]
      have hgl_sm : SmoothAt g_loc x := by
        have hne : θ (circleParam (s₀ + (x - x))) ≠ circleParam (-1 / 2 : ℝ) := by
          simpa [hθ_s0] using h1_ne_half
        exact (SmoothAt.const x (n : ℝ)).add
          ((((SmoothAt.of_contDiff (contDiff_const.add (contDiff_id.sub contDiff_const))).thenComp
            (smoothAt_circleParam _)).thenComp (hθ_sm _)).thenComp (smoothAt_argumentLift hne))
      have hΨ_sm : SmoothAt Ψ x := hgl_sm.congrOfEqOnNhd hev
      refine ⟨hΨ_sm, ?_⟩
      exact td_argLift_deriv_pos hγ_sm (hγ_ne _) (hγ_star x)
        (hΨ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        (Eventually.of_forall hΨ_cp)
    · have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hy_mem.1 (Ne.symm hy0), hy_mem.2⟩
      have hev : Ψ =ᶠ[𝓝 x] fun u => (n : ℝ) + ψ (u - s₀ - (n : ℝ)) := by
        have hopen : IsOpen {u : ℝ | (n : ℝ) < u - s₀ ∧ u - s₀ < (n : ℝ) + 1} :=
          (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
            (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩) fun u hu => ?_
        have hfl : ⌊u - s₀⌋ = n := Int.floor_eq_iff.mpr ⟨hu.1.le, hu.2⟩
        dsimp only [Ψ, ψ]; rw [hfl]
      have hsub_sm : SmoothAt (fun u : ℝ => u - s₀ - (n : ℝ)) x :=
        SmoothAt.of_contDiff ((contDiff_id.sub contDiff_const).sub contDiff_const)
      have hloc_sm : SmoothAt (fun u : ℝ => (n : ℝ) + ψ (u - s₀ - (n : ℝ))) x :=
        (SmoothAt.const x (n : ℝ)).add (hsub_sm.thenComp (hψ_sm_pos y hy_Ioo).1)
      have hΨ_sm : SmoothAt Ψ x := hloc_sm.congrOfEqOnNhd hev
      refine ⟨hΨ_sm, ?_⟩
      exact td_argLift_deriv_pos hγ_sm (hγ_ne _) (hγ_star x)
        (hΨ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        (Eventually.of_forall hΨ_cp)
  exact ⟨Ψ, θ_inv, hΨ_shift, hΨ_cp, hΨ_sm_and_pos, hθ_left, hθ_right, hθ_inv_sm⟩

/-- Helper 2: Pure angular twist `Θ_disk : ℂ → ℂ` on `[1/4, 1/2]` (`id` on `‖z‖ ≤ 1/4`,
`‖z‖ • θ(z/‖z‖)` on `‖z‖ ≥ 1/2`), preserving norms globally and `LocalDiffeoAt` + `Injective`. -/
private lemma td_starShaped_angularTwist
    (θ : unitCircle → unitCircle) (Ψ : ℝ → ℝ)
    (hΨ_shift : ∀ x, Ψ (x + 1) = Ψ x + 1)
    (hΨ_cp : ∀ x, circleParam (Ψ x) = θ (circleParam x))
    (hΨ_sm_and_pos : ∀ x, SmoothAt Ψ x ∧ 0 < deriv Ψ x) :
    ∃ Θ_disk : ℂ → ℂ,
      (∀ z, LocalDiffeoAt Θ_disk z) ∧ Injective Θ_disk ∧
      (∀ z, ‖Θ_disk z‖ = ‖z‖) ∧
      (∀ z, 1 / 2 ≤ ‖z‖ → Θ_disk z = ‖z‖ • (θ (radialDirection z)).val) := by
  let φ : unitCircle → ℝ := fun u => Ψ (argumentLift 0 u) - argumentLift 0 u
  have hφ_eq : ∀ s : ℝ, φ (circleParam s) = Ψ s - s := fun s => by
    dsimp only [φ]
    obtain ⟨k, hk⟩ := circleParam_iff.mp (circleParam_argumentLift (0 : ℝ) (circleParam s))
    have hshift_int : ∀ m : ℤ, ∀ t : ℝ, Ψ (t + m) - (t + m) = Ψ t - t := fun m t => by
      induction m using Int.induction_on with
      | zero => simp
      | succ j ih =>
        rw [show t + ((j : ℤ) + 1 : ℤ) = (t + (j : ℤ)) + 1 by push_cast; ring, hΨ_shift]
        linarith
      | pred j ih =>
        have h := hΨ_shift (t + (-(j : ℤ) - 1 : ℤ))
        rw [show t + (-(j : ℤ) - 1 : ℤ) + 1 = t + (-(j : ℤ) : ℤ) by push_cast; ring] at h
        push_cast at ih h ⊢
        linarith
    have harg : argumentLift 0 (circleParam s) = s + k := by linarith
    rw [harg, hshift_int k s]
  let β₁ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 1)
  let Θ_disk : ℂ → ℂ := fun z =>
    if z = 0 then 0 else (circleParam (β₁ ‖z‖ * φ (radialDirection z))).val * z
  have hΘ_zero_ball : ∀ z : ℂ, ‖z‖ < 1 / 4 → Θ_disk z = z := fun z hz => by
    by_cases h0 : z = 0
    · simp [Θ_disk, h0]
    · simp only [Θ_disk, h0, ↓reduceIte]
      have hβ : β₁ ‖z‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hβ, zero_mul, circleParam_zero]
      simp
  have hΘ_outer : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → Θ_disk z = ‖z‖ • (θ (radialDirection z)).val := fun z hz => by
    have h0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    simp only [Θ_disk, h0, ↓reduceIte]
    have hβ : β₁ ‖z‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hβ, one_mul]
    obtain ⟨s, hs⟩ := td_circleParam_surjective (radialDirection z)
    have hz_eq : z = ‖z‖ • (circleParam s).val := by
      rw [hs]; exact (scale_radialDirection z).symm
    rw [← hs, hφ_eq s]
    conv_lhs => rw [hz_eq]
    have hmul : (circleParam (Ψ s - s)).val * (‖z‖ • (circleParam s).val) =
        ‖z‖ • ((circleParam (Ψ s - s) * circleParam s).val) := by
      simp [Complex.real_smul]; ring
    rw [hmul, ← circleParam_add, sub_add_cancel, hΨ_cp s]
  have hΘ_norm : ∀ z : ℂ, ‖Θ_disk z‖ = ‖z‖ := fun z => by
    by_cases h0 : z = 0
    · simp [Θ_disk, h0]
    · simp only [Θ_disk, h0, ↓reduceIte, norm_mul, unitSphere.unit, one_mul]
  have hΘ_ld : ∀ z : ℂ, LocalDiffeoAt Θ_disk z := fun z => by
    by_cases h0 : ‖z‖ < 1 / 4
    · exact (LocalDiffeoAt.id z).congrNear
        (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h0) fun w hw =>
          hΘ_zero_ball w hw)
    · have hne : z ≠ 0 := norm_pos_iff.mp (by linarith)
      set r := ‖z‖
      have hr : 0 < r := norm_pos_iff.mpr hne
      obtain ⟨s, hs⟩ := td_circleParam_surjective (radialDirection z)
      let P : ℝ × ℝ → ℂ := fun p => p.1 • (circleParam p.2).val
      have hP_val : P (r, s) = z := by dsimp [P]; rw [hs]; exact scale_radialDirection z
      have hP_ld : ∀ p : ℝ × ℝ, 0 < p.1 → LocalDiffeoAt P p := fun p hp => by
        have hcomp : P = fromPolar ∘ (fun q : ℝ × ℝ => (circleParam q.2, q.1)) := by
          funext q; simp [P, fromPolar]
        rw [hcomp]
        have h1 : LocalDiffeoAt (fun q : ℝ × ℝ => (circleParam q.2, q.1)) p :=
          (LocalDiffeoAt.lin (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) p).join
            (LocalDiffeoAt.prodMap (localDiffeoAt_circleParam p.2) (LocalDiffeoAt.id p.1))
        exact h1.join (inverseGerms_fromPolar (q := (circleParam p.2, p.1)) hp).localDiffeoAt
      let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + β₁ p.1 * (Ψ p.2 - p.2))
      have hG_eq : ∀ p : ℝ × ℝ, 0 < p.1 → Θ_disk (P p) = P (G p) := fun p hp => by
        have hne_p : P p ≠ 0 := smul_ne_zero hp.ne' (unitSphere.ne _)
        have hnorm_p : ‖P p‖ = p.1 := by
          change ‖p.1 • (circleParam p.2).val‖ = p.1
          rw [norm_smul, Real.norm_of_nonneg hp.le, unitSphere.unit, mul_one]
        have hrad_p : radialDirection (P p) = circleParam p.2 :=
          radialDirection_fromPolar (q := (circleParam p.2, p.1)) hp
        simp only [Θ_disk, hne_p, ↓reduceIte, hnorm_p, hrad_p, hφ_eq, P, G]
        rw [circleParam_add]
        simp [Complex.real_smul]; ring
      have hG_ld : LocalDiffeoAt G (r, s) := by
        have hβ_sm : SmoothAt β₁ r :=
          SmoothAt.of_contDiff (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
        have hΨ_sm : SmoothAt Ψ s := (hΨ_sm_and_pos s).1
        have hβ1 : SmoothAt (fun p : ℝ × ℝ => β₁ p.1) (r, s) := (SmoothAt.fst (r, s)).thenComp hβ_sm
        have hΨ2 : SmoothAt (fun p : ℝ × ℝ => Ψ p.2) (r, s) := (SmoothAt.snd (r, s)).thenComp hΨ_sm
        have hG_sm : SmoothAt G (r, s) :=
          (SmoothAt.fst (r, s)).mk ((SmoothAt.snd (r, s)).add (hβ1.mul (hΨ2.sub (SmoothAt.snd (r, s)))))
        refine LocalDiffeoAt.of_iso hG_sm ?_
        set d : ℝ := 1 - β₁ r + β₁ r * deriv Ψ s
        have hβ_mem : 0 ≤ β₁ r ∧ β₁ r ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have hd_pos : 0 < d := by
          have h1 : 0 < deriv Ψ s := (hΨ_sm_and_pos s).2
          dsimp [d]
          rcases eq_or_lt_of_le hβ_mem.1 with h0 | hpos <;> nlinarith
        have hβ_d : HasDerivAt β₁ (deriv β₁ r) r := (hβ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hΨ_d : HasDerivAt Ψ (deriv Ψ s) s := (hΨ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        set a : ℝ := deriv β₁ r * (Ψ s - s)
        have hG2_fd : HasFDerivAt (fun p : ℝ × ℝ => p.2 + β₁ p.1 * (Ψ p.2 - p.2))
            (a • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) := by
          have hf1 := hβ_d.hasFDerivAt.comp (r, s) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
          have hf2 := (hΨ_d.hasFDerivAt.comp (r, s) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).sub
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          have htot := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.add (hf1.mul hf2)
          refine htot.congr_fderiv ?_
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
          simp [a, d]; ring
        have hG_fd : HasFDerivAt G
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (a • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, s) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hG2_fd
        rw [differential_eq_fderiv, hG_fd.fderiv]
        refine make_iso ⟨?_, ?_⟩
        · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
          have h1 : u₁ = u₂ := congrArg Prod.fst h
          have h2 : a * u₁ + d * v₁ = a * u₂ + d * v₂ := congrArg Prod.snd h
          subst h1
          have hv : d * v₁ = d * v₂ := by linarith
          exact Prod.ext rfl (mul_left_cancel₀ hd_pos.ne' hv)
        · rintro ⟨x, y⟩
          refine ⟨(x, d⁻¹ * (y - a * x)), ?_⟩
          apply Prod.ext
          · rfl
          · change a * x + d * (d⁻¹ * (y - a * x)) = y
            field_simp [hd_pos.ne']; ring
      have hPG : LocalDiffeoAt (Θ_disk ∘ P) (r, s) :=
        (hG_ld.join (hP_ld (G (r, s)) hr)).congrNear
          (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hr) fun p hp =>
            hG_eq p hp)
      rw [← hP_val]
      exact hPG.of_comp_localDiffeoAt (hP_ld (r, s) hr)
  have hΘ_inj : Injective Θ_disk := by
    intro z₁ z₂ heq
    have hnorm : ‖z₁‖ = ‖z₂‖ := by rw [← hΘ_norm z₁, ← hΘ_norm z₂, heq]
    by_cases h0 : z₁ = 0
    · subst h0; rw [norm_zero, eq_comm, norm_eq_zero] at hnorm; exact hnorm.symm
    · have h02 : z₂ ≠ 0 := norm_pos_iff.mp (hnorm ▸ norm_pos_iff.mpr h0)
      set r := ‖z₁‖
      have hr : 0 < r := norm_pos_iff.mpr h0
      obtain ⟨s₁, hs₁_mem, hs₁⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₁)
      obtain ⟨s₂, hs₂_mem, hs₂⟩ := circleParam_Ico (0 : ℝ) (radialDirection z₂)
      let f_r : ℝ → ℝ := fun s => s + β₁ r * (Ψ s - s)
      have hf_r_mono : StrictMono f_r := by
        refine strictMono_of_deriv_pos fun s => ?_
        have hΨd := ((hΨ_sm_and_pos s).1.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hfd : HasDerivAt f_r (1 - β₁ r + β₁ r * deriv Ψ s) s :=
          ((hasDerivAt_id s).add ((hΨd.sub (hasDerivAt_id s)).const_mul (β₁ r))).congr_deriv (by ring)
        rw [hfd.deriv]
        have hβ_mem : 0 ≤ β₁ r ∧ β₁ r ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have h1 : 0 < deriv Ψ s := (hΨ_sm_and_pos s).2
        rcases eq_or_lt_of_le hβ_mem.1 with h0 | hpos <;> nlinarith
      have hf_r_shift : ∀ s : ℝ, f_r (s + 1) = f_r s + 1 := fun s => by
        dsimp only [f_r]; rw [hΨ_shift]; ring
      have hcp_eq : circleParam (f_r s₁) = circleParam (f_r s₂) := by
        have hval : (circleParam (f_r s₁)).val = (circleParam (f_r s₂)).val := by
          have hz1 : Θ_disk z₁ = r • (circleParam (f_r s₁)).val := by
            have h1' : Θ_disk z₁ = (circleParam (β₁ r * (Ψ s₁ - s₁))).val * z₁ := by
              simp only [Θ_disk, h0, ↓reduceIte, ← hs₁, hφ_eq]; rfl
            have hsc : z₁ = r • (circleParam s₁).val := hs₁.symm ▸ (scale_radialDirection z₁).symm
            rw [h1', hsc]
            dsimp only [f_r]; rw [circleParam_add]
            simp [Complex.real_smul]; ring
          have hz2 : Θ_disk z₂ = r • (circleParam (f_r s₂)).val := by
            have h2' : Θ_disk z₂ = (circleParam (β₁ r * (Ψ s₂ - s₂))).val * z₂ := by
              simp only [Θ_disk, h02, ↓reduceIte, ← hnorm, ← hs₂, hφ_eq]
            have hsc : z₂ = r • (circleParam s₂).val := hnorm ▸ hs₂.symm ▸ (scale_radialDirection z₂).symm
            rw [h2', hsc]
            dsimp only [f_r]; rw [circleParam_add]
            simp [Complex.real_smul]; ring
          rw [hz1, hz2] at heq
          exact smul_right_injective ℂ hr.ne' heq
        exact Subtype.ext hval
      have hclose : |f_r s₁ - f_r s₂| < 1 := by
        have h1 : f_r s₁ < f_r (s₂ + 1) := hf_r_mono (by linarith [hs₁_mem.2, hs₂_mem.1])
        have h2 : f_r s₂ < f_r (s₁ + 1) := hf_r_mono (by linarith [hs₂_mem.2, hs₁_mem.1])
        rw [hf_r_shift] at h1 h2
        rw [abs_lt]; constructor <;> linarith
      have hs_eq : s₁ = s₂ := hf_r_mono.injective ((circleParam_eq_of_close hclose).mp hcp_eq)
      have hnorm' : ‖z₁‖ = ‖z₂‖ := hnorm
      rw [← scale_radialDirection z₁, ← scale_radialDirection z₂, hnorm', ← hs₁, ← hs₂, hs_eq]
  exact ⟨Θ_disk, hΘ_ld, hΘ_inj, hΘ_norm, hΘ_outer⟩

/-- Helper 3: Pure radial stretch `Φ_disk : ℂ → ℂ` on `[1/2, 3/4]` (`r₀ • w` on `‖w‖ ≤ 1/2`,
`R_rad (radialDirection w) • w` on `‖w‖ ≥ 3/4`), `LocalDiffeoAt` + `Injective`. -/
private lemma td_starShaped_radialStretch
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R_rad : unitCircle → ℝ)
    (hR_gt : ∀ u, r₀ < R_rad u) (hR_sm : ∀ u, SmoothAt R_rad u) :
    ∃ Φ_disk : ℂ → ℂ,
      (∀ w, Φ_disk w = if w = 0 then 0 else
        ((1 - Real.smoothTransition (4 * ‖w‖ - 2)) * r₀ +
          Real.smoothTransition (4 * ‖w‖ - 2) * R_rad (radialDirection w)) • w) ∧
      (∀ w, LocalDiffeoAt Φ_disk w) ∧ Injective Φ_disk ∧
      (∀ w, 3 / 4 ≤ ‖w‖ → Φ_disk w = R_rad (radialDirection w) • w) ∧
      (∀ w, 0 < (1 - Real.smoothTransition (4 * ‖w‖ - 2)) * r₀ +
        Real.smoothTransition (4 * ‖w‖ - 2) * R_rad (radialDirection w)) := by
  let β₂ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 2)
  let Φ_disk : ℂ → ℂ := fun w =>
    if w = 0 then 0 else ((1 - β₂ ‖w‖) * r₀ + β₂ ‖w‖ * R_rad (radialDirection w)) • w
  have hΦ_inner : ∀ w : ℂ, ‖w‖ < 1 / 2 → Φ_disk w = r₀ • w := fun w hw => by
    by_cases h0 : w = 0
    · simp [Φ_disk, h0]
    · simp only [Φ_disk, h0, ↓reduceIte]
      have hβ : β₂ ‖w‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp [hβ]
  have hΦ_outer : ∀ w : ℂ, 3 / 4 ≤ ‖w‖ → Φ_disk w = R_rad (radialDirection w) • w := fun w hw => by
    have h0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    simp only [Φ_disk, h0, ↓reduceIte]
    have hβ : β₂ ‖w‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [hβ]
  have hΦ_rad_pos : ∀ w : ℂ, 0 < (1 - β₂ ‖w‖) * r₀ + β₂ ‖w‖ * R_rad (radialDirection w) := fun w => by
    have h1 := Real.smoothTransition.nonneg (4 * ‖w‖ - 2)
    have h2 := Real.smoothTransition.le_one (4 * ‖w‖ - 2)
    have h3 := hR_gt (radialDirection w)
    dsimp [β₂]; nlinarith
  have hΦ_ld : ∀ w : ℂ, LocalDiffeoAt Φ_disk w := fun w => by
    by_cases h0 : ‖w‖ < 1 / 2
    · have hlin : LocalDiffeoAt (fun z : ℂ => r₀ • z) w :=
        LocalDiffeoAt.lin
          { toFun := fun z => r₀ • z
            invFun := fun z => r₀⁻¹ • z
            map_add' := fun a b => smul_add r₀ a b
            map_smul' := fun c a => by simp [Complex.real_smul]; ring
            left_inv := fun a => by
              change r₀⁻¹ • (r₀ • a) = a
              rw [smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]
            right_inv := fun a => by
              change r₀ • (r₀⁻¹ • a) = a
              rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
            continuous_toFun := continuous_const_smul r₀
            continuous_invFun := continuous_const_smul r₀⁻¹ } w
      exact hlin.congrNear
        (Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h0) fun z hz =>
          hΦ_inner z hz)
    · have hne : w ≠ 0 := norm_pos_iff.mp (by linarith)
      set r := ‖w‖
      have hr : 0 < r := norm_pos_iff.mpr hne
      obtain ⟨s, hs⟩ := td_circleParam_surjective (radialDirection w)
      let P : ℝ × ℝ → ℂ := fun p => p.1 • (circleParam p.2).val
      have hP_val : P (r, s) = w := by dsimp [P]; rw [hs]; exact scale_radialDirection w
      have hP_ld : ∀ p : ℝ × ℝ, 0 < p.1 → LocalDiffeoAt P p := fun p hp => by
        have hcomp : P = fromPolar ∘ (fun q : ℝ × ℝ => (circleParam q.2, q.1)) := by
          funext q; simp [P, fromPolar]
        rw [hcomp]
        have h1 : LocalDiffeoAt (fun q : ℝ × ℝ => (circleParam q.2, q.1)) p :=
          (LocalDiffeoAt.lin (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) p).join
            (LocalDiffeoAt.prodMap (localDiffeoAt_circleParam p.2) (LocalDiffeoAt.id p.1))
        exact h1.join (inverseGerms_fromPolar (q := (circleParam p.2, p.1)) hp).localDiffeoAt
      let H : ℝ × ℝ → ℝ × ℝ := fun p =>
        (p.1 * ((1 - β₂ p.1) * r₀ + β₂ p.1 * R_rad (circleParam p.2)), p.2)
      have hH_eq : ∀ p : ℝ × ℝ, 0 < p.1 → Φ_disk (P p) = P (H p) := fun p hp => by
        have hne_p : P p ≠ 0 := smul_ne_zero hp.ne' (unitSphere.ne _)
        have hnorm_p : ‖P p‖ = p.1 := by
          change ‖p.1 • (circleParam p.2).val‖ = p.1
          rw [norm_smul, Real.norm_of_nonneg hp.le, unitSphere.unit, mul_one]
        have hrad_p : radialDirection (P p) = circleParam p.2 :=
          radialDirection_fromPolar (q := (circleParam p.2, p.1)) hp
        simp only [Φ_disk, hne_p, ↓reduceIte, hnorm_p, hrad_p, P, H, smul_smul, mul_comm]
      have hH_pos : 0 < (H (r, s)).1 := by
        have h1 := Real.smoothTransition.nonneg (4 * r - 2)
        have h2 := Real.smoothTransition.le_one (4 * r - 2)
        have h3 := hR_gt (circleParam s)
        exact mul_pos hr (by dsimp [β₂]; nlinarith)
      have hH_ld : LocalDiffeoAt H (r, s) := by
        have hβ_sm : SmoothAt β₂ r :=
          SmoothAt.of_contDiff (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
        have hRc_sm : SmoothAt (fun u : ℝ => R_rad (circleParam u)) s :=
          (smoothAt_circleParam s).thenComp (hR_sm _)
        have hβ1 : SmoothAt (fun p : ℝ × ℝ => β₂ p.1) (r, s) := (SmoothAt.fst (r, s)).thenComp hβ_sm
        have hR2 : SmoothAt (fun p : ℝ × ℝ => R_rad (circleParam p.2)) (r, s) := (SmoothAt.snd (r, s)).thenComp hRc_sm
        have hH_sm : SmoothAt H (r, s) :=
          ((SmoothAt.fst (r, s)).mul
            (((SmoothAt.const (r, s) (1 : ℝ)).sub hβ1).mul (SmoothAt.const (r, s) r₀) |>.add (hβ1.mul hR2))).mk
            (SmoothAt.snd (r, s))
        refine LocalDiffeoAt.of_iso hH_sm ?_
        have hβ_d : HasDerivAt β₂ (deriv β₂ r) r := (hβ_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hRc_d : HasDerivAt (fun u : ℝ => R_rad (circleParam u))
            (deriv (fun u : ℝ => R_rad (circleParam u)) s) s :=
          (hRc_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
        set a : ℝ := ((1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s)) +
          r * (deriv β₂ r * (R_rad (circleParam s) - r₀))
        set b : ℝ := r * β₂ r * deriv (fun u : ℝ => R_rad (circleParam u)) s
        have hβ_deriv_nn : 0 ≤ deriv β₂ r := by
          have h1 : HasDerivAt (fun x : ℝ => 4 * x - 2) 4 r := by
            simpa using ((hasDerivAt_id r).const_mul (4 : ℝ)).sub_const (2 : ℝ)
          have h2 : HasDerivAt β₂ (deriv Real.smoothTransition (4 * r - 2) * 4) r :=
            ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r h1
          rw [h2.deriv]
          exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)
        have ha_pos : 0 < a := by
          have h1 := Real.smoothTransition.nonneg (4 * r - 2)
          have h2 := Real.smoothTransition.le_one (4 * r - 2)
          have h3 := hR_gt (circleParam s)
          have hterm1 : 0 < (1 - β₂ r) * r₀ + β₂ r * R_rad (circleParam s) := by dsimp [β₂]; nlinarith
          have hterm2 : 0 ≤ r * (deriv β₂ r * (R_rad (circleParam s) - r₀)) :=
            mul_nonneg hr.le (mul_nonneg hβ_deriv_nn (by linarith))
          dsimp [a]; linarith
        have hH1_fd : HasFDerivAt (fun p : ℝ × ℝ =>
            p.1 * ((1 - β₂ p.1) * r₀ + β₂ p.1 * R_rad (circleParam p.2)))
            (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, s) := by
          have hfβ := hβ_d.hasFDerivAt.comp (r, s) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
          have hfR := hRc_d.hasFDerivAt.comp (r, s) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
          have hfac := (((hasFDerivAt_const (1 : ℝ) (r, s)).sub hfβ).mul_const r₀).add (hfβ.mul hfR)
          have htot := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.mul hfac
          refine htot.congr_fderiv ?_
          apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
          simp [a, b]; ring
        have hH_fd : HasFDerivAt H
            ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
              (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r, s) :=
          hH1_fd.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        rw [differential_eq_fderiv, hH_fd.fderiv]
        refine make_iso ⟨?_, ?_⟩
        · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
          have h1 : a * u₁ + b * v₁ = a * u₂ + b * v₂ := congrArg Prod.fst h
          have h2 : v₁ = v₂ := congrArg Prod.snd h
          subst h2
          have hu : a * u₁ = a * u₂ := by linarith
          exact Prod.ext (mul_left_cancel₀ ha_pos.ne' hu) rfl
        · rintro ⟨x, y⟩
          refine ⟨(a⁻¹ * (x - b * y), y), ?_⟩
          apply Prod.ext
          · change a * (a⁻¹ * (x - b * y)) + b * y = x
            field_simp [ha_pos.ne']; ring
          · rfl
      have hPH : LocalDiffeoAt (Φ_disk ∘ P) (r, s) :=
        (hH_ld.join (hP_ld (H (r, s)) hH_pos)).congrNear
          (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hr) fun p hp =>
            hH_eq p hp)
      rw [← hP_val]
      exact hPH.of_comp_localDiffeoAt (hP_ld (r, s) hr)
  have hΦ_inj : Injective Φ_disk := by
    intro w₁ w₂ heq
    by_cases h1 : w₁ = 0
    · subst h1
      by_contra h2
      have h2' : w₂ ≠ 0 := Ne.symm h2
      have hpos := hΦ_rad_pos w₂
      simp only [Φ_disk, ↓reduceIte, h2'] at heq
      exact h2' ((smul_eq_zero.mp heq.symm).resolve_left hpos.ne')
    · have h2 : w₂ ≠ 0 := by
        intro h0; subst h0
        have hpos := hΦ_rad_pos w₁
        simp only [Φ_disk, h1, ↓reduceIte] at heq
        exact h1 ((smul_eq_zero.mp heq).resolve_left hpos.ne')
      have hrad : radialDirection w₁ = radialDirection w₂ := by
        have h1' : radialDirection (Φ_disk w₁) = radialDirection w₁ := by
          simp only [Φ_disk, h1, ↓reduceIte]; exact radialDirection_smul (hΦ_rad_pos w₁) w₁
        have h2' : radialDirection (Φ_disk w₂) = radialDirection w₂ := by
          simp only [Φ_disk, h2, ↓reduceIte]; exact radialDirection_smul (hΦ_rad_pos w₂) w₂
        rw [← h1', ← h2', heq]
      set u := radialDirection w₁
      let g_u : ℝ → ℝ := fun r => r * ((1 - β₂ r) * r₀ + β₂ r * R_rad u)
      have hg_mono : StrictMonoOn g_u (Ioi (0 : ℝ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun r hr => ?_
        · exact (continuous_id.mul (((continuous_const.sub (Real.smoothTransition.continuous.comp
            ((continuous_const.mul continuous_id).sub continuous_const))).mul continuous_const).add
            ((Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)).mul
              continuous_const))).continuousOn
        · have hβ_d : HasDerivAt β₂ (deriv Real.smoothTransition (4 * r - 2) * 4) r :=
            ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp r
              (by simpa using ((hasDerivAt_id r).const_mul (4 : ℝ)).sub_const (2 : ℝ))
          have hfac := (((hasDerivAt_const r (1 : ℝ)).sub hβ_d).mul_const r₀).add (hβ_d.mul_const (R_rad u))
          have htot : HasDerivAt g_u _ r :=
            ((hasDerivAt_id r).mul hfac).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
          rw [htot.deriv]
          have h1 := Real.smoothTransition.nonneg (4 * r - 2)
          have h2 := Real.smoothTransition.le_one (4 * r - 2)
          have h3 := Real.smoothTransition.monotone.deriv_nonneg (x := 4 * r - 2)
          have h4 := hR_gt u
          have hr_pos : (0 : ℝ) < r := interior_subset hr
          have hterm1 : 0 < (1 - Real.smoothTransition (4 * r - 2)) * r₀ +
              Real.smoothTransition (4 * r - 2) * R_rad u := by nlinarith
          have hterm2 : 0 ≤ r * (deriv Real.smoothTransition (4 * r - 2) * 4 * (R_rad u - r₀)) :=
            mul_nonneg hr_pos.le (mul_nonneg (mul_nonneg h3 (by norm_num)) (by linarith))
          dsimp [β₂]; linarith
      have hg_eq : g_u ‖w₁‖ = g_u ‖w₂‖ := by
        have hn1 : ‖Φ_disk w₁‖ = g_u ‖w₁‖ := by
          simp only [Φ_disk, h1, ↓reduceIte, norm_smul, Real.norm_of_nonneg (hΦ_rad_pos w₁).le, g_u, u]
          ring
        have hn2 : ‖Φ_disk w₂‖ = g_u ‖w₂‖ := by
          simp only [Φ_disk, h2, ↓reduceIte, norm_smul, Real.norm_of_nonneg (hΦ_rad_pos w₂).le, g_u, u, hrad]
          ring
        rw [← hn1, ← hn2, heq]
      have hnorm : ‖w₁‖ = ‖w₂‖ :=
        hg_mono.injOn (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2) hg_eq
      have hrad' : radialDirection w₁ = radialDirection w₂ := hrad
      rw [← scale_radialDirection w₁, ← scale_radialDirection w₂, hnorm, hrad']
  exact ⟨Φ_disk, fun _ => rfl, hΦ_ld, hΦ_inj, hΦ_outer, hΦ_rad_pos⟩

/-- **Explicit `C^∞` Star-Shaped Planar Disk Builder (`tdStarShapedDisk_exists`)**:
Given a smooth closed curve `γ : unitCircle → ℂ` with:
- `∀ v, γ v ≠ 0` and `r₀ < ‖γ v‖` (for a uniform `r₀ > 0`),
- strictly positive star-shaped velocity `0 < tdCurveWindingDeriv γ s` for all `s : ℝ`,
- a basepoint `v₀ : unitCircle` with `radialDirection (γ v₀) = 1` and uniqueness
  `∀ v, radialDirection (γ v) = 1 → v = v₀`,
produces a `C^∞` diffeomorphism `d : ℂ → ℂ` on `closedUnitDisk` such that:
1. `DiffeoOn d closedUnitDisk`,
2. `∀ v : unitCircle, d v.val = γ v` (EXACT boundary parametrization!),
3. `∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v`
   (strictly inside the open star-shaped region!),
4. On `‖z‖ ∈ (3/4, 1]`, `d z = ‖z‖ • γ (radialDirection z)` (exact radial collar near `S¹`!). -/
theorem tdStarShapedDisk_exists
    (γ : unitCircle → ℂ) (hγ_sm : ∀ v, SmoothAt γ v)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hγ_rad : ∀ v, r₀ < ‖γ v‖)
    (hγ_star : ∀ s : ℝ, 0 < tdCurveWindingDeriv γ s)
    (v₀ : unitCircle) (hv₀ : radialDirection (γ v₀) = 1)
    (huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = v₀) :
    ∃ d : ℂ → ℂ,
      DiffeoOn d closedUnitDisk ∧
      (∀ v : unitCircle, d v.val = γ v) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∃ (c : ℝ) (v : unitCircle), 0 ≤ c ∧ c < 1 ∧ d z = c • γ v) ∧
      (∀ z : ℂ, 3 / 4 < ‖z‖ → ‖z‖ ≤ 1 → d z = ‖z‖ • γ (radialDirection z)) := by
  have hγ_ne : ∀ v, γ v ≠ 0 := fun v h0 => by
    have h := hγ_rad v; rw [h0, norm_zero] at h; linarith
  let θ : unitCircle → unitCircle := fun v => radialDirection (γ v)
  obtain ⟨Ψ, θ_inv, hΨ_shift, hΨ_cp, hΨ_sm_and_pos, hθ_left, hθ_right, hθ_inv_sm⟩ :=
    td_starShaped_angularLift γ hγ_sm hγ_ne hγ_star v₀ hv₀ huniq
  obtain ⟨Θ_disk, hΘ_ld, hΘ_inj, hΘ_norm, hΘ_outer⟩ :=
    td_starShaped_angularTwist θ Ψ hΨ_shift hΨ_cp hΨ_sm_and_pos
  let R_rad : unitCircle → ℝ := fun u => ‖γ (θ_inv u)‖
  have hR_gt : ∀ u, r₀ < R_rad u := fun u => hγ_rad (θ_inv u)
  have hR_sm : ∀ u, SmoothAt R_rad u := fun u =>
    ((hθ_inv_sm u).thenComp (hγ_sm _)).thenComp (td_norm_smoothAt (hγ_ne _))
  let β₂ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 2)
  obtain ⟨Φ_disk, hΦ_def, hΦ_ld, hΦ_inj, hΦ_outer, hΦ_rad_pos⟩ :=
    td_starShaped_radialStretch hr₀ R_rad hR_gt hR_sm
  let d : ℂ → ℂ := Φ_disk ∘ Θ_disk
  refine ⟨d, ⟨fun z _ => (hΘ_ld z).join (hΦ_ld (Θ_disk z)), (hΦ_inj.comp hΘ_inj).injOn⟩, ?_, ?_, ?_⟩
  · intro v
    have hv1 : ‖v.val‖ = 1 := v.unit
    change Φ_disk (Θ_disk v.val) = γ v
    rw [hΘ_outer v.val (by linarith), hv1, one_smul, radialDirection_at v]
    rw [hΦ_outer (θ v).val (by rw [(θ v).unit]; norm_num), radialDirection_at (θ v)]
    dsimp only [R_rad]
    rw [hθ_left v]
    exact scale_radialDirection (γ v)
  · intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases h0 : z = 0
    · subst h0
      have hΘ0 : Θ_disk 0 = 0 := by
        have h := hΘ_norm 0; rw [norm_zero, norm_eq_zero] at h; exact h
      exact ⟨0, v₀, le_refl 0, zero_lt_one, by simp [d, hΘ0, hΦ_def]⟩
    · set w := Θ_disk z
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hΘ_norm]; exact norm_pos_iff.mpr h0)
      have hw_norm : ‖w‖ = ‖z‖ := hΘ_norm z
      set u := radialDirection w
      set v := θ_inv u
      have hv_rad : radialDirection (γ v) = u := hθ_right u
      have hR_pos : 0 < ‖γ v‖ := norm_pos_iff.mpr (hγ_ne v)
      let c : ℝ := ‖z‖ * ((1 - β₂ ‖z‖) * r₀ + β₂ ‖z‖ * ‖γ v‖) / ‖γ v‖
      have hc0 : 0 ≤ c := by
        have hpos := hΦ_rad_pos w
        rw [hw_norm] at hpos
        exact div_nonneg (mul_nonneg (norm_nonneg z) (by simpa [β₂, R_rad, v, u] using hpos.le)) hR_pos.le
      have hc1 : c < 1 := by
        rw [div_lt_one hR_pos]
        have h1 := Real.smoothTransition.nonneg (4 * ‖z‖ - 2)
        have h2 := Real.smoothTransition.le_one (4 * ‖z‖ - 2)
        have h3 := hγ_rad v
        have hfac : (1 - β₂ ‖z‖) * r₀ + β₂ ‖z‖ * ‖γ v‖ ≤ ‖γ v‖ := by dsimp [β₂]; nlinarith
        nlinarith [norm_nonneg z]
      refine ⟨c, v, hc0, hc1, ?_⟩
      change Φ_disk w = c • γ v
      rw [hΦ_def w]; simp only [hw_ne, ↓reduceIte, hw_norm]
      have hγ_eq : γ v = ‖γ v‖ • u.val := by rw [← hv_rad]; exact (scale_radialDirection (γ v)).symm
      have hw_eq : w = ‖z‖ • u.val := by rw [← hw_norm]; exact (scale_radialDirection w).symm
      have hRu : R_rad (radialDirection w) = ‖γ v‖ := rfl
      rw [hRu]
      conv_rhs => rw [hγ_eq]
      conv_lhs => rw [hw_eq]
      rw [smul_smul, smul_smul]
      congr 1
      dsimp only [c, β₂]
      field_simp [hR_pos.ne']
  · intro z hz_gt _
    change Φ_disk (Θ_disk z) = ‖z‖ • γ (radialDirection z)
    rw [hΘ_outer z (by linarith)]
    set u := θ (radialDirection z)
    have hu_norm : ‖‖z‖ • u.val‖ = ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg z), u.unit, mul_one]
    have hu_rad : radialDirection (‖z‖ • u.val) = u := by
      rw [radialDirection_smul (by linarith), radialDirection_at u]
    rw [hΦ_outer (‖z‖ • u.val) (by linarith), hu_rad, smul_smul, mul_comm, ← smul_smul]
    congr 1
    dsimp only [R_rad, u]
    rw [hθ_left (radialDirection z)]
    exact scale_radialDirection (γ (radialDirection z))

end StarShapedPlanarDisk

#print axioms tdSmoothAbs_deriv_abs_le_one
#print axioms tdNeck_starShaped_pos
#print axioms tdNeck_theta_deriv_normalPlane
#print axioms tdStarShapedDisk_exists

end Poincare4DModern.Core
