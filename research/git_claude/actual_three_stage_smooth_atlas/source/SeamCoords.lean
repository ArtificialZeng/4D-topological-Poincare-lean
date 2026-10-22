import SeamFormula

/-!
# Corrected seam: the seam-chart coordinates

**Parent coordinates (`parentCoord`).**
- They are `C^∞` (`contDiff_parentCoord`).
- Their derivative is invertible wherever the normal radius `normalRadius + Im x` is positive, the arc
  parameter lies in `[1/2, 1]` and `|Re ζ| < 1/16` (`fderiv_parentCoord_isInvertible`).
  - The directional derivatives along `(1, 0)` and `(0, 1)` have first components `−2·∂ₜgamma` and
    `∂ᵤgamma`, so the proved Jacobian of `gamma` controls them.
  - The directional derivatives along `(i, 0)` and `(0, i)` are the radial and angular vectors
    `(0, e^{iφ})` and `(0, ρ·i·e^{iφ})`.
- On the parent half they are injective (`parentCoord_injOn`). This comes from the injectivity of the
  ORIGINAL attaching map (`isClosedEmbedding_explicitAttachMap`) through the proved outside-arc formula. No
  injectivity of `gamma` alone is assumed.

**`ift_package`.** Mathlib's inverse function theorem gives two facts:
- open images of open subsets;
- a smooth inverse on the image, equal to the local inverse near each point.

**Child coordinates (`childCoord`).**
- They are `C^∞`.
- They have the explicit inverse `childInv`, built from `arg` (that is, `Im log`) on the slit plane. It is
  smooth on `childDom`, a left inverse on the chart source and a right inverse on `childDom`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open BoundaryPeriodicOutside (gamma)

/-- `θ ↦ exp(iθ)` as a complex number. -/
def expI (θ : ℝ) : ℂ := (Circle.exp θ : ℂ)

theorem hasDerivAt_expI (θ : ℝ) : HasDerivAt expI (Complex.I * expI θ) θ := by
  have := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp
  unfold expI
  simp only [Circle.coe_exp]
  convert this using 1
  · funext x; simp [id]
  · simp only [id, Complex.ofReal_one, one_mul]; ring

theorem contDiff_expI : ContDiff ℝ ∞ expI := by
  unfold expI
  simp only [Circle.coe_exp]
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

theorem expI_ne_zero (θ : ℝ) : expI θ ≠ 0 := by
  unfold expI; exact Circle.coe_ne_zero _

/-- The arc-transverse parameters `(2 − 2 Re x, Re ζ)` of a seam-chart point. -/
theorem contDiff_arcParams : ContDiff ℝ ∞ (fun q : ℂ × ℂ => ((2 - 2 * q.1.re, q.2.re) : ℝ × ℝ)) :=
  ((contDiff_const (c := (2 : ℝ))).sub ((contDiff_const (c := (2 : ℝ))).mul
    (Complex.reCLM.contDiff.comp contDiff_fst))).prodMk (Complex.reCLM.contDiff.comp contDiff_snd)

theorem contDiff_re_fst : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
theorem contDiff_im_fst : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
theorem contDiff_re_snd : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
theorem contDiff_im_snd : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.2.im) := Complex.imCLM.contDiff.comp contDiff_snd

theorem contDiff_parent1 {n : ℕ} (k : Fin n) : ContDiff ℝ ∞ (fun q : ℂ × ℂ =>
    FiniteKinkGeneratorTubes.blockCenter k + gamma (2 - 2 * q.1.re) q.2.re) := by
  have hg : ContDiff ℝ ∞ (fun q : ℂ × ℂ => gamma (2 - 2 * q.1.re) q.2.re) :=
    BoundaryPeriodicOutside.contDiff_gamma.comp contDiff_arcParams
  exact contDiff_const.add hg

theorem contDiff_parentAngle (negative : Bool) : ContDiff ℝ ∞ (fun q : ℂ × ℂ =>
    BoundaryPeriodicFamily.normalAngle negative (2 - 2 * q.1.re) q.2.re q.2.im) := by
  unfold BoundaryPeriodicFamily.normalAngle BoundaryPeriodicOutside.smoothstep
  have h1 := contDiff_re_fst
  have h2 := contDiff_re_snd
  have h3 := contDiff_im_snd
  fun_prop

theorem contDiff_parent2 {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : ContDiff ℝ ∞ (fun q : ℂ × ℂ =>
    (normalRadius + q.1.im) • expI (BoundaryPeriodicFamily.normalAngle (sign k) (2 - 2 * q.1.re) q.2.re q.2.im)) :=
  (contDiff_const.add contDiff_im_fst).smul (contDiff_expI.comp (contDiff_parentAngle (sign k)))

theorem contDiff_parentCoord {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : ContDiff ℝ ∞ (parentCoord sign k) :=
  (contDiff_parent1 k).prodMk (contDiff_parent2 sign k)

theorem normalAngle_add_v (negative : Bool) (t u v s : ℝ) :
    BoundaryPeriodicFamily.normalAngle negative t u (v + s) = BoundaryPeriodicFamily.normalAngle negative t u v + s := by
  unfold BoundaryPeriodicFamily.normalAngle; ring

/-- **The seam-chart parent coordinates are a local diffeomorphism** wherever the normal radius is positive,
on the outside arc and the attaching strip. -/
theorem fderiv_parentCoord_isInvertible {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {q : ℂ × ℂ}
    (hre : q.1.re ∈ Icc (1 / 2 : ℝ) 1) (hu : |q.2.re| < 1 / 16) (hρ : 0 < normalRadius + q.1.im) :
    (fderiv ℝ (parentCoord sign k) q).IsInvertible := by
  set L := fderiv ℝ (parentCoord sign k) q with hLdef
  have hF : HasFDerivAt (parentCoord sign k) L q :=
    ((contDiff_parentCoord sign k).differentiable (by simp) q).hasFDerivAt
  have hdir : ∀ e : ℂ × ℂ, HasDerivAt (fun s : ℝ => parentCoord sign k (q + s • e)) (L e) 0 := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => q + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
    exact hF.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  set t := 2 - 2 * q.1.re with ht
  set u := q.2.re
  set φ0 := BoundaryPeriodicFamily.normalAngle (sign k) t u q.2.im
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hre.2], by linarith [hre.1]⟩
  -- (1, 0): first component
  have e1 : (L ((1 : ℂ), (0 : ℂ))).1 = (-2 : ℝ) • gT t u := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt (0 : ℝ) (hdir ((1 : ℂ), (0 : ℂ)))
    have hin : HasDerivAt (fun s : ℝ => 2 - 2 * (q.1.re + s)) (-2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_add q.1.re).const_mul 2 |>.const_sub 2
      convert this using 1 <;> [rfl; ring]
    have hg := (hasDerivAt_gamma_t (2 - 2 * (q.1.re + 0)) u).scomp (0 : ℝ) hin
    have h2 := hg.const_add (FiniteKinkGeneratorTubes.blockCenter k)
    have hfun : (Prod.fst ∘ fun s : ℝ => parentCoord sign k (q + s • ((1 : ℂ), (0 : ℂ)))) =
        fun s => FiniteKinkGeneratorTubes.blockCenter k + ((fun s => gamma s u) ∘ fun s => 2 - 2 * (q.1.re + s)) s := by
      funext s
      simp only [Function.comp, parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      rfl
    rw [hfun] at h
    refine h.unique ?_
    convert h2 using 1
    simp [ht]
  -- (0, 1): first component
  have e3 : (L ((0 : ℂ), (1 : ℂ))).1 = gU t u := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ)).comp_hasDerivAt (0 : ℝ) (hdir ((0 : ℂ), (1 : ℂ)))
    have hin : HasDerivAt (fun s : ℝ => u + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add u
    have hg := (hasDerivAt_gamma_u t (u + 0)).scomp (0 : ℝ) hin
    have h2 := hg.const_add (FiniteKinkGeneratorTubes.blockCenter k)
    have hfun : (Prod.fst ∘ fun s : ℝ => parentCoord sign k (q + s • ((0 : ℂ), (1 : ℂ)))) =
        fun s => FiniteKinkGeneratorTubes.blockCenter k + ((fun v => gamma t v) ∘ fun s => u + s) s := by
      funext s
      simp only [Function.comp, parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      rfl
    rw [hfun] at h
    refine h.unique ?_
    convert h2 using 1
    simp
  -- (I, 0): full vector
  have e2 : L (Complex.I, (0 : ℂ)) = (0, expI φ0) := by
    refine (hdir (Complex.I, (0 : ℂ))).unique ?_
    have h2 : HasDerivAt (fun s : ℝ => (normalRadius + (q.1.im + s)) • expI φ0) ((1 : ℝ) • expI φ0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add q.1.im).const_add normalRadius).smul_const (expI φ0)
    have h1 : HasDerivAt (fun _ : ℝ => FiniteKinkGeneratorTubes.blockCenter k + gamma t u) (0 : ℂ) 0 :=
      hasDerivAt_const _ _
    have hfun : (fun s : ℝ => parentCoord sign k (q + s • (Complex.I, (0 : ℂ)))) =
        fun s => (FiniteKinkGeneratorTubes.blockCenter k + gamma t u, (normalRadius + (q.1.im + s)) • expI φ0) := by
      funext s
      simp only [parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      rfl
    rw [hfun]
    convert h1.prodMk h2 using 1
    simp
  -- (0, I): full vector
  have e4 : L ((0 : ℂ), Complex.I) = (0, (normalRadius + q.1.im) • (Complex.I * expI φ0)) := by
    refine (hdir ((0 : ℂ), Complex.I)).unique ?_
    have hang : HasDerivAt (fun s : ℝ => expI (φ0 + s)) (Complex.I * expI (φ0 + 0)) 0 :=
      (hasDerivAt_expI (φ0 + 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add φ0) |>.congr_deriv (by simp)
    have h2 := hang.const_smul (normalRadius + q.1.im)
    have h1 : HasDerivAt (fun _ : ℝ => FiniteKinkGeneratorTubes.blockCenter k + gamma t u) (0 : ℂ) 0 :=
      hasDerivAt_const _ _
    have hfun : (fun s : ℝ => parentCoord sign k (q + s • ((0 : ℂ), Complex.I))) =
        fun s => (FiniteKinkGeneratorTubes.blockCenter k + gamma t u, (normalRadius + q.1.im) • expI (φ0 + s)) := by
      funext s
      simp only [parentCoord, Prod.fst_add, Prod.snd_add, Prod.smul_mk, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
      rw [normalAngle_add_v]
      rfl
    rw [hfun]
    convert h1.prodMk h2 using 1
    simp
  have hdet := det_pos htI hu
  have hinj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨z1, z2⟩ hz
    have hdec : ((z1, z2) : ℂ × ℂ) = z1.re • ((1 : ℂ), (0 : ℂ)) + z1.im • (Complex.I, (0 : ℂ)) +
        z2.re • ((0 : ℂ), (1 : ℂ)) + z2.im • ((0 : ℂ), Complex.I) := by
      ext <;> simp
    rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e2, e4] at hz
    have hz1 := congrArg Prod.fst hz
    have hz2 := congrArg Prod.snd hz
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero,
      smul_zero, add_zero, e1, e3] at hz1 hz2
    have hr := congrArg Complex.re hz1
    have hi := congrArg Complex.im hz1
    simp only [gT, gU, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
      smul_eq_mul] at hr hi
    have ha : z1.re * (dXt t u * dYu t u - dYt t u * dXu t u) = 0 := by
      linear_combination (-1 / 2 : ℝ) * ((dYu t u) * hr - (dXu t u) * hi)
    have hb : z2.re * (dXt t u * dYu t u - dYt t u * dXu t u) = 0 := by
      linear_combination (dXt t u) * hi - (dYt t u) * hr
    have ha0 := (mul_eq_zero.mp ha).resolve_right hdet.ne'
    have hb0 := (mul_eq_zero.mp hb).resolve_right hdet.ne'
    rw [ha0, hb0, zero_smul, zero_smul, zero_add, add_zero] at hz2
    have hE := expI_ne_zero φ0
    have hz3 : ((z1.im : ℂ) + (z2.im * (normalRadius + q.1.im) : ℝ) * Complex.I) * expI φ0 = 0 := by
      rw [← hz2]
      simp only [Complex.real_smul]
      push_cast
      ring
    have hz4 := (mul_eq_zero.mp hz3).resolve_right hE
    have hre0 := congrArg Complex.re hz4
    have him0 := congrArg Complex.im hz4
    simp at hre0 him0
    have hρ' : (8 : ℝ)⁻¹ + q.1.im ≠ 0 := by
      have := hρ; norm_num [normalRadius] at this; linarith
    have hi0 : z2.im = 0 := by
      rcases him0 with h | h
      · exact h
      · exact absurd h hρ'
    simp only [Prod.mk_eq_zero]
    refine ⟨Complex.ext ha0 hre0, Complex.ext hb0 hi0⟩
  exact ⟨(LinearEquiv.ofInjectiveEndo (L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hinj).toContinuousLinearEquiv, by ext x <;> rfl⟩

/-- **Inverse function theorem, packaged.** A smooth self-map of `ℂ × ℂ` with invertible derivative on an open
set maps open subsets to open sets, and if it is injective there it has a smooth inverse on the image. -/
theorem ift_package {f : ℂ × ℂ → ℂ × ℂ} (hf : ContDiff ℝ ∞ f) {U : Set (ℂ × ℂ)}
    (hinv : ∀ a ∈ U, (fderiv ℝ f a).IsInvertible) :
    (∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) ∧
    (InjOn f U → IsOpen U → ∃ Q : ℂ × ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ Q (f '' U) ∧ ∀ q ∈ U, Q (f q) = q) := by
  have hstrict : ∀ a ∈ U, ∃ e : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ), HasStrictFDerivAt f (e : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) a ∧
      HasFDerivAt f (e : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) a := by
    intro a ha
    obtain ⟨e, he⟩ := hinv a ha
    have hd : HasFDerivAt f (fderiv ℝ f a) a := (hf.differentiable (by simp) a).hasFDerivAt
    rw [← he] at hd
    exact ⟨e, hf.contDiffAt.hasStrictFDerivAt' hd (by simp), hd⟩
  refine ⟨fun V hVU hV => ?_, fun hinj hU => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, hs, -⟩ := hstrict a (hVU ha)
    rw [← hs.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hV.mem_nhds ha)
  · refine ⟨Function.invFunOn f U, ?_, fun q hq => hinj.leftInvOn_invFunOn hq⟩
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨e, hs, hd⟩ := hstrict a ha
    have hg : ContDiffAt ℝ ∞ (hs.localInverse f e a) (f a) :=
      ContDiffAt.to_localInverse (hf.contDiffAt) hd (by simp)
    have hev : Function.invFunOn f U =ᶠ[𝓝 (f a)] hs.localInverse f e a := by
      have hU' : ∀ᶠ y in 𝓝 (f a), hs.localInverse f e a y ∈ U := by
        have := hs.localInverse_continuousAt
        rw [ContinuousAt, hs.localInverse_apply_image] at this
        exact this (hU.mem_nhds ha)
      filter_upwards [hs.eventually_right_inverse, hU'] with y hy hyU
      conv_lhs => rw [← hy]
      exact hinj.leftInvOn_invFunOn hyU
    exact (hg.congr_of_eventuallyEq hev).contDiffWithinAt

theorem norm_expI (θ : ℝ) : ‖expI θ‖ = 1 := by unfold expI; exact Circle.norm_coe _

theorem loopCircle_coe_inj {a b : ℝ} (ha : a ∈ Ioo (1 / 2 : ℝ) 1) (hb : b ∈ Ioo (1 / 2 : ℝ) 1)
    (h : (a : DifferentialGeometry.Topology.loopCircle) = (b : DifferentialGeometry.Topology.loopCircle)) : a = b :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    ⟨by linarith [ha.1], by linarith [ha.2]⟩ ⟨by linarith [hb.1], by linarith [hb.2]⟩).mp h

/-- **Injectivity of the parent half**, from the injectivity of the ORIGINAL attaching map and the proved
outside-arc formula. -/
theorem parentCoord_injOn {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {ε : ℝ} (hε : ε ≤ normalRadius) :
    InjOn (parentCoord sign k) (seamSrc (ExplicitFiniteGeneratorTubes.radius sign k) ε ∩ {q | q.1.im ≤ 0}) := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  set δ := ExplicitFiniteGeneratorTubes.radius sign k with hδdef
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  rintro q ⟨⟨hq1, hq2, hq3, hq4⟩, -⟩ q' ⟨⟨hq1', hq2', hq3', hq4'⟩, -⟩ he
  have hρ : 0 < normalRadius + q.1.im := by have := (abs_lt.mp hq3).1; linarith
  have hρ' : 0 < normalRadius + q'.1.im := by have := (abs_lt.mp hq3').1; linarith
  have h2 := congrArg Prod.snd he
  have h1 := congrArg Prod.fst he
  simp only [parentCoord] at h1 h2
  change (normalRadius + q.1.im) • expI _ = (normalRadius + q'.1.im) • expI _ at h2
  have hn := congrArg norm h2
  rw [norm_smul, norm_smul, norm_expI, norm_expI, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le] at hn
  have him : q.1.im = q'.1.im := by linarith
  rw [him] at h2
  have hE := smul_right_injective ℂ hρ'.ne' h2
  -- read both points through the original attaching map
  let nn : closedBall (0 : ℂ) normalRadius := ⟨(normalRadius / δ) • q.2, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc normalRadius / δ * ‖q.2‖ ≤ normalRadius / δ * δ := by gcongr
      _ = normalRadius := div_mul_cancel₀ _ hδ.ne'⟩
  let nn' : closedBall (0 : ℂ) normalRadius := ⟨(normalRadius / δ) • q'.2, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc normalRadius / δ * ‖q'.2‖ ≤ normalRadius / δ * δ := by gcongr
      _ = normalRadius := div_mul_cancel₀ _ hδ.ne'⟩
  have hback : ∀ ζ : ℂ, (δ / normalRadius) • ((normalRadius / δ) • ζ) = ζ := by
    intro ζ; rw [smul_smul, div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]
  obtain ⟨o, ho, hco⟩ := outsideArcFormula_holds n sign (fun _ => 0) k q.1.re ⟨hq1.le, hq2.le⟩ nn
  obtain ⟨o', ho', hco'⟩ := outsideArcFormula_holds n sign (fun _ => 0) k q'.1.re ⟨hq1'.le, hq2'.le⟩ nn'
  change _ = parentCoord sign k ((q.1.re : ℂ), (δ / normalRadius) • ((normalRadius / δ) • q.2)) at hco
  change _ = parentCoord sign k ((q'.1.re : ℂ), (δ / normalRadius) • ((normalRadius / δ) • q'.2)) at hco'
  rw [hback] at hco hco'
  have hoo : o = o' := by
    have hc : ((o.1 : ℂ), (o.2 : ℂ)) = ((o'.1 : ℂ), (o'.2 : ℂ)) := by
      rw [hco, hco']
      simp only [parentCoord, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      refine Prod.ext h1 ?_
      change normalRadius • expI _ = normalRadius • expI _
      rw [hE]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hc)) (Subtype.ext (congrArg Prod.snd hc))
  have hinj := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap sign (fun _ => 0) k).injective
    (ho.trans ((congrArg (FiniteKinkPlumbing.outsideInclusion sign) hoo).trans ho'.symm))
  have hz := congrArg Prod.fst hinj
  have hnn := congrArg (fun a => ((a.2 : closedBall (0 : ℂ) normalRadius) : ℂ)) hinj
  simp only at hnn
  have hre : q.1.re = q'.1.re :=
    loopCircle_coe_inj ⟨hq1, hq2⟩ ⟨hq1', hq2'⟩ ((FiniteOuterCoordinates.circleCoordinate 0).symm.injective hz)
  have hζ : q.2 = q'.2 := by
    have := congrArg (fun ζ : ℂ => (δ / normalRadius) • ζ) hnn
    simp only [nn, nn', hback] at this
    exact this
  exact Prod.ext (Complex.ext hre him) hζ

/-! ### The child half -/

theorem eArg_eq (τ : ℝ) : eArg τ = Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
  unfold eArg; rw [Circle.coe_exp]

theorem eArg_zpow (τ : ℝ) (m : ℤ) : eArg τ ^ m = expI ((m : ℝ) * (2 * Real.pi * τ)) := by
  unfold eArg expI
  rw [← Circle.coe_zpow, ← Circle.exp_zsmul, zsmul_eq_mul]

theorem eArg_ne_zero (τ : ℝ) : eArg τ ≠ 0 := by unfold eArg; exact Circle.coe_ne_zero _

theorem norm_eArg (τ : ℝ) : ‖eArg τ‖ = 1 := by unfold eArg; exact Circle.norm_coe _

theorem contDiff_eArg : ContDiff ℝ ∞ eArg := by
  have : eArg = fun τ => expI (2 * Real.pi * τ) := rfl
  rw [this]
  exact contDiff_expI.comp (contDiff_const.mul contDiff_id)

theorem contDiff_eArg_zpow (m : ℤ) : ContDiff ℝ ∞ (fun τ => eArg τ ^ m) := by
  simp only [eArg_zpow]
  exact contDiff_expI.comp (contDiff_const.mul (contDiff_const.mul contDiff_id))

theorem contDiff_childCoord (nC : ℕ) (m : ℤ) (δ : ℝ) : ContDiff ℝ ∞ (childCoord nC m δ) := by
  unfold childCoord
  refine ((contDiff_const.sub contDiff_im_fst).smul (contDiff_eArg.comp contDiff_re_fst)).prodMk ?_
  exact ((contDiff_eArg_zpow m).comp contDiff_re_fst).mul (contDiff_snd.const_smul (normalRadius / δ))

/-- The explicit inverse of the child coordinates. -/
def childInv (nC : ℕ) (m : ℤ) (δ : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (((1 + Complex.arg y.1 / (2 * Real.pi) : ℝ) : ℂ) + ((FiniteKinkPorts.outerRadius nC - ‖y.1‖ : ℝ) : ℂ) * Complex.I,
    (δ / normalRadius) • (eArg (1 + Complex.arg y.1 / (2 * Real.pi)) ^ (-m) * y.2))

/-- The domain of the child inverse. -/
def childDom : Set (ℂ × ℂ) := {y | y.1 ∈ Complex.slitPlane}

theorem isOpen_childDom : IsOpen childDom := Complex.isOpen_slitPlane.preimage continuous_fst

theorem contDiffOn_childInv (nC : ℕ) (m : ℤ) (δ : ℝ) : ContDiffOn ℝ ∞ (childInv nC m δ) childDom := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hb0 : y.1 ≠ 0 := Complex.slitPlane_ne_zero hy
  have harg : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => Complex.arg y.1) y := by
    have hlog : ContDiffAt ℝ ∞ Complex.log y.1 := (Complex.contDiffAt_log hy).restrict_scalars ℝ
    have : (fun y : ℂ × ℂ => Complex.arg y.1) = fun y => (Complex.log y.1).im := by
      funext y; rw [Complex.log_im]
    rw [this]
    exact Complex.imCLM.contDiff.contDiffAt.comp y (hlog.comp y contDiffAt_fst)
  have hθ : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => 1 + Complex.arg y.1 / (2 * Real.pi)) y :=
    contDiffAt_const.add (harg.div_const _)
  have hnorm : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => ‖y.1‖) y := (contDiffAt_norm ℝ hb0).comp y contDiffAt_fst
  unfold childInv
  refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hθ).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_const.sub hnorm)).mul contDiffAt_const)).prodMk ?_
  exact (((contDiff_eArg_zpow (-m)).contDiffAt.comp y hθ).mul contDiffAt_snd).const_smul (δ / normalRadius)

theorem arg_eArg {τ : ℝ} (hτ : τ ∈ Ioo (1 / 2 : ℝ) 1) : Complex.arg (eArg τ) = 2 * Real.pi * τ - 2 * Real.pi := by
  rw [eArg_eq, Complex.arg_exp_mul_I, toIocMod_eq_iff]
  have hπ := Real.pi_pos
  refine ⟨⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩, 1, by ring⟩

theorem childInv_childCoord (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) {q : ℂ × ℂ} (hre : q.1.re ∈ Ioo (1 / 2 : ℝ) 1)
    (hR : q.1.im < FiniteKinkPorts.outerRadius nC) : childInv nC m δ (childCoord nC m δ q) = q := by
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hpos : 0 < FiniteKinkPorts.outerRadius nC - q.1.im := by linarith
  have hb : (childCoord nC m δ q).1 = ((FiniteKinkPorts.outerRadius nC - q.1.im : ℝ) : ℂ) * eArg q.1.re := by
    simp [childCoord, Complex.real_smul]
  have harg : Complex.arg (childCoord nC m δ q).1 = 2 * Real.pi * q.1.re - 2 * Real.pi := by
    rw [hb, Complex.arg_real_mul _ hpos, arg_eArg hre]
  have hnorm : ‖(childCoord nC m δ q).1‖ = FiniteKinkPorts.outerRadius nC - q.1.im := by
    rw [hb, norm_mul, norm_eArg, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_one]
  have hτ : 1 + Complex.arg (childCoord nC m δ q).1 / (2 * Real.pi) = q.1.re := by
    rw [harg]; field_simp; ring
  unfold childInv
  rw [hτ, hnorm]
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;> simp
  · simp only [childCoord]
    rw [← mul_assoc, ← zpow_add₀ (eArg_ne_zero _), neg_add_cancel, zpow_zero, one_mul, smul_smul,
      div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]

theorem childCoord_childInv (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) {y : ℂ × ℂ} (hy : y ∈ childDom) :
    childCoord nC m δ (childInv nC m δ y) = y := by
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hb0 : y.1 ≠ 0 := Complex.slitPlane_ne_zero hy
  have he : eArg (1 + Complex.arg y.1 / (2 * Real.pi)) = Complex.exp ((Complex.arg y.1 : ℂ) * Complex.I) := by
    rw [eArg_eq]
    have hπ := Real.pi_pos
    have : (2 * Real.pi * (1 + Complex.arg y.1 / (2 * Real.pi)) : ℝ) = Complex.arg y.1 + 2 * Real.pi := by
      field_simp; ring
    rw [this]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold childCoord childInv
  refine Prod.ext ?_ ?_
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add, zero_mul]
    rw [he, Complex.real_smul]
    have : (FiniteKinkPorts.outerRadius nC - (FiniteKinkPorts.outerRadius nC - ‖y.1‖) : ℝ) = ‖y.1‖ := by ring
    rw [this]
    exact Complex.norm_mul_exp_arg_mul_I y.1
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_mul, mul_one, sub_self]
    rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul, ← mul_assoc, ← zpow_add₀ (eArg_ne_zero _),
      add_neg_cancel, zpow_zero, one_mul]

end Poincare4D.ThreeStageSmoothAtlas
