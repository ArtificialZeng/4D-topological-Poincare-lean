import CreaseRankTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3SmoothCreaseRank
open Set Function
open scoped ContDiff
open ActualIncomingJointCollar (phase phase_smooth)
open ActualThirdCoreTrack (phase_derivative_general)

/-- Derivative of a real radius with an arbitrary differentiable phase. -/
theorem radialPhase_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {y : E} (ha : DifferentiableAt ℝ a y)
    (hb : DifferentiableAt ℝ b y) (v : E) :
    fderiv ℝ (fun x => a x • (Circle.exp (b x) : ℂ)) y v =
      (Circle.exp (b y) : ℂ) *
        ((fderiv ℝ a y v : ℂ) + (a y : ℂ) * (fderiv ℝ b y v : ℂ) * Complex.I) := by
  have hp : DifferentiableAt ℝ (fun x => phase (b x)) y :=
    phase_smooth.differentiable (by simp) |>.differentiableAt.comp y hb
  change fderiv ℝ (fun x => a x • phase (b x)) y v =
    phase (b y) * ((fderiv ℝ a y v : ℂ) + (a y : ℂ) * (fderiv ℝ b y v : ℂ) * Complex.I)
  have hd : fderiv ℝ (fun x => a x • phase (b x)) y = _ :=
    (ha.hasFDerivAt.smul hp.hasFDerivAt).fderiv
  rw [hd]
  have he := phase_derivative_general hb v
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, he, Complex.real_smul]
  change (a y : ℂ) * (phase (b y) * ((fderiv ℝ b y v : ℂ) * Complex.I)) +
    (fderiv ℝ a y v : ℂ) * phase (b y) = _
  ring

/-- The same literal map is differentiable for any differentiable scalar B. -/
theorem creaseMap_differentiableAt {B : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hB : DifferentiableAt ℝ B y) : DifferentiableAt ℝ (creaseMap B) y := by
  have hphase : DifferentiableAt ℝ
      (fun x : ℝ × ℝ => phase (3 * Real.pi / 2 + x.2 - B x)) y :=
    phase_smooth.differentiable (by simp) |>.differentiableAt.comp y
      ((differentiableAt_const _).add differentiableAt_snd |>.sub hB)
  exact (differentiableAt_fst.smul hphase).prodMk
    ((differentiableAt_fst.add
      (((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_fst)).mul hB)).smul hphase)

/-- Explicit derivative in both output coordinates; no bound on DB occurs. -/
theorem creaseMap_derivative {B : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hB : DifferentiableAt ℝ B y) (v : ℝ × ℝ) :
    fderiv ℝ (creaseMap B) y v =
      let u : ℂ := Circle.exp (3 * Real.pi / 2 + y.2 - B y)
      let η := fderiv ℝ B y v
      (u * ((v.1 : ℂ) + (y.1 : ℂ) * ((v.2 - η : ℝ) : ℂ) * Complex.I),
       u * ((((1 - 8 * B y) * v.1 + (2 - 8 * y.1) * η : ℝ) : ℂ) +
         ((y.1 + (2 - 8 * y.1) * B y : ℝ) : ℂ) * ((v.2 - η : ℝ) : ℂ) * Complex.I)) := by
  have ha : DifferentiableAt ℝ (fun x : ℝ × ℝ => x.1) y := differentiableAt_fst
  have hb : DifferentiableAt ℝ (fun x : ℝ × ℝ => 3 * Real.pi / 2 + x.2 - B x) y :=
    ((differentiableAt_const _).add differentiableAt_snd).sub hB
  have hc : DifferentiableAt ℝ (fun x : ℝ × ℝ => x.1 + (2 - 8*x.1)*B x) y :=
    ha.add (((differentiableAt_const _).sub ((differentiableAt_const _).mul ha)).mul hB)
  have hp : DifferentiableAt ℝ
      (fun x : ℝ × ℝ => (Circle.exp (3 * Real.pi / 2 + x.2 - B x) : ℂ)) y :=
    phase_smooth.differentiable (by simp) |>.differentiableAt.comp y hb
  have hdphase : fderiv ℝ (fun x : ℝ × ℝ => 3 * Real.pi / 2 + x.2 - B x) y v =
      v.2 - fderiv ℝ B y v := by
    have hd : fderiv ℝ (fun x : ℝ × ℝ => 3 * Real.pi / 2 + x.2 - B x) y = _ :=
      (((hasFDerivAt_const (3 * Real.pi / 2) y).add hasFDerivAt_snd).sub hB.hasFDerivAt).fderiv
    rw [hd]
    simp
  have hdradius : fderiv ℝ (fun x : ℝ × ℝ => x.1 + (2 - 8*x.1)*B x) y v =
      (1 - 8*B y)*v.1+(2 - 8*y.1)*fderiv ℝ B y v := by
    have hd : fderiv ℝ (fun x : ℝ × ℝ => x.1 + (2 - 8*x.1)*B x) y = _ :=
      (hasFDerivAt_fst.add (((hasFDerivAt_const (2 : ℝ) y).sub
        ((hasFDerivAt_const (8 : ℝ) y).mul hasFDerivAt_fst)).mul hB.hasFDerivAt)).fderiv
    rw [hd]
    simp
    ring
  have hd : fderiv ℝ (creaseMap B) y =
      (fderiv ℝ (fun x => x.1 • (Circle.exp (3 * Real.pi / 2 + x.2 - B x) : ℂ)) y).prod
        (fderiv ℝ (fun x => (x.1+(2-8*x.1)*B x) •
          (Circle.exp (3 * Real.pi / 2 + x.2 - B x) : ℂ)) y) :=
    (ha.smul hp).fderiv_prodMk (hc.smul hp)
  rw [hd]
  apply Prod.ext
  · change fderiv ℝ (fun x => x.1 • (Circle.exp (3 * Real.pi / 2 + x.2 - B x) : ℂ)) y v = _
    rw [radialPhase_derivative ha hb, hdphase]
    simp [fderiv_fst]
  · change fderiv ℝ (fun x => (x.1+(2-8*x.1)*B x) •
        (Circle.exp (3 * Real.pi / 2 + x.2 - B x) : ℂ)) y v = _
    rw [radialPhase_derivative hc hb, hdphase, hdradius]

/-- Real and imaginary parts successively remove both source tangent coordinates. -/
theorem creaseMap_kernel {B : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (ha : y.1 ≠ 0) (hk : 2 - 8*y.1 ≠ 0)
    (hB : DifferentiableAt ℝ B y) (v : ℝ × ℝ)
    (hv : fderiv ℝ (creaseMap B) y v = 0) : v = 0 := by
  rw [creaseMap_derivative hB v] at hv
  let u : ℂ := Circle.exp (3*Real.pi/2+y.2-B y)
  let η := fderiv ℝ B y v
  have hu : u ≠ 0 := Circle.coe_ne_zero _
  have h1 : u * ((v.1 : ℂ)+(y.1 : ℂ)*((v.2-η : ℝ) : ℂ)*Complex.I) = 0 :=
    congrArg Prod.fst hv
  have h2 : u * ((((1-8*B y)*v.1+(2-8*y.1)*η : ℝ) : ℂ)+
      ((y.1+(2-8*y.1)*B y : ℝ) : ℂ)*((v.2-η : ℝ) : ℂ)*Complex.I) = 0 :=
    congrArg Prod.snd hv
  have e1 := (mul_eq_zero.mp h1).resolve_left hu
  have e2 := (mul_eq_zero.mp h2).resolve_left hu
  have hfst : v.1 = 0 := by
    have h := congrArg Complex.re e1
    simpa using h
  have him : y.1*(v.2-η) = 0 := by
    have h := congrArg Complex.im e1
    simpa using h
  have hrad : (1-8*B y)*v.1+(2-8*y.1)*η = 0 := by
    have h := congrArg Complex.re e2
    simpa using h
  have heta : η = 0 := by
    rw [hfst, mul_zero, zero_add] at hrad
    exact (mul_eq_zero.mp hrad).resolve_left hk
  have hsnd : v.2 = 0 := by
    have h := (mul_eq_zero.mp him).resolve_left ha
    simpa [heta] using h
  exact Prod.ext hfst hsnd

theorem creaseMap_derivative_injective {B : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (ha : y.1 ≠ 0) (hk : 2 - 8*y.1 ≠ 0)
    (hB : DifferentiableAt ℝ B y) : Injective (fderiv ℝ (creaseMap B) y) := by
  intro v w h
  apply sub_eq_zero.mp
  apply creaseMap_kernel ha hk hB
  rw [map_sub, h, sub_self]

theorem creaseMap_contDiff {B : ℝ × ℝ → ℝ} (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (creaseMap B) := by
  have hp : ContDiff ℝ ∞
      (fun x : ℝ × ℝ => phase (3*Real.pi/2+x.2-B x)) :=
    phase_smooth.comp ((contDiff_const.add contDiff_snd).sub hB)
  exact (contDiff_fst.smul hp).prodMk
    ((contDiff_fst.add ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).mul hB)).smul hp)

theorem actualAffine_contDiff : ContDiff ℝ ∞ actualAffine := by
  unfold actualAffine
  fun_prop

theorem actualAffine_derivative (x v : ℝ × ℝ) :
    fderiv ℝ actualAffine x v = (-v.1/8, v.2) := by
  have hf := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_sub 1).mul_const (8 : ℝ)⁻¹
  have hd := (hf.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const (1/8 : ℝ))).fderiv
  have hv := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => L v) hd
  have heq : actualAffine = (fun y : ℝ × ℝ => ((1-y.1)*(8 : ℝ)⁻¹, y.2-(8 : ℝ)⁻¹)) := by
    funext y
    simp [actualAffine, div_eq_mul_inv]
  rw [heq]
  simpa [div_eq_mul_inv, mul_comm] using hv

theorem actualAffine_derivative_injective (x : ℝ × ℝ) :
    Injective (fderiv ℝ actualAffine x) := by
  intro v w h
  rw [actualAffine_derivative, actualAffine_derivative] at h
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  exact Prod.ext (by dsimp at hf; linarith) hs

/-- Original t,r coordinates; no restriction on r is needed for this rank result. -/
theorem actualCrease_differentiable_injective {B : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (ht0 : (1/16 : ℝ) < x.1) (ht1 : x.1 < 3/16)
    (hB : DifferentiableAt ℝ B (actualAffine x)) :
    DifferentiableAt ℝ (creaseMap B ∘ actualAffine) x ∧
      Injective (fderiv ℝ (creaseMap B ∘ actualAffine) x) := by
  have ha : (actualAffine x).1 ≠ 0 := by
    dsimp [actualAffine]
    apply ne_of_gt
    linarith
  have hk : 2-8*(actualAffine x).1 ≠ 0 := by
    dsimp [actualAffine]
    apply ne_of_gt
    linarith
  have hA := actualAffine_contDiff.differentiable (by simp) x
  have hF := creaseMap_differentiableAt hB
  refine ⟨hF.comp x hA, ?_⟩
  rw [fderiv_comp x hF hA]
  exact (creaseMap_derivative_injective ha hk hB).comp (actualAffine_derivative_injective x)

end Poincare4D.ActualC3SmoothCreaseRank
