import GPLRegular
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Topology
open scoped ContDiff
namespace Poincare4D.GPL

/-- Equal-dimension Sard on the differentiability locus, not a global extension. -/
theorem exists_small_regular_on (Q : E → E) (Ω : Set E)
    (hQ : ∀ p ∈ Ω, DifferentiableAt ℝ Q p) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ p ∈ Ω, Q p = v → (fderiv ℝ Q p).det ≠ 0 := by
  let B : Set E := Q '' {p | p ∈ Ω ∧ (fderiv ℝ Q p).det = 0}
  have hnull : chartHaar B = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero chartHaar
      (fun p hp => (hQ p hp.1).hasFDerivAt.hasFDerivWithinAt)
    exact fun p hp => hp.2
  have hex : ∃ v : E, ‖v‖ < ε ∧ v ∉ B := by
    by_contra hn
    push Not at hn
    have hs : ball (0 : E) ε ⊆ B := fun v hv => hn v (mem_ball_zero_iff.mp hv)
    have hz : chartHaar (ball (0 : E) ε) = 0 :=
      le_antisymm ((measure_mono hs).trans hnull.le) bot_le
    exact (ne_of_gt (isOpen_ball.measure_pos chartHaar ⟨0, mem_ball_self hε⟩)) hz
  obtain ⟨v, hv, hb⟩ := hex
  exact ⟨v, hv, fun p hp hval hdet => hb ⟨p, ⟨hp, hdet⟩, hval⟩⟩

def cutoffDifference (f g : ℂ → E) (β : ℂ → ℝ) (p : E) : E :=
  (β p.1)⁻¹ • difference f g p

def movedSheet (f : ℂ → E) (β : ℂ → ℝ) (v : E) (z : ℂ) : E := f z + β z • v

theorem cutoffDifference_differentiable {f g : ℂ → E} {β : ℂ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hβ : Differentiable ℝ β)
    {p : E} (hp : β p.1 ≠ 0) : DifferentiableAt ℝ (cutoffDifference f g β) p :=
  ((hβ.comp differentiable_fst p).inv hp).smul (difference_differentiable hf hg p)

theorem movedSheet_differentiable {f : ℂ → E} {β : ℂ → ℝ}
    (hf : Differentiable ℝ f) (hβ : Differentiable ℝ β) (v : E) :
    Differentiable ℝ (movedSheet f β v) := hf.add (hβ.smul_const v)

/-- At an incidence, normalized-difference regularity controls the actual
cutoff perturbation, including every nonzero transition value of β. -/
theorem cutoff_difference_derivative {f g : ℂ → E} {β : ℂ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hβ : Differentiable ℝ β)
    {p : E} (hp : β p.1 ≠ 0) {v : E} (hi : movedSheet f β v p.1 = g p.2) :
    fderiv ℝ (difference (movedSheet f β v) g) p =
      β p.1 • fderiv ℝ (cutoffDifference f g β) p := by
  let q : E → ℝ := fun x => β x.1
  let Q : E → E := cutoffDifference f g β
  have hd := difference_differentiable hf hg
  have hq : Differentiable ℝ q := hβ.comp differentiable_fst
  have hQ : DifferentiableAt ℝ Q p := cutoffDifference_differentiable hf hg hβ hp
  have hval : Q p = v := by
    have hdiff : difference f g p = β p.1 • v := by
      change g p.2 - f p.1 = β p.1 • v
      rw [← hi]; simp [movedSheet]
    change (β p.1)⁻¹ • difference f g p = v
    rw [hdiff, smul_smul, inv_mul_cancel₀ hp, one_smul]
  have heq : (fun x => q x • Q x) =ᶠ[nhds p] difference f g := by
    filter_upwards [(hq.continuous.continuousAt.eventually_ne (show q p ≠ 0 from hp))] with x hx
    change β x.1 • ((β x.1)⁻¹ • difference f g x) = difference f g x
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hprod : fderiv ℝ (difference f g) p =
      q p • fderiv ℝ Q p + (fderiv ℝ q p).smulRight v := by
    rw [← heq.fderiv_eq]
    have hh := ((hq p).hasFDerivAt.smul hQ.hasFDerivAt).fderiv
    have hfn : q • Q = (fun x => q x • Q x) := by funext x; rfl
    rw [hfn, hval] at hh
    exact hh
  have hfun : difference (movedSheet f β v) g =
      fun x => difference f g x - q x • v := by
    funext x
    simp only [difference, movedSheet, q]
    abel
  rw [hfun]
  change fderiv ℝ (difference f g - fun x => q x • v) p = _
  rw [((hd p).hasFDerivAt.sub ((hq p).hasFDerivAt.smul_const v)).fderiv, hprod]
  simp only [add_sub_cancel_right]
  rfl

theorem det_ne_of_injective {L : E →L[ℝ] E} (hi : Function.Injective L) : L.det ≠ 0 := by
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hi)

/-- The sign change in the first two source coordinates does not affect rank. -/
theorem sheetTransverse_iff_difference_det {f g : ℂ → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z w : ℂ) :
    SheetTransverse f g z w ↔ (fderiv ℝ (difference f g) (z, w)).det ≠ 0 := by
  let S := (fderiv ℝ f z).coprod (fderiv ℝ g w)
  have he (q : E) : fderiv ℝ (difference f g) (z, w) (-q.1, q.2) = S q := by
    rw [difference_derivative hf hg]
    simp only [map_neg, sub_neg_eq_add, S, ContinuousLinearMap.coprod_apply]
    abel
  constructor
  · intro ht
    have hinj := derivative_injective_of_det_ne (show S.det ≠ 0 from ht)
    apply det_ne_of_injective
    intro a b hab
    have hh : S (-a.1, a.2) = S (-b.1, b.2) := by
      have ha := he (-a.1, a.2)
      have hb := he (-b.1, b.2)
      simp only [neg_neg, Prod.eta] at ha hb
      exact ha.symm.trans (hab.trans hb)
    have h := hinj hh
    have h1 := congrArg (fun q : E => q.1) h
    have h2 := congrArg (fun q : E => q.2) h
    exact Prod.ext (neg_injective h1) h2
  · intro ht
    have hinj := derivative_injective_of_det_ne ht
    apply det_ne_of_injective
    intro a b hab
    have h := hinj ((he a).trans (hab.trans (he b).symm))
    have h1 := congrArg (fun q : E => q.1) h
    have h2 := congrArg (fun q : E => q.2) h
    exact Prod.ext (neg_injective h1) h2

/-- Nonnegative cutoff at zero has zero derivative: no C¹ smallness margin needed. -/
theorem movedSheet_derivative_at_zero {f : ℂ → E} {β : ℂ → ℝ}
    (hf : Differentiable ℝ f) (hβ : Differentiable ℝ β) (hn : ∀ x, 0 ≤ β x)
    {z : ℂ} (hz : β z = 0) (v : E) :
    fderiv ℝ (movedSheet f β v) z = fderiv ℝ f z := by
  have hm : IsLocalMin β z := Filter.Eventually.of_forall (fun x => by rw [hz]; exact hn x)
  have hd : fderiv ℝ β z = 0 := hm.fderiv_eq_zero
  change fderiv ℝ (f + fun x => β x • v) z = _
  rw [((hf z).hasFDerivAt.add ((hβ z).hasFDerivAt.smul_const v)).fderiv, hd]
  simp

/-- Relative cutoff transversality with no C¹ stability premise: Sard handles
all nonzero cutoff values, and Fermat handles the zero locus. -/
theorem exists_small_cutoff_transverse {f g : ℂ → E} {β : ℂ → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (hβ : Differentiable ℝ β)
    (hn : ∀ x, 0 ≤ β x) (s t : Set ℂ)
    (hprep : ∀ z ∈ s, ∀ w ∈ t, β z = 0 → f z = g w → SheetTransverse f g z w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ z ∈ s, ∀ w ∈ t,
      movedSheet f β v z = g w → SheetTransverse (movedSheet f β v) g z w := by
  obtain ⟨v, hv, hreg⟩ := exists_small_regular_on (cutoffDifference f g β)
    {p | β p.1 ≠ 0} (fun p hp => cutoffDifference_differentiable hf hg hβ hp) hε
  refine ⟨v, hv, fun z hz w hw hi => ?_⟩
  by_cases hzero : β z = 0
  · have hinc : f z = g w := by simpa only [movedSheet, hzero, zero_smul, add_zero] using hi
    have ht := hprep z hz w hw hzero hinc
    simpa only [SheetTransverse, movedSheet_derivative_at_zero hf hβ hn hzero v] using ht
  · apply (sheetTransverse_iff_difference_det (movedSheet_differentiable hf hβ v) hg z w).mpr
    have hval : cutoffDifference f g β (z, w) = v := by
      have hh : difference f g (z, w) = β z • v := by
        change g w - f z = β z • v
        rw [← hi]; simp [movedSheet]
      change (β z)⁻¹ • difference f g (z, w) = v
      rw [hh, smul_smul, inv_mul_cancel₀ hzero, one_smul]
    have hreg' := derivative_injective_of_det_ne (hreg (z, w) hzero hval)
    have hd := cutoff_difference_derivative hf hg hβ (p := (z, w)) hzero hi
    apply det_ne_of_injective
    intro a b hab
    apply hreg'
    have hh := congrArg (fun y : E => (β z)⁻¹ • y) hab
    rw [hd] at hh
    simpa only [smul_apply, smul_smul, inv_mul_cancel₀ hzero, one_smul] using hh

end Poincare4D.GPL
