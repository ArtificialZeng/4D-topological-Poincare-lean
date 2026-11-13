import PCSInverse
import SBaseBlockChartsFamily

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

 def outsideInput (q : ℂ × ℂ) : ℝ × ℝ := (2 - 2 * q.1.re,q.2.re)
 def outsideN (negative : Bool) (p : ℝ × ℝ) : ℝ :=
  BoundaryPeriodicFamily.normalAngle negative p.1 p.2 0
 def outsideF (negative : Bool) (q : ℂ × ℂ) : ℝ × ℂ × ℝ :=
  (-q.1.im,BoundaryPeriodicOutside.gamma (2 - 2 * q.1.re) q.2.re,
    BoundaryPeriodicFamily.normalAngle negative (2 - 2 * q.1.re) q.2.re q.2.im)

 theorem contDiff_outsideN (negative : Bool) : ContDiff ℝ ∞ (outsideN negative) := by
  unfold outsideN BoundaryPeriodicFamily.normalAngle BoundaryPeriodicOutside.smoothstep
  fun_prop

 theorem contDiff_outsideF (negative : Bool) : ContDiff ℝ ∞ (outsideF negative) := by
  have hr1 : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have hr2 : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.2.re) := Complex.reCLM.contDiff.comp contDiff_snd
  have hi1 : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have hi2 : ContDiff ℝ ∞ (fun q : ℂ × ℂ => q.2.im) := Complex.imCLM.contDiff.comp contDiff_snd
  have ht : ContDiff ℝ ∞ outsideInput := (contDiff_const.sub (contDiff_const.mul hr1)).prodMk hr2
  have hG := BoundaryPeriodicOutside.contDiff_gamma.comp ht
  have hN : ContDiff ℝ ∞ (fun q : ℂ × ℂ =>
      BoundaryPeriodicFamily.normalAngle negative (2 - 2 * q.1.re) q.2.re q.2.im) := by
    unfold BoundaryPeriodicFamily.normalAngle BoundaryPeriodicOutside.smoothstep
    fun_prop
  exact hi1.neg.prodMk (hG.prodMk hN)

 theorem outsideF_deriv_invertible (negative : Bool) (q₀ : ℂ × ℂ)
    (ht : q₀.1.re ∈ Icc (1 / 2 : ℝ) 1) (hu : ‖q₀.2‖ < 1 / 16) :
    (fderiv ℝ (outsideF negative) q₀).IsInvertible := by
  let G : ℝ × ℝ → ℂ := fun p => BoundaryPeriodicOutside.gamma p.1 p.2
  let a := outsideInput q₀
  have hta : a.1 ∈ Icc (0 : ℝ) 1 := by
    change 0 ≤ 2 - 2 * q₀.1.re ∧ 2 - 2 * q₀.1.re ≤ 1
    constructor <;> linarith [ht.1,ht.2]
  have hua : |a.2| < 1 / 16 := lt_of_le_of_lt (Complex.abs_re_le_norm q₀.2) hu
  obtain ⟨e,he⟩ := fderiv_gamma_isInvertible hta hua
  have hcG : ContDiff ℝ ∞ G := BoundaryPeriodicOutside.contDiff_gamma
  have hdG := (hcG.differentiable (by simp) a).hasFDerivAt
  rw [← he] at hdG
  have hsG := hcG.contDiffAt.hasStrictFDerivAt' hdG (by simp)
  let g : ℂ → ℝ × ℝ := hsG.localInverse G e a
  have hgc : ContDiffAt ℝ ∞ g (G a) := ContDiffAt.to_localInverse hcG.contDiffAt hdG (by simp)
  let Q : ℝ × ℂ × ℝ → ℂ × ℂ := fun z =>
    (⟨1 - (g z.2.1).1 / 2,-z.1⟩,⟨(g z.2.1).2,z.2.2 - outsideN negative (g z.2.1)⟩)
  have hQ : ContDiffAt ℝ ∞ Q (outsideF negative q₀) := by
    have hg : ContDiffAt ℝ ∞ (fun z : ℝ × ℂ × ℝ => g z.2.1) (outsideF negative q₀) :=
      ContDiffAt.comp (g := g) (f := fun z : ℝ × ℂ × ℝ => z.2.1) (outsideF negative q₀) hgc
        (contDiffAt_fst.comp _ contDiffAt_snd)
    exact (cda_complexMk (contDiffAt_const.sub (hg.fst.div_const 2)) contDiffAt_fst.neg).prodMk
      (cda_complexMk hg.snd ((contDiffAt_snd.comp _ contDiffAt_snd).sub
        ((contDiff_outsideN negative).contDiffAt.comp _ hg)))
  have hleft : (fun q => Q (outsideF negative q)) =ᶠ[𝓝 q₀] id := by
    have hin : ContinuousAt outsideInput q₀ := by unfold outsideInput; fun_prop
    filter_upwards [hin hsG.eventually_left_inverse] with q hq
    change g (G (outsideInput q)) = outsideInput q at hq
    change ((⟨1 - (g (G (outsideInput q))).1 / 2,-(-q.1.im)⟩ : ℂ),
      (⟨(g (G (outsideInput q))).2,
        BoundaryPeriodicFamily.normalAngle negative (2 - 2 * q.1.re) q.2.re q.2.im -
        outsideN negative (g (G (outsideInput q)))⟩ : ℂ)) = q
    rw [hq]
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [outsideInput,outsideN,BoundaryPeriodicFamily.normalAngle] <;> ring
  let A := fderiv ℝ (outsideF negative) q₀
  let B := fderiv ℝ Q (outsideF negative q₀)
  have hd := hQ.differentiableAt (by simp) |>.hasFDerivAt
  have hF := ((contDiff_outsideF negative).differentiable (by simp) q₀).hasFDerivAt
  have hBA : B.comp A = ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
    ((hd.comp q₀ hF).congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id q₀)
  have hinj : Function.Injective A := by
    intro x y h
    have hh := congrArg B h
    change (B.comp A) x = (B.comp A) y at hh
    simpa only [hBA,ContinuousLinearMap.id_apply] using hh
  have hdim : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (ℝ × ℂ × ℝ) := by
    simp only [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex]
  let eqv := (LinearMap.linearEquivOfInjective (A : (ℂ × ℂ) →ₗ[ℝ] (ℝ × ℂ × ℝ)) hinj hdim).toContinuousLinearEquiv
  exact ⟨eqv,ContinuousLinearMap.ext fun x => rfl⟩

 theorem pcollA3OutsideTarget_holds : pcollA3OutsideTarget := by
  intro negative q₀ ht hu
  exact pcs_ift_local (contDiff_outsideF negative) (outsideF_deriv_invertible negative q₀ ht hu)

end Poincare4D.ParentCollarLead
#print axioms Poincare4D.ParentCollarLead.pcollA3OutsideTarget_holds
