import OutsideSheetTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteOutsideSheetPS
open GlobalSelfPlumbing
open scoped ContDiff

 def radial (R c : ℝ) (p : E) : ℂ := (R-p.1) • (Circle.exp (c+p.2.1) : ℂ)
def cartesian (p : E) : ℂ := Complex.equivRealProdCLM.symm p.2.2

theorem radial_contDiff (R c : ℝ) : ContDiff ℝ ∞ (radial R c) :=
  (contDiff_const.sub contDiff_fst).smul
    (ActualFiniteOuterCornerPS.phase_contDiff (contDiff_const.add contDiff_snd.fst))

theorem cartesian_contDiff : ContDiff ℝ ∞ cartesian :=
  Complex.equivRealProdCLM.symm.contDiff.comp contDiff_snd.snd

theorem physical_contDiff (n : ℕ) (b : Bool) (c : ℝ) : ContDiff ℝ ∞ (physical n b c) := by
  cases b
  · exact cartesian_contDiff.prodMk (radial_contDiff normalRadius c)
  · exact (radial_contDiff (FiniteKinkPorts.outerRadius n) c).prodMk cartesian_contDiff

theorem component_kernel (R c : ℝ) (p v : E) (hR : R-p.1 ≠ 0)
    (hr : fderiv ℝ (radial R c) p v = 0) (hc : fderiv ℝ cartesian p v = 0) : v = 0 := by
  have hId : HasFDerivAt (fun x : E => x) (ContinuousLinearMap.id ℝ E) p := hasFDerivAt_id p
  have hFirst : HasFDerivAt (fun x : E => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × (ℝ × ℝ))) p := hId.fst
  have hA := (hasFDerivAt_const (𝕜 := ℝ) R p).sub hFirst
  have hB := (hasFDerivAt_const (𝕜 := ℝ) c p).add hId.snd.fst
  have hker := ActualFiniteOuterCornerPS.radial_phase_kernel hA.differentiableAt hB.differentiableAt hR hr
  have ha : v.1 = 0 := by simpa [hA.fderiv] using hker.1
  have hb : v.2.1 = 0 := by simpa [hB.fderiv] using hker.2
  have hC : HasFDerivAt cartesian
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ℝ × ℝ))))) p :=
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp p hId.snd.snd
  have hc' : Complex.equivRealProdCLM.symm v.2.2 = 0 := by
    rw [hC.fderiv] at hc
    exact hc
  have hcart : v.2.2 = 0 := Complex.equivRealProdCLM.symm.injective (by simpa using hc')
  exact Prod.ext ha (Prod.ext hb hcart)

theorem physical_derivative_kernel (n : ℕ) (b : Bool) (c : ℝ) (p v : E)
    (hR : radius n b - p.1 ≠ 0) (hv : fderiv ℝ (physical n b c) p v = 0) : v = 0 := by
  have hr := (radial_contDiff (radius n b) c).differentiable (by simp) p
  have hc := cartesian_contDiff.differentiable (by simp) p
  cases b
  · change DifferentiableAt ℝ (radial normalRadius c) p at hr
    change fderiv ℝ (fun x => (cartesian x,radial normalRadius c x)) p v = 0 at hv
    rw [hc.fderiv_prodMk hr] at hv
    exact component_kernel normalRadius c p v hR (congrArg Prod.snd hv) (congrArg Prod.fst hv)
  · change DifferentiableAt ℝ (radial (FiniteKinkPorts.outerRadius n) c) p at hr
    change fderiv ℝ (fun x => (radial (FiniteKinkPorts.outerRadius n) c x,cartesian x)) p v = 0 at hv
    rw [hr.fderiv_prodMk hc] at hv
    exact component_kernel (FiniteKinkPorts.outerRadius n) c p v hR
      (congrArg Prod.fst hv) (congrArg Prod.snd hv)

theorem radius_positive (n : ℕ) (b : Bool) (p : domain n b) : 0 < radius n b-p.val.1.val := by
  have hh := p.property.1
  cases b
  · change p.val.1.val < normalRadius/2 at hh
    change 0 < normalRadius-p.val.1.val
    norm_num [normalRadius] at *
    linarith
  · have hR := ActualFiniteOuterCornerPS.one_le_outerRadius n
    change p.val.1.val < 1 at hh
    change 0 < FiniteKinkPorts.outerRadius n-p.val.1.val
    linarith

theorem physical_derivative_injective (n : ℕ) (b : Bool) (c : ℝ) (p : domain n b) :
    Function.Injective (fderiv ℝ (physical n b c) (raw p.val)) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply physical_derivative_kernel n b c (raw p.val) (x-y) (ne_of_gt (radius_positive n b p))
  rw [map_sub,hxy,sub_self]

end Poincare4D.ActualFiniteOutsideSheetPS
