import ConnectedFingerModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Actual four-dimensional thickening of the connected immersed core.
The same polynomial map is a local ambient homeomorphism at EVERY zero-normal
point, including the preimages of the double points. This does not assert a
globally injective thickening or identify its overlapping charts with a plumbing. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedFingerNormal
open Set Metric Topology KinkyPlumbing
open scoped ContDiff

def thickening (t : ℝ) (p : Ambient) : Ambient :=
  (⟨p.1.re ^ 2 + (1 - 3 * p.1.re ^ 2) * p.2.re, p.1.im⟩,
   ⟨p.1.re * (p.1.re ^ 2 - 1) + 2 * p.1.re * p.2.re,
     p.1.re * (p.1.im ^ 2 - t) + p.2.im⟩)

theorem thickening_zero (t : ℝ) (z : Plane) :
    thickening t (z, 0) = ConnectedFinger.map t z := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [thickening, ConnectedFinger.map, -Complex.ofReal_pow]

private def X : Ambient →L[ℝ] ℝ := Complex.reCLM.comp (.fst ℝ Plane Plane)
private def Y : Ambient →L[ℝ] ℝ := Complex.imCLM.comp (.fst ℝ Plane Plane)
private def U : Ambient →L[ℝ] ℝ := Complex.reCLM.comp (.snd ℝ Plane Plane)
private def V : Ambient →L[ℝ] ℝ := Complex.imCLM.comp (.snd ℝ Plane Plane)
private def pack (f g : Ambient →L[ℝ] ℝ) : Ambient →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (f.prod g)

theorem contDiff_thickening (t : ℝ) : ContDiff ℝ ∞ (thickening t) := by
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    (((X.contDiff.pow 2).add
      ((contDiff_const.sub (contDiff_const.mul (X.contDiff.pow 2))).mul U.contDiff)).prodMk
        Y.contDiff)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp
      (((X.contDiff.mul ((X.contDiff.pow 2).sub contDiff_const)).add
        ((contDiff_const.mul X.contDiff).mul U.contDiff)).prodMk
          ((X.contDiff.mul ((Y.contDiff.pow 2).sub contDiff_const)).add V.contDiff)))

def derivative (t : ℝ) (z : Plane) : Ambient →L[ℝ] Ambient :=
  (pack ((2 * z.re) • X + (1 - 3 * z.re ^ 2) • U) Y).prod
    (pack ((3 * z.re ^ 2 - 1) • X + (2 * z.re) • U)
      ((z.im ^ 2 - t) • X + (2 * z.re * z.im) • Y + V))

theorem derivative_apply (t : ℝ) (z : Plane) (p : Ambient) :
    derivative t z p =
      (⟨2 * z.re * p.1.re + (1 - 3 * z.re ^ 2) * p.2.re, p.1.im⟩,
       ⟨(3 * z.re ^ 2 - 1) * p.1.re + 2 * z.re * p.2.re,
        (z.im ^ 2 - t) * p.1.re + 2 * z.re * z.im * p.1.im + p.2.im⟩) := rfl

theorem hasFDerivAt_thickening (t : ℝ) (z : Plane) :
    HasFDerivAt (thickening t) (derivative t z) (z, 0) := by
  have hx := X.hasFDerivAt (x := (z, (0 : Plane)))
  have hy := Y.hasFDerivAt (x := (z, (0 : Plane)))
  have hu := U.hasFDerivAt (x := (z, (0 : Plane)))
  have hv := V.hasFDerivAt (x := (z, (0 : Plane)))
  have hfirst := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (z, (0 : Plane))
    (((hx.pow 2).add (((hx.pow 2).const_mul 3).const_sub 1 |>.mul hu)).prodMk hy)
  have hsecond := Complex.equivRealProdCLM.symm.hasFDerivAt.comp (z, (0 : Plane))
    (((hx.mul ((hx.pow 2).sub_const 1)).add ((hx.const_mul 2).mul hu)).prodMk
      ((hx.mul ((hy.pow 2).sub_const t)).add hv))
  convert hfirst.prodMk hsecond using 1
  · rfl
  · ext p <;> simp [derivative, pack, X, Y, U, V, -Complex.ofReal_pow]
    ring_nf
    simp

theorem injective_derivative (t : ℝ) (z : Plane) : Function.Injective (derivative t z) := by
  intro p q h
  have hX := congrArg (fun a : Ambient => a.1.re) h
  have hY := congrArg (fun a : Ambient => a.1.im) h
  have hU := congrArg (fun a : Ambient => a.2.re) h
  have hV := congrArg (fun a : Ambient => a.2.im) h
  simp only [derivative_apply] at hX hY hU hV
  have hpos : 0 < (2 * z.re) ^ 2 + (3 * z.re ^ 2 - 1) ^ 2 := by
    by_cases hz : z.re = 0
    · simp [hz]
    · have hp : 0 < (2 * z.re) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hz)
      exact add_pos_of_pos_of_nonneg hp (sq_nonneg _)
  have hpq : p.1.re = q.1.re := by
    have hz : ((2 * z.re) ^ 2 + (3 * z.re ^ 2 - 1) ^ 2) * (p.1.re - q.1.re) = 0 := by
      linear_combination 2 * z.re * hX + (3 * z.re ^ 2 - 1) * hU
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hpos))
  have huq : p.2.re = q.2.re := by
    have hz : ((2 * z.re) ^ 2 + (3 * z.re ^ 2 - 1) ^ 2) * (p.2.re - q.2.re) = 0 := by
      linear_combination (1 - 3 * z.re ^ 2) * hX + 2 * z.re * hU
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hpos))
  exact Prod.ext (Complex.ext hpq hY) (Complex.ext huq (by rw [hpq, hY] at hV; linarith))

def derivativeEquiv (t : ℝ) (z : Plane) : Ambient ≃L[ℝ] Ambient :=
  (LinearEquiv.ofInjectiveEndo (derivative t z).toLinearMap
    (injective_derivative t z)).toContinuousLinearEquiv

theorem hasStrictFDerivAt_thickening (t : ℝ) (z : Plane) :
    HasStrictFDerivAt (thickening t) (derivativeEquiv t z : Ambient →L[ℝ] Ambient) (z, 0) := by
  exact (contDiff_thickening t).contDiffAt.hasStrictFDerivAt'
    (hasFDerivAt_thickening t z) (by simp)

/-- These are genuine neighborhoods in the same ambient four-space. -/
def localCoordinates (t : ℝ) (z : Plane) : OpenPartialHomeomorph Ambient Ambient :=
  (hasStrictFDerivAt_thickening t z).toOpenPartialHomeomorph (thickening t)

theorem mem_localCoordinates_source (t : ℝ) (z : Plane) :
    (z, (0 : Plane)) ∈ (localCoordinates t z).source :=
  (hasStrictFDerivAt_thickening t z).mem_toOpenPartialHomeomorph_source

theorem localCoordinates_apply (t : ℝ) (z : Plane) (p : Ambient) :
    localCoordinates t z p = thickening t p := rfl

theorem core_mem_localCoordinates_target (t : ℝ) (z : Plane) :
    ConnectedFinger.map t z ∈ (localCoordinates t z).target := by
  rw [← thickening_zero]
  exact (hasStrictFDerivAt_thickening t z).image_mem_toOpenPartialHomeomorph_target

end Poincare4D.CoreReembedding.ConnectedFingerNormal
