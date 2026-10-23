import BoundaryPieceCoordinates
import BoundaryPieceRadial

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBoundaryPieceImmersion
open Set Topology ActualPeriodicBoundarySmoothPieces GlobalSelfPlumbing
open scoped ContDiff

def radiusOne (negative : Bool) (k : Piece) (p : Coordinates) : ℝ :=
  normalRadius + if k.2.2 then sigmaBranch negative k.1 p else 0

def radiusTwo (negative : Bool) (k : Piece) (p : Coordinates) : ℝ :=
  normalRadius + if k.2.2 then 0 else -sigmaBranch negative k.1 p

theorem radii_contDiff (negative : Bool) (k : Piece) :
    ContDiff ℝ ∞ (radiusOne negative k) ∧ ContDiff ℝ ∞ (radiusTwo negative k) := by
  have hs := contDiff_sigmaBranch negative k.1
  have hr : ContDiff ℝ ∞ (fun _ : Coordinates => normalRadius) := contDiff_const
  change ContDiff ℝ ∞ (fun p => radiusOne negative k p) ∧
    ContDiff ℝ ∞ (fun p => radiusTwo negative k p)
  cases hb : k.2.2
  · simpa only [radiusOne,radiusTwo,hb,Bool.false_eq_true,ite_false,add_zero] using
      And.intro hr (hr.add hs.neg)
  · simpa only [radiusOne,radiusTwo,hb,ite_true,add_zero] using And.intro (hr.add hs) hr

theorem radii_pos (negative : Bool) (k : Piece) (p : Coordinates) (hp : p ∈ cell negative k) :
    0 < radiusOne negative k p ∧ 0 < radiusTwo negative k p := by
  have hr : 0 < normalRadius := by norm_num
  have hs := hp.2
  cases hb : k.2.2
  · have h : sigmaBranch negative k.1 p ≤ 0 := by
      simpa only [hb,Bool.false_eq_true,ite_false,mem_preimage,mem_Iic] using hs
    simp only [radiusOne,radiusTwo,hb,Bool.false_eq_true,ite_false,add_zero]
    exact ⟨hr,add_pos_of_pos_of_nonneg hr (neg_nonneg.mpr h)⟩
  · have h : 0 ≤ sigmaBranch negative k.1 p := by
      simpa only [hb,ite_true,mem_preimage,mem_Ici] using hs
    simp only [radiusOne,radiusTwo,hb,ite_true,add_zero]
    exact ⟨add_pos_of_pos_of_nonneg hr h,hr⟩

theorem radial_derivatives_recover_sigma (negative : Bool) (k : Piece) (p v : Coordinates)
    (h1 : fderiv ℝ (radiusOne negative k) p v = 0)
    (h2 : fderiv ℝ (radiusTwo negative k) p v = 0) :
    fderiv ℝ (sigmaBranch negative k.1) p v = 0 := by
  cases hb : k.2.2
  · have he : radiusTwo negative k = fun x => normalRadius + -sigmaBranch negative k.1 x := by
      funext x; simp [radiusTwo,hb]
    rw [he,fderiv_const_add,fderiv_fun_neg] at h2
    simpa using h2
  · have he : radiusOne negative k = fun x => normalRadius + sigmaBranch negative k.1 x := by
      funext x; simp [radiusOne,hb]
    rw [he,fderiv_const_add] at h1
    exact h1

theorem extension_derivative_kernel (negative : Bool) (k : Piece) (p v : Coordinates)
    (hp : p ∈ cell negative k) (hv : fderiv ℝ (extension negative k) p v = 0) : v = 0 := by
  have ha := (radii_contDiff negative k).1.differentiable (by norm_num) p
  have hb := (radii_contDiff negative k).2.differentiable (by norm_num) p
  have h1 := (contDiff_firstAngle negative k.1 k.2.1).differentiable (by norm_num) p
  have h2 := (contDiff_secondAngle negative k.1 k.2.1).differentiable (by norm_num) p
  have hs := (contDiff_sigmaBranch negative k.1).differentiable (by norm_num) p
  have hf1 : DifferentiableAt ℝ (fun x => radiusOne negative k x •
      (Circle.exp (firstAngle negative k.1 k.2.1 x) : Plane)) p := by
    simpa only [Pi.smul_def'] using ha.smul
      ((contDiff_phase (contDiff_firstAngle negative k.1 k.2.1)).differentiable (by norm_num) p)
  have hf2 : DifferentiableAt ℝ (fun x => radiusTwo negative k x •
      (Circle.exp (secondAngle negative k.1 k.2.1 x) : Plane)) p := by
    simpa only [Pi.smul_def'] using hb.smul
      ((contDiff_phase (contDiff_secondAngle negative k.1 k.2.1)).differentiable (by norm_num) p)
  change (fderiv ℝ (fun x =>
    (radiusOne negative k x • (Circle.exp (firstAngle negative k.1 k.2.1 x) : Plane),
     radiusTwo negative k x • (Circle.exp (secondAngle negative k.1 k.2.1 x) : Plane))) p) v = 0 at hv
  rw [hf1.fderiv_prodMk hf2] at hv
  have hz1 := congrArg Prod.fst hv
  have hz2 := congrArg Prod.snd hv
  have hpos := radii_pos negative k p hp
  have hker1 := radial_phase_kernel ha h1 (ne_of_gt hpos.1) hz1
  have hker2 := radial_phase_kernel hb h2 (ne_of_gt hpos.2) hz2
  have hσ := radial_derivatives_recover_sigma negative k p v hker1.1 hker2.1
  apply coordinate_derivative_injective negative k.1 k.2.1 p
  rw [map_zero]
  change (fderiv ℝ (fun x => (sigmaBranch negative k.1 x,
    firstAngle negative k.1 k.2.1 x,secondAngle negative k.1 k.2.1 x)) p) v = 0
  rw [hs.fderiv_prodMk (h1.prodMk h2),h1.fderiv_prodMk h2]
  simp only [ContinuousLinearMap.prod_apply,hσ,hker1.2,hker2.2]
  rfl

/-- Every original closed piece has full real rank3, even at its seam points. -/
theorem boundaryPieceImmersionTarget_holds : boundaryPieceImmersionTarget := by
  intro negative k p hp x y hxy
  have hz : fderiv ℝ (extension negative k) p (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  exact sub_eq_zero.mp (extension_derivative_kernel negative k p (x-y) hp hz)

end Poincare4D.ActualBoundaryPieceImmersion
