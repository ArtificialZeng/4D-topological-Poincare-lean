import R3CB8RadialContact

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff

namespace Poincare4D.Row34R31
open GlobalSelfPlumbing (normalRadius)
open Thm51Rows34.R2 (FourSpace)

def rightFaceSheet (e : ℂ) (z : ℂ) : FourSpace :=
  ((z.re*normalRadius) • e,(z.re*normalRadius+(2-z.re)*z.im) • e)

def rightFaceTorus (e : ℂ) (r : ℝ) (z : ℂ) : FourSpace :=
  (r • (e*(Circle.exp z.re : ℂ)),
    ThreeStageMeridian.faceRadius • (e*(Circle.exp z.im : ℂ)))

private theorem faceSheet_derivative (e p v : ℂ) :
    fderiv ℝ (rightFaceSheet e) p v =
      ((normalRadius*v.re) • e,((normalRadius-p.im)*v.re+(2-p.re)*v.im) • e) := by
  let A := Complex.reCLM
  let B := Complex.imCLM
  have hA : HasFDerivAt (fun z : ℂ => z.re) A p := A.hasFDerivAt
  have hB : HasFDerivAt (fun z : ℂ => z.im) B p := B.hasFDerivAt
  have h₁ := hA.mul_const normalRadius
  have h₂ := (hA.const_sub 2).mul hB
  have hd : HasFDerivAt (rightFaceSheet e) _ p :=
    (h₁.smul_const e).prodMk ((h₁.add h₂).smul_const e)
  rw [hd.fderiv]
  apply Prod.ext
  · rfl
  · change (normalRadius*v.re+((2-p.re)*v.im+p.im*(-v.re))) • e = _
    congr 1
    ring

private theorem circleDerivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ)) ((Circle.exp x : ℂ) * Complex.I) x := by
  simpa only [Circle.coe_exp,id,Function.comp_def,one_mul] using
    (((Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const Complex.I)).comp_ofReal)

private theorem faceTorus_derivative (e : ℂ) (r : ℝ) (v : ℂ) :
    fderiv ℝ (rightFaceTorus e r) 0 v =
      ((r*v.re) • (e*Complex.I),(ThreeStageMeridian.faceRadius*v.im) • (e*Complex.I)) := by
  have D : HasDerivAt (fun t : ℝ => e*(Circle.exp t : ℂ)) (e*Complex.I) 0 := by
    simpa only [Circle.exp_zero,Circle.coe_one,one_mul] using (circleDerivative 0).const_mul e
  have h₁ := (D.const_smul r).hasFDerivAt.comp (0 : ℂ) Complex.reCLM.hasFDerivAt
  have h₂ := (D.const_smul ThreeStageMeridian.faceRadius).hasFDerivAt.comp
    (0 : ℂ) Complex.imCLM.hasFDerivAt
  have H : HasFDerivAt (rightFaceTorus e r) _ 0 := h₁.prodMk h₂
  rw [H.fderiv]
  apply Prod.ext
  · change v.re • (r • (e*Complex.I)) = _
    rw [smul_smul,mul_comm v.re r]
  · change v.im • (ThreeStageMeridian.faceRadius • (e*Complex.I)) = _
    rw [smul_smul,mul_comm v.im ThreeStageMeridian.faceRadius]

theorem rightFace_models_meet (e : ℂ) {u : ℝ} (hu : u ≤ 1) :
    rightFaceSheet e ⟨u,inwardContactOffset u⟩ = rightFaceTorus e (u*normalRadius) 0 := by
  have hp : u*normalRadius+(2-u)*inwardContactOffset u = ThreeStageMeridian.faceRadius :=
    (radialContact_iff hu).2 rfl
  change ((u*normalRadius) • e,(u*normalRadius+(2-u)*inwardContactOffset u) • e) =
    ((u*normalRadius) • (e*(Circle.exp 0 : ℂ)),
      ThreeStageMeridian.faceRadius • (e*(Circle.exp 0 : ℂ)))
  rw [hp]
  simp [Circle.exp_zero]

/-- The right-face annulus and the inward torus have complementary tangent
planes in the explicit signed plumbing coordinates. -/
theorem rightFace_transverse (b : Bool) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    let e := (Circle.exp (rightArmAngle b) : ℂ)
    Function.Injective ((fderiv ℝ (rightFaceSheet e) ⟨u,inwardContactOffset u⟩).coprod
      (fderiv ℝ (rightFaceTorus e (u*normalRadius)) 0)) := by
  let e := (Circle.exp (rightArmAngle b) : ℂ)
  let x := inwardContactOffset u
  change Function.Injective ((fderiv ℝ (rightFaceSheet e) ⟨u,x⟩).coprod
    (fderiv ℝ (rightFaceTorus e (u*normalRadius)) 0))
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,w⟩ h
  change fderiv ℝ (rightFaceSheet e) ⟨u,x⟩ v +
    fderiv ℝ (rightFaceTorus e (u*normalRadius)) 0 w = 0 at h
  rw [faceSheet_derivative,faceTorus_derivative] at h
  have h₁ := congrArg (fun z : FourSpace => z.1) h
  have h₂ := congrArg (fun z : FourSpace => z.2) h
  have he : e ≠ 0 := Circle.coe_ne_zero _
  have hp : (((normalRadius*v.re : ℝ) : ℂ) + ((u*normalRadius*w.re : ℝ) : ℂ)*Complex.I) * e = 0 ∧
      ((((normalRadius-x)*v.re+(2-u)*v.im : ℝ) : ℂ) +
        ((ThreeStageMeridian.faceRadius*w.im : ℝ) : ℂ)*Complex.I) * e = 0 := by
    constructor
    · change (normalRadius*v.re) • e + (u*normalRadius*w.re) • (e*Complex.I) = 0 at h₁
      convert h₁ using 1
      simp only [Complex.real_smul]
      ring
    · change ((normalRadius-x)*v.re+(2-u)*v.im) • e +
        (ThreeStageMeridian.faceRadius*w.im) • (e*Complex.I) = 0 at h₂
      convert h₂ using 1
      simp only [Complex.real_smul]
      ring
  obtain ⟨hv,hv',hw,hw'⟩ := radial_angular_independent e he u x hu hu' v.re v.im w.re w.im hp
  exact Prod.ext (Complex.ext hv hv') (Complex.ext hw hw')

end Poincare4D.Row34R31
