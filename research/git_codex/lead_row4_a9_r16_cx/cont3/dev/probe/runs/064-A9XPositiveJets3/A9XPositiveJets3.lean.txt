import A9XPositiveIncidence3
import A9XNegativeModel3

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContDiff
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (childCount)
open Thm51Rows34 Thm51Rows34.R2

def positiveCoreModel (z : ℂ) : FourSpace :=
  ((z.re * normalRadius) • Complex.I,
    (z.re * normalRadius + (2-z.re)*z.im) • Complex.I)

def pinnedCoreMeetParameter : ℂ := ⟨3/4,3/40⟩

def pinnedTorusModel (z : ℂ) : FourSpace :=
  ((3 / 32 : ℝ) • (Complex.I * (Circle.exp z.re : ℂ)),
    (3 / 16 : ℝ) • (Complex.I * (Circle.exp z.im : ℂ)))

theorem positiveCoreModel_literal (z : ℂ)
    (ht : z.re ∈ Ioo (0 : ℝ) 1) (hℓ : z.im ∈ Ioo (0 : ℝ) BoundaryPeriodicLocal.gap)
    (hx : unscaleGenerator (positiveCoreModel z) ∈ strictStrip) :
    ∃ w : Plane, (actualExtendedCore unaryTower unaryPort w).val =
      strictStageRead unaryPort ⟨unscaleGenerator (positiveCoreModel z),hx⟩ := by
  let u : unitInterval := ⟨z.re,ht.1.le,ht.2.le⟩
  have hl : z.im ∈ Icc (BoundaryPeriodicLocal.leftParameter false)
      (BoundaryPeriodicLocal.rightParameter false) := by
    change -BoundaryPeriodicLocal.gap ≤ z.im ∧ z.im ≤ BoundaryPeriodicLocal.gap
    exact ⟨(neg_nonpos.mpr BoundaryPeriodicLocal.gap_pos.le).trans hℓ.1.le,hℓ.2.le⟩
  let t := generatorTimeAt false z.im hl
  let q := (FiniteOuterCoordinates.circleCoordinate (childCount unaryTower 1 unaryPort)).symm
    (generatorLocalPhase t)
  obtain ⟨w,hw⟩ := actualExtendedCore_contains_cylinder unaryTower unaryPort q u ht.1
  refine ⟨w,hw.trans (generator_stage_native unaryPort t u ⟨_,hx⟩ ?_)⟩
  rw [stripScaling_unscaleGenerator]
  change positiveCoreModel z = generatorLocalFlowCoords false (generatorTimeAt false z.im hl) u
  rw [positiveSecondArm_flow _ hℓ.1.le hl,circleExp_halfPi]
  rfl

theorem pinnedTorusModel_literal (z : ℂ) :
    let e : S1 := Circle.exp (Real.pi/2)
    stripScaling ((strictNativeChart unaryPort).symm
      (A9A.inwardTorus unaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds
        unaryPort (inwardTorusParam (e,e) z)).val.val) = pinnedTorusModel z := by
  let e : S1 := Circle.exp (Real.pi/2)
  let q := inwardTorusParam (e,e) z
  change stripScaling ((strictNativeChart unaryPort).symm
    (A9A.inwardTorus unaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds
      unaryPort q).val.val) = pinnedTorusModel z
  have h₁ := mem_sphere_zero_iff_norm.mp q.1.property
  have h₂ := mem_sphere_zero_iff_norm.mp q.2.property
  let x : strictStrip := ⟨((3/4 : ℝ) • (q.1 : ℂ),(q.2 : ℂ)),by
    change ‖(3/4 : ℝ) • (q.1 : ℂ)‖ < 1 ∧ ‖(q.2 : ℂ)‖ < 4/3 ∧
      (3/4 : ℝ) • (q.1 : ℂ) ≠ 0 ∧ (q.2 : ℂ) ≠ 0
    rw [norm_smul,h₁,h₂]
    exact ⟨by norm_num,by norm_num,smul_ne_zero (by norm_num) (Circle.coe_ne_zero q.1),
      Circle.coe_ne_zero q.2⟩⟩
  change stripScaling ((strictNativeChart unaryPort).symm (strictNative unaryPort x)) = _
  rw [strictNativeChart_inverse]
  have hq₁ : (q.1 : ℂ) = Complex.I * (Circle.exp z.re : ℂ) := by
    change ((inwardTorusParam (e,e) z).1 : ℂ) = _
    rw [inwardTorusParam_eval]
    change (e : ℂ) * (Circle.exp z.re : ℂ) = _
    rw [show (e : ℂ) = Complex.I from circleExp_halfPi]
  have hq₂ : (q.2 : ℂ) = Complex.I * (Circle.exp z.im : ℂ) := by
    change ((inwardTorusParam (e,e) z).2 : ℂ) = _
    rw [inwardTorusParam_eval]
    change (e : ℂ) * (Circle.exp z.im : ℂ) = _
    rw [show (e : ℂ) = Complex.I from circleExp_halfPi]
  apply Prod.ext
  · change normalRadius • ((3/4 : ℝ) • (q.1 : ℂ)) =
      (3/32 : ℝ) • (Complex.I * (Circle.exp z.re : ℂ))
    rw [hq₁,smul_smul,show normalRadius * (3/4) = (3/32 : ℝ) by norm_num [normalRadius]]
  · change ThreeStageMeridian.faceRadius • (q.2 : ℂ) =
      (3/16 : ℝ) • (Complex.I * (Circle.exp z.im : ℂ))
    rw [hq₂,show ThreeStageMeridian.faceRadius = (3/16 : ℝ) by
      norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,
        GlobalSelfPlumbing.portRadius]]

theorem pinnedLocalModels_meet :
    pinnedTorusModel 0 = positiveCoreModel pinnedCoreMeetParameter := by
  unfold pinnedTorusModel positiveCoreModel pinnedCoreMeetParameter
  norm_num [normalRadius,Circle.exp_zero]

private theorem pinned_core_derivative (v : ℂ) :
    fderiv ℝ positiveCoreModel pinnedCoreMeetParameter v =
      ((v.re / 8 : ℝ) • Complex.I,(v.re / 20 + (5 / 4)*v.im : ℝ) • Complex.I) := by
  let p := pinnedCoreMeetParameter
  let A := Complex.reCLM
  let B := Complex.imCLM
  have hA : HasFDerivAt (fun x : ℂ => x.re) A p := A.hasFDerivAt
  have hB : HasFDerivAt (fun x : ℂ => x.im) B p := B.hasFDerivAt
  have h₁ := hA.mul_const normalRadius
  have h₂ := (hA.const_sub 2).mul hB
  have hD := (h₁.smul_const Complex.I).prodMk ((h₁.add h₂).smul_const Complex.I)
  change fderiv ℝ positiveCoreModel p v = _
  have hmodel : HasFDerivAt positiveCoreModel _ p := hD
  rw [hmodel.fderiv]
  apply Prod.ext
  · change (normalRadius * v.re) • Complex.I = _
    congr 1
    unfold normalRadius
    ring
  · change (normalRadius * v.re + ((2-p.re)*v.im + p.im * (-v.re))) • Complex.I = _
    have hre : p.re = 3/4 := rfl
    have him : p.im = 3/40 := rfl
    rw [hre,him]
    congr 1
    unfold normalRadius
    ring

private theorem circleDerivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ)) ((Circle.exp x : ℂ) * Complex.I) x := by
  simpa only [Circle.coe_exp,id,Function.comp_def,one_mul] using
    (((Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const Complex.I)).comp_ofReal)

private theorem torus_factor_deriv :
    HasDerivAt (fun t : ℝ => Complex.I * (Circle.exp t : ℂ)) (-1) 0 := by
  simpa [Circle.exp_zero,Complex.I_mul_I] using (circleDerivative 0).const_mul Complex.I

private theorem pinned_torus_derivative (v : ℂ) :
    fderiv ℝ pinnedTorusModel 0 v =
      (((-(3 / 32 : ℝ) * v.re : ℝ) : ℂ),((-(3 / 16 : ℝ) * v.im : ℝ) : ℂ)) := by
  have h₁ := (torus_factor_deriv.const_smul (3 / 32 : ℝ)).hasFDerivAt.comp
    (0 : ℂ) Complex.reCLM.hasFDerivAt
  have h₂ := (torus_factor_deriv.const_smul (3 / 16 : ℝ)).hasFDerivAt.comp
    (0 : ℂ) Complex.imCLM.hasFDerivAt
  rw [(show HasFDerivAt pinnedTorusModel _ 0 from h₁.prodMk h₂).fderiv]
  apply Prod.ext
  · change v.re • ((3 / 32 : ℝ) • (-1 : ℂ)) = _
    rw [smul_smul]
    simp [Complex.real_smul]
    ring
  · change v.im • ((3 / 16 : ℝ) • (-1 : ℂ)) = _
    rw [smul_smul]
    simp [Complex.real_smul]
    ring

/-- The torus and the actual positive generator cylinder have complementary
tangent planes in their common native window. -/
theorem pinnedLocalJets_transverse :
    Function.Injective ((fderiv ℝ pinnedTorusModel 0).coprod
      (fderiv ℝ positiveCoreModel pinnedCoreMeetParameter)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨z,w⟩ h
  change fderiv ℝ pinnedTorusModel 0 z + fderiv ℝ positiveCoreModel pinnedCoreMeetParameter w = 0 at h
  rw [pinned_torus_derivative,pinned_core_derivative] at h
  have e₁ := congrArg (fun a : FourSpace => a.1.re) h
  have e₂ := congrArg (fun a : FourSpace => a.2.re) h
  have e₃ := congrArg (fun a : FourSpace => a.1.im) h
  have e₄ := congrArg (fun a : FourSpace => a.2.im) h
  simp [Complex.add_re,Complex.add_im] at e₁ e₂ e₃ e₄
  have hz : z = 0 := Complex.ext (by simpa using e₁) (by simpa using e₂)
  have hw : w = 0 := Complex.ext (by simpa using e₃) (by simpa using (show w.im = 0 by linarith))
  exact Prod.ext hz hw

end Poincare4D.A9X
