import FlatDifferential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

theorem reading_apply (p : Plane) (w : Four) : reading p w =
  (Real.cos (angle p.1)*w 1-Real.sin (angle p.1)*w 2-p.2*(2*Real.pi*deriv flatTime p.1)*w 0,
   w 3+p.2*(2*Real.pi*deriv flatTime p.1)*Real.cos (angle p.1)/2*w 0-
   (2*p.2-Real.sin (angle p.1)/2)*(Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2)) := by
  simp [reading]
  ring

theorem reading_columns (p : Plane) : reading p (n1 p)=(1,0) ∧ reading p e3=(0,1) := by
  have ht := Real.sin_sq_add_cos_sq (angle p.1)
  constructor
  · rw [reading_apply]; simp only [n1,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,Matrix.cons_val_fin_one,Matrix.head_cons,Matrix.tail_cons]
    ext <;> dsimp <;> nlinarith [ht]
  · rw [reading_apply]; simp [e3]

theorem reading_e1 (p : Plane) : reading p e1=
    (Real.cos (angle p.1),Real.sin (angle p.1)^2/2-2*p.2*Real.sin (angle p.1)) := by
  rw [reading_apply]; ext <;> simp [e1] <;> ring

theorem actual_decomposition (p : Plane) (w : Four) :
    w = w 0 • (fderiv ℝ flatStrip p (1,0)) +
      (Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2) • (fderiv ℝ flatStrip p (0,1)) +
      (reading p w).1 • n1 p + (reading p w).2 • e3 := by
  rw [flat_fderiv,flat_fderiv,reading_apply]
  have ht := Real.sin_sq_add_cos_sq (angle p.1)
  ext i
  fin_cases i <;> simp [n1,e3,smul_eq_mul]
  · linear_combination -(w 1)*ht
  · linear_combination -(w 2)*ht
  · ring

theorem reading_derivative (p z : Plane) : reading p (fderiv ℝ flatStrip p z)=0 := by
  rw [reading_apply,flat_fderiv]
  have ht := Real.sin_sq_add_cos_sq (angle p.1)
  ext <;> dsimp
  · linear_combination (2*Real.pi*deriv flatTime p.1*p.2*z.1)*ht
  · linear_combination -((2*p.2-Real.sin (angle p.1)/2)*z.2)*ht

theorem reading_kernel (p : Plane) : (reading p).ker=(fderiv ℝ flatStrip p).range := by
  ext w
  constructor
  · intro hw
    have hzero : reading p w=0 := hw
    refine ⟨(w 0,Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2),?_⟩
    have hd := actual_decomposition p w
    rw [hzero] at hd
    simp only [Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero] at hd
    have hp : (w 0,Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2) =
        w 0 • ((1,0) : Plane) + (Real.sin (angle p.1)*w 1+Real.cos (angle p.1)*w 2) • ((0,1) : Plane) := by
      ext <;> simp
    rw [hp,map_add,map_smul,map_smul]
    exact hd.symm
  · rintro ⟨z,rfl⟩
    exact reading_derivative p z

theorem reading_surjective (p : Plane) : Surjective (reading p) := by
  rintro ⟨a,b⟩
  refine ⟨a • n1 p+b • e3,?_⟩
  simp only [map_add,map_smul,(reading_columns p).1,(reading_columns p).2]
  ext <;> simp

theorem derivative_range_closed (p : Plane) : IsClosed ((fderiv ℝ flatStrip p).range : Set Four) :=
  (fderiv ℝ flatStrip p).range.closed_of_finiteDimensional

def quotientReading (p : Plane) : Q p →L[ℝ] Plane :=
  (fderiv ℝ flatStrip p).range.liftQL (reading p) (le_of_eq (reading_kernel p).symm)

@[simp] theorem quotientReading_mk (p : Plane) (w : Four) :
    quotientReading p (Submodule.Quotient.mk w)=reading p w := rfl

theorem quotientReading_bijective (p : Plane) : Bijective (quotientReading p) := by
  constructor
  · apply (quotientReading p).toLinearMap.ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro w
    change reading p w=0 ↔ (Submodule.Quotient.mk w : Q p)=0
    rw [Submodule.Quotient.mk_eq_zero,←reading_kernel]
    rfl
  · intro y
    obtain ⟨w,hw⟩ := reading_surjective p y
    exact ⟨Submodule.Quotient.mk w,hw⟩

def quotientEquiv (p : Plane) : Q p ≃L[ℝ] Plane := by
  letI : IsClosed ((fderiv ℝ flatStrip p).range : Set Four) := derivative_range_closed p
  exact (LinearEquiv.ofBijective (quotientReading p).toLinearMap (quotientReading_bijective p)).toContinuousLinearEquiv

@[simp] theorem quotientEquiv_mk (p : Plane) (w : Four) :
    quotientEquiv p (Submodule.Quotient.mk w)=reading p w := rfl

theorem reading_joint_continuous : Continuous (fun p : Plane × Four => reading p.1 p.2) := by
  have hd : Continuous (deriv flatTime) := flatTime_smooth.continuous_deriv (by simp)
  simp only [reading_apply]
  fun_prop

end Poincare4D.EndpointFlatTwistStrip
