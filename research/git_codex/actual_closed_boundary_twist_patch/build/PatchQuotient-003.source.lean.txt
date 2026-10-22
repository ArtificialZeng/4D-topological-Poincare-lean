import PatchNormalZero
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.Module.FiniteDimension
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

theorem u_zero (q : Plane) : uColumn q 0=1 := by simp [uColumn,patch_fderiv]
theorem v_zero (q : Plane) : vColumn q 0=0 := by simp [vColumn,patch_fderiv]
theorem column_decomposition (q w : Plane) : fderiv ℝ completePatch q w=w.1 • uColumn q+w.2 • vColumn q := by
  rw [patch_fderiv]
  ext i
  fin_cases i <;> simp [uColumn,vColumn,patch_fderiv] <;> ring

theorem v_one (q : Plane) : vColumn q 1=aCoeff q := rfl
theorem v_two (q : Plane) : vColumn q 2=bCoeff q := rfl
theorem v_three (q : Plane) : vColumn q 3=dCoeff q := rfl

theorem reading_apply (q : Plane) (w : Four) : reading q w=
    (w 2-w 0*uColumn q 2-(bCoeff q/aCoeff q)*(w 1-w 0*uColumn q 1),
      w 3-w 0*uColumn q 3-(dCoeff q/aCoeff q)*(w 1-w 0*uColumn q 1)) := by
  simp [reading,smul_eq_mul,mul_comm]

theorem reading_u (q : Plane) : reading q (uColumn q)=0 := by rw [reading_apply];simp [u_zero]
theorem reading_v (q : Plane) (ha : aCoeff q≠0) : reading q (vColumn q)=0 := by
  rw [reading_apply]
  simp [v_zero,v_one,v_two,v_three,ha]
theorem reading_e2 (q : Plane) : reading q e2=(1,0) := by simp [reading_apply,e2]
theorem reading_e3 (q : Plane) : reading q e3=(0,1) := by simp [reading_apply,e3]
theorem reading_e1 (q : Plane) : reading q e1=sectionReading q := by simp [reading_apply,e1,sectionReading,neg_div]

theorem actual_decomposition (q : Plane) (ha : aCoeff q≠0) (w : Four) :
    w=w 0 • uColumn q+((w 1-w 0*uColumn q 1)/aCoeff q) • vColumn q+
      (reading q w).1 • e2+(reading q w).2 • e3 := by
  funext i
  change w i=w 0*uColumn q i+((w 1-w 0*uColumn q 1)/aCoeff q)*vColumn q i+
    (reading q w).1*e2 i+(reading q w).2*e3 i
  fin_cases i <;> simp [reading_apply,e2,e3,u_zero,v_zero,v_one,v_two,v_three]
  all_goals field_simp [ha]
  all_goals ring

theorem reading_kernel (q : Plane) (ha : aCoeff q≠0) : (reading q).ker=(fderiv ℝ completePatch q).range := by
  ext w
  constructor
  · intro hw
    have hz : reading q w=0 := hw
    refine ⟨(w 0,(w 1-w 0*uColumn q 1)/aCoeff q),?_⟩
    change fderiv ℝ completePatch q (w 0,(w 1-w 0*uColumn q 1)/aCoeff q)=w
    rw [column_decomposition]
    have he := actual_decomposition q ha w
    simpa [hz] using he.symm
  · rintro ⟨w,rfl⟩
    change reading q (fderiv ℝ completePatch q w)=0
    rw [column_decomposition,map_add,map_smul,map_smul,reading_u,reading_v q ha]
    simp

theorem reading_surjective (q : Plane) : Surjective (reading q) := by
  rintro ⟨x,y⟩
  refine ⟨x • e2+y • e3,?_⟩
  rw [map_add,map_smul,map_smul,reading_e2,reading_e3]
  simp

end Poincare4D.ClosedBoundaryTwistPatch
