import WholePatchTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualWholePatchQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding

def e0 : Four := ![1,0,0,0]
def poleVector (a b d n : ℝ) : Four := ![0,a,b,n+d]
def poleFunctional (a b d n : ℝ) : Four→L[ℝ]ℝ :=
  (1/(n*(n+d))) • (a • ContinuousLinearMap.proj 1+
    b • ContinuousLinearMap.proj 2+(n+d) • ContinuousLinearMap.proj 3)
def reflect (a b d n : ℝ) : Four→L[ℝ]Four :=
  ContinuousLinearMap.id ℝ Four-(poleFunctional a b d n).smulRight (poleVector a b d n)

theorem pole_self (a b d n : ℝ) (hn : 0<n) (hh : 0<n+d) (hs : n^2=a^2+b^2+d^2) :
    poleFunctional a b d n (poleVector a b d n)=2 := by
  simp [poleFunctional,poleVector]
  field_simp
  nlinarith

theorem reflect_involutive (a b d n : ℝ) (hn : 0<n) (hh : 0<n+d) (hs : n^2=a^2+b^2+d^2) :
    Involutive (reflect a b d n) := by
  intro w
  change w-poleFunctional a b d n w • poleVector a b d n-
    poleFunctional a b d n (w-poleFunctional a b d n w • poleVector a b d n) • poleVector a b d n=w
  rw [map_sub,map_smul,pole_self a b d n hn hh hs]
  module

theorem reflect_vertical (a b d n : ℝ) (hn : 0<n) (hh : 0<n+d) (hs : n^2=a^2+b^2+d^2) :
    reflect a b d n ![0,a,b,d]= -n • ClosedBoundaryTwistPatch.e3 := by
  have he : poleFunctional a b d n ![0,a,b,d]=1 := by
    simp [poleFunctional]
    field_simp
    nlinarith
  change ![0,a,b,d]-poleFunctional a b d n ![0,a,b,d] • poleVector a b d n= _
  rw [he,one_smul]
  ext i; fin_cases i <;> simp [poleVector,ClosedBoundaryTwistPatch.e3] <;> ring

theorem reflect_zero (a b d n : ℝ) (w : Four) : reflect a b d n w 0=w 0 := by simp [reflect,poleVector]
theorem reflect_e0 (a b d n : ℝ) : reflect a b d n e0=e0 := by simp [reflect,poleFunctional,e0]

def shear (q : Plane) : Four→L[ℝ]Four :=
  ContinuousLinearMap.id ℝ Four-(ContinuousLinearMap.proj 0).smulRight (uColumn q-e0)
def unshear (q : Plane) : Four→L[ℝ]Four :=
  ContinuousLinearMap.id ℝ Four+(ContinuousLinearMap.proj 0).smulRight (uColumn q-e0)

theorem shear_zero (q : Plane) (w : Four) : shear q w 0=w 0 := by
  change w 0-w 0*(uColumn q 0-e0 0)=w 0
  rw [u_zero]; norm_num [e0]
theorem shear_inverse (q : Plane) (w : Four) : unshear q (shear q w)=w := by
  change shear q w+(shear q w) 0 • (uColumn q-e0)=w
  rw [shear_zero]
  change w-w 0 • (uColumn q-e0)+w 0 • (uColumn q-e0)=w
  module

theorem unshear_inverse (q : Plane) (w : Four) : shear q (unshear q w)=w := by
  have hz : unshear q w 0=w 0 := by
    change w 0+w 0*(uColumn q 0-e0 0)=w 0
    rw [u_zero]; norm_num [e0]
  change unshear q w-(unshear q w) 0 • (uColumn q-e0)=w
  rw [hz]
  change w+w 0 • (uColumn q-e0)-w 0 • (uColumn q-e0)=w
  module

theorem shear_injective (q : Plane) : Injective (shear q) := by
  intro w z h
  simpa only [shear_inverse] using congrArg (unshear q) h

theorem shear_surjective (q : Plane) : Surjective (shear q) := fun w=>⟨unshear q w,unshear_inverse q w⟩
theorem shear_u (q : Plane) : shear q (uColumn q)=e0 := by
  change uColumn q-uColumn q 0 • (uColumn q-e0)=e0
  rw [u_zero,one_smul]
  module
theorem shear_v (q : Plane) : shear q (vColumn q)=vColumn q := by
  change vColumn q-vColumn q 0 • (uColumn q-e0)=vColumn q
  rw [v_zero,zero_smul,sub_zero]

end Poincare4D.ActualWholePatchQuotient
