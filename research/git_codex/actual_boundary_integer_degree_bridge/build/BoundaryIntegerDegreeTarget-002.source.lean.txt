import PuncturedWinding
import Poincare4D.CircleDegreeWinding

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualBoundaryIntegerDegreeBridge
open Set Function Metric Topology
open ActualIntegerFramingObstruction
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

/-- The original function evaluated on its true radius-r boundary; no phase
or model loop is substituted for the actual nonzero value. -/
def boundaryLoop {r : ℝ} {f : ℂ → ℂ} (hr : 0<r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z∈sphere 0 r,f z≠0) :
    C(Circle,Punctured) where
  toFun u := ⟨f (r • (u:ℂ)), hb _ (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one])⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun u : Circle => r • (u:ℂ)) := by fun_prop
    exact hf.comp_continuous hc (by
      intro u
      apply mem_closedBall_zero_iff.mpr
      rw [norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one])

def turnWindingNativeTarget : Prop :=
  ∀ g : C(Turns,Turns), turnWinding g=
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦turnLoopPath g⟧)

def boundaryWindingIntegerTarget : Prop :=
  ∀ (r : ℝ) (f : ℂ → ℂ) (hr : 0<r)
    (hf : ContinuousOn f (closedBall 0 r)) (hb : ∀ z∈sphere 0 r,f z≠0),
    ComplexBoundaryDegree.boundaryWinding hr hf hb=integerWinding (boundaryLoop hr hf hb)

/-- Finite regular actual zeros, with their literal real derivative signs.
This identifies the existing actual degree convention with the obstruction
integer; it does not claim a field exists or this integer is zero. -/
def normalIndexIntegerTarget : Prop :=
  ∀ (r : ℝ) (f : ℂ → ℂ) (hr : 0<r)
    (hf : ContinuousOn f (closedBall 0 r))
    (_hfinite : (ComplexNormalIndex.zeroSet r f).Finite)
    (hb : ∀ z∈sphere 0 r,f z≠0)
    (_hd : ∀ z∈ComplexNormalIndex.zeroSet r f,DifferentiableAt ℝ f z)
    (_hdet : ∀ z∈ComplexNormalIndex.zeroSet r f,(fderiv ℝ f z).toLinearMap.det≠0),
      ComplexNormalIndex.normalIndex r f=integerWinding (boundaryLoop hr hf hb)

end Poincare4D.ActualBoundaryIntegerDegreeBridge
#print axioms Poincare4D.ActualBoundaryIntegerDegreeBridge.turnWindingNativeTarget
#print axioms Poincare4D.ActualBoundaryIntegerDegreeBridge.boundaryWindingIntegerTarget
#print axioms Poincare4D.ActualBoundaryIntegerDegreeBridge.normalIndexIntegerTarget
