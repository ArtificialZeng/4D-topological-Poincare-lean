import NativeNegativeDualStrip
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeNegativeDualTargets NativeNegativeDualCharts

open NativeNegativeDualChartCheckpoint NativeNegativeDualCoordinates

open NativeNegativeDualStrip
variable (hM : MorseStrip fiveModel g a b) (D : GradientLikeStrip fiveModel g a b crit)
  (F : RelativeGradientFlow D)

theorem nativeField_neg : toNativeField (reversedStrip hM D).V=fun x=>-toNativeField D.V x := by
  funext x
  change mfderiv fiveModel nativeModel (modelChange U).symm x (-D.V x)=
    -mfderiv fiveModel nativeModel (modelChange U).symm x (D.V x)
  exact map_neg _ _

theorem native_support_neg : tsupport (toNativeField (reversedStrip hM D).V)=tsupport (toNativeField D.V) := by
  apply congrArg closure
  ext x
  change (toNativeField (reversedStrip hM D).V x≠0) ↔ toNativeField D.V x≠0
  rw [congrFun (nativeField_neg hM D) x]
  exact neg_ne_zero

/-- All ten actual native/five flow fields are transported, with the literal
point function t,x ↦ F.flow(-t)x. No flow-existence or boundaryless replacement. -/
def reversedFlow : RelativeGradientFlow (reversedStrip hM D) where
  flow := fun t x=>F.flow (-t) x
  initial := fun x=>by simpa only [neg_zero] using F.initial x
  integral := by
    intro x
    change IsMIntegralCurve (fun t=>F.flow (-t) x) (fun x=>-D.V x)
    have hc := IsMIntegralCurve.comp_mul (I:=fiveModel) (F.integral x) (-1:ℝ)
    have hcurve : ((fun t=>F.flow t x) ∘ fun t : ℝ=>t*(-1))=(fun t=>F.flow (-t) x) := by
      funext t
      simp only [Function.comp_apply,mul_neg,mul_one]
    change IsMIntegralCurve _ (fun z=>(-1:ℝ) • D.V z) at hc
    have hfield : (fun z=>(-1:ℝ) • D.V z)=(fun z=>-D.V z) := by
      funext z
      exact neg_one_smul ℝ (D.V z)
    rw [hcurve,hfield] at hc
    exact hc
  native_integral := by
    intro x
    rw [nativeField_neg hM D]
    have hc := IsMIntegralCurve.comp_mul (I:=nativeModel) (F.native_integral x) (-1:ℝ)
    have hcurve : ((fun t=>F.flow t x) ∘ fun t : ℝ=>t*(-1))=(fun t=>F.flow (-t) x) := by
      funext t
      simp only [Function.comp_apply,mul_neg,mul_one]
    change IsMIntegralCurve _ (fun z=>(-1:ℝ) • toNativeField D.V z) at hc
    have hfield : (fun z=>(-1:ℝ) • toNativeField D.V z)=(fun z=>-toNativeField D.V z) := by
      funext z
      exact neg_one_smul ℝ (toNativeField D.V z)
    rw [hcurve,hfield] at hc
    exact hc
  add := fun x s t=>by simpa only [neg_add] using F.add x (-s) (-t)
  smooth := F.smooth.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  native_smooth := F.native_smooth.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  ends := fun x t=>F.ends x (-t)
  support := by
    intro x t
    rw [native_support_neg hM D]
    exact F.support x (-t)
  stationary := by
    intro x hx t
    rw [native_support_neg hM D] at hx
    exact F.stationary x hx (-t)

@[simp] theorem reversedFlow_apply (t : ℝ) (x : CappedCylinder (U:Set P)) :
    (reversedFlow hM D F).flow t x=F.flow (-t) x := rfl

end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualFlow
