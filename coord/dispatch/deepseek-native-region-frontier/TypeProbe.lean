import NativeGlobalRelative

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeRegionContainment
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualEndRoundingPatch EndLocalRounding
open ActualThreeStratumJointPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

#print Poincare4D.EndLocalRounding.endRegion
#check @Poincare4D.ActualBoundedEndPair.nativeBottomPoint
#check @Poincare4D.ActualBoundedEndPair.nativeTopPoint
example (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) : z.val.1 = z.1.1 := rfl
example (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) : z.val.2 = z.1.2 := rfl
example (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) :
    0 ≤ z.val.2 ∧ morseNorm 4 z.val.1^2+2*z.val.2 ≤ (A.qB p).R₂^2 := z.property
example (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : EndLocalRounding.endRegion 4 (A.qB p).R₂) :
    nativeBottomPoint A p z = nativeBottomPoint A p z := rfl
end Poincare4D.ActualNativeRegionContainment
