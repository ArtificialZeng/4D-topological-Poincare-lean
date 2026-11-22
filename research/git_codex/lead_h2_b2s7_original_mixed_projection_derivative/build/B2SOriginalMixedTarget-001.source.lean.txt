import B2SCommonRegularField
import B2SProfileCalibration
import B2SOriginalLowerAxialLocus

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

abbrev LowerMixed (C : NativePair S) := EuclideanSpace ℝ (Fin (lowerChart C).k)
abbrev UpperMixed (C : NativePair S) := EuclideanSpace ℝ (Fin (5 - (upperNativeChart C).k))

/-- The literal first-order constraint of the old height. -/
def oldHeightKernel (S : MorseState D) (x : W U) : Submodule ℝ (TangentSpace fiveModel x) :=
  (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).toLinearMap.ker

def lowerMixedRead (x : W U) : LowerMixed C :=
  negPart (lowerChart C).hk (lowerExtendedModelChart C B.cp x)

def upperMixedRead (x : W U) : UpperMixed C :=
  posPart (upperNativeChart C).hk (upperExtendedModelChart C B.cq x)

def lowerSectionMixedRead (C : NativePair S) (y : W U) : LowerMixed C :=
  negPart (lowerChart C).hk ((lowerChart C).χ.symm y)

def upperSectionMixedRead (C : NativePair S) (y : W U) : UpperMixed C :=
  posPart (upperNativeChart C).hk ((upperNativeChart C).χ.symm y)

def mixedDifferential (x : W U) :
    TangentSpace fiveModel x →L[ℝ] LowerMixed C × UpperMixed C :=
  (mfderiv fiveModel 𝓘(ℝ,LowerMixed C) (lowerMixedRead B) x).prod
    (mfderiv fiveModel 𝓘(ℝ,UpperMixed C) (upperMixedRead B) x)

/-- Both section derivatives use the actual fixed-time flow from the base
point, with times computed from the old height at that point. -/
def transportedMixedDifferential (x : W U) :
    TangentSpace fiveModel x →L[ℝ] LowerMixed C × UpperMixed C :=
  ((mfderiv fiveModel 𝓘(ℝ,LowerMixed C) (lowerSectionMixedRead C) (C.flow.π B.cp x)).comp
    (mfderiv fiveModel fiveModel (C.flow.flow (S.f x - B.cp)) x)).prod
  ((mfderiv fiveModel 𝓘(ℝ,UpperMixed C) (upperSectionMixedRead C) (C.flow.π B.cq x)).comp
    (mfderiv fiveModel fiveModel (C.flow.flow (S.f x - B.cq)) x))

def lowerMixedScale (x : W U) : ℝ :=
  Real.sqrt ((B.cp - S.f C.p) / (S.f x - S.f C.p))

def upperMixedScale (x : W U) : ℝ :=
  Real.sqrt ((S.f C.q - B.cq) / (S.f C.q - S.f x))

def OriginalMixedRestriction (x : W U) : Prop :=
  ∀ v ∈ oldHeightKernel S x,
    mixedDifferential B x v =
      (lowerMixedScale B x • (transportedMixedDifferential B x v).1,
       upperMixedScale B x • (transportedMixedDifferential B x v).2)

def OriginalMixedKernelEquality (x : W U) : Prop :=
  oldHeightKernel S x ⊓ (mixedDifferential B x).toLinearMap.ker =
    oldHeightKernel S x ⊓ (transportedMixedDifferential B x).toLinearMap.ker

end Poincare4D.B2S
