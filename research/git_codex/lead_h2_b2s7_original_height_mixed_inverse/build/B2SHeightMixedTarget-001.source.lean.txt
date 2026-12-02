import B2SOriginalMixedSpan
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

abbrev HeightMixedSpace (C : NativePair S) := ℝ × (LowerMixed C × UpperMixed C)

def heightMixed (x : W U) : HeightMixedSpace C :=
  (S.f x, lowerMixedRead B x, upperMixedRead B x)

def transportedKernelSpan (x : W U) : Prop :=
  ∀ v ∈ oldHeightKernel S x, ∃ l ∈ oldHeightKernel S x, ∃ r ∈ oldHeightKernel S x,
    (transportedMixedDifferential B x l).1 = 0 ∧
      (transportedMixedDifferential B x r).2 = 0 ∧ l + r = v

def commonCenter (s : ℝ) : W U :=
  commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)

def commonLowerPerp (x : W U) :=
  lowerPerp X B.lower.tail.T (lowerExtendedModelChart C B.cp x)

def commonUpperPerp (x : W U) :=
  qPerp (upperNativeChart C).hk (upperSectionDirection B.upper) (upperExtendedModelChart C B.cq x)

/-- Both perpendicular reads are controlled by the same mixed norm. -/
def PerpControlled (K : ℝ) (x : W U) : Prop :=
  ‖commonLowerPerp B x‖ ≤ K * ‖(heightMixed B x).2‖ ∧
    ‖commonUpperPerp B x‖ ≤ K * ‖(heightMixed B x).2‖

structure HeightMixedLocalInverse (x : W U) where
  chart : PartialDiffeomorph fiveModel 𝓘(ℝ, HeightMixedSpace C) (W U) (HeightMixedSpace C) ∞
  mem_source : x ∈ chart.source
  source_in_tube : chart.source ⊆ B.domain
  reads : EqOn chart (heightMixed B) chart.source

end Poincare4D.B2S
