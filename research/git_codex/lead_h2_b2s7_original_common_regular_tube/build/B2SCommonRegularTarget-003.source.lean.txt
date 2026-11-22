import B2SOriginalLowerModelTube
import B2SOriginalUpperModelRegularValue

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- Good room for the original regular motion. The carrier clearance and
the two literal closed small balls both matter. -/
def commonRegularRoom (C : NativePair S) : Set (W U) :=
  (originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b) \ C.strip.closedSmallBalls

def commonRegularSection (_C : NativePair S) (c : ℝ) (V : Set (W U)) : Set (W U) :=
  V ∩ S.f ⁻¹' {c}

def commonRegularMove (C : NativePair S) (c s : ℝ) (y : W U) : W U :=
  C.flow.flow (c - s) y

def commonRegularDomain (C : NativePair S) {X : OneCrossing C}
    (L : OriginalLowerModelTube X) (H : OriginalUpperModelTube X) (V : Set (W U)) : Set (W U) :=
  (lowerModelDomain C L.sectionData.cp L.sectionData.ρ ∩ upperModelDomain C H.cq H.ρ) ∩
    (C.flow.π L.sectionData.cp) ⁻¹' V

/-- A common tube anchored at the actual lower orbit section. The closed
time product controls all admitted trajectories, including the cut faces. -/
structure OriginalCommonRegularTube (X : OneCrossing C) where
  lower : OriginalLowerModelTube X
  upper : OriginalUpperModelTube X
  cut_order : upper.τ < lower.sectionData.τ
  height_order : lower.sectionData.cp < upper.cq
  time_gap : lower.sectionData.τ - upper.τ = upper.cq - lower.sectionData.cp
  V : Set (W U)
  open_V : IsOpen V
  orbit_in_V : X.gamma lower.sectionData.τ ∈ V
  compact_V : IsCompact (closure V)
  stays : ∀ y ∈ closure V, ∀ s ∈ Icc lower.sectionData.cp upper.cq,
    commonRegularMove C lower.sectionData.cp s y ∈ commonRegularRoom C
  move_height : ∀ y ∈ commonRegularSection C lower.sectionData.cp V,
    ∀ s ∈ Icc lower.sectionData.cp upper.cq, S.f (commonRegularMove C lower.sectionData.cp s y) = s
  open_tube : IsOpen (commonRegularDomain C lower upper V)
  center : ∀ s ∈ Ioo lower.sectionData.cp upper.cq,
    commonRegularMove C lower.sectionData.cp s (X.gamma lower.sectionData.τ) ∈
      commonRegularDomain C lower upper V
  move_mem : ∀ y ∈ commonRegularSection C lower.sectionData.cp V,
    ∀ s ∈ Ioo lower.sectionData.cp upper.cq,
      commonRegularMove C lower.sectionData.cp s y ∈ commonRegularDomain C lower upper V
  project_p : ∀ x ∈ commonRegularDomain C lower upper V,
    C.flow.π lower.sectionData.cp x ∈ commonRegularSection C lower.sectionData.cp V
  inverse_p : ∀ x ∈ commonRegularDomain C lower upper V,
    commonRegularMove C lower.sectionData.cp (S.f x) (C.flow.π lower.sectionData.cp x) = x
  project_move : ∀ y ∈ commonRegularSection C lower.sectionData.cp V,
    ∀ s ∈ Icc lower.sectionData.cp upper.cq,
      C.flow.π lower.sectionData.cp (commonRegularMove C lower.sectionData.cp s y) = y ∧
      C.flow.π upper.cq (commonRegularMove C lower.sectionData.cp s y) =
        commonRegularMove C lower.sectionData.cp upper.cq y

end Poincare4D.B2S
