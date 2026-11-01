import OriginalRepairedOldChoice
import MarkedBoundaryFrameMain
import MixedSourceGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalRepairedCapApplication
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalProtectedFieldEuler
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction
open ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualUnitCapTorusAngularExtension ActualWhitneyBoundaryFraming

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Honest old-cap feeds only, before any new hc-dependent framing or repair. -/
structure OriginalRepairedOldFeeds (cap g : ℂ → X)
    (C : Set ℂ) (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) (aOld : ℝ) : Prop where
  positive : 0 < aOld
  smooth : ContMDiff IPlane JFour ∞ cap
  rank : ∀ z∈disk,Injective (mfderiv IPlane JFour cap z)
  physical_interior : ∀ z : ℂ,JFour.IsInteriorPoint (cap z)
  collar : ∀ z : ℂ,|‖z‖-1|<aOld/2 → cap z=c (z,beta)
  native : NativeCapLedger cap g C
  mixed_interior : ∀ x∈disk,∀ y∈C,cap x=g y → x∈interior disk ∧ y∈interior C
  anchor_clear : ∀ u : Circle,cap (u : ℂ)∉g '' C

end Poincare4D.ActualOriginalRepairedCapApplication
