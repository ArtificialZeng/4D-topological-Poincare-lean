import OriginalRepairedOldFeedsTarget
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

def originalRepairRoom (g : ℂ → X) (C : Set ℂ) : Set X :=
  JFour.interior X \ (g '' C)

/-- A small old-geometry interface, with actual M and actual integer data. -/
structure OriginalRepairedGeometryData (cap g : ℂ → X) (C : Set ℂ)
    (hc : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) where
  openRoom : IsOpen (originalRepairRoom g C)
  interiorRoom : ∀ x∈originalRepairRoom g C,JFour.IsInteriorPoint x
  clearRoom : Disjoint (originalRepairRoom g C) (g '' C)
  anchorRoom : ∀ u : Circle,cap (u : ℂ)∈originalRepairRoom g C
  M : MarkedBoundaryFrame cap c beta
  Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma

theorem original_repaired_geometry (cap g : ℂ → X) (C : Set ℂ)
    (hc : ContMDiff IPlane JFour ∞ cap)
    (hg : ContMDiff IPlane JFour ∞ g) (hC : IsCompact C)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) (aOld : ℝ)
    (old : OriginalRepairedOldFeeds cap g C c beta aOld)
    (hsource : ∀ u : Circle,((u : ℂ),beta)∈c.source) :
    Nonempty (OriginalRepairedGeometryData cap g C hc c beta) := by
  have hGClosed : IsClosed (g '' C) :=
    (hC.image_of_continuousOn hg.continuous.continuousOn).isClosed
  have hOpen : IsOpen (originalRepairRoom g C) :=
    (JFour.isOpen_interior (n := ∞) (by simp)).sdiff hGClosed
  obtain ⟨M⟩ := markedBoundaryFrameTarget_holds X cap hc c beta (aOld/2)
    (half_pos old.positive) old.collar hsource
  let Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma :=
    producedFramingData cap hc disk (isCompact_closedBall _ _) (Homeomorph.refl _)
      old.rank (fun z _ => old.physical_interior z) M.sigma
  exact ⟨{
    openRoom := hOpen
    interiorRoom := fun _ hx => hx.1
    clearRoom := disjoint_left.mpr (fun _ hx hy => hx.2 hy)
    anchorRoom := fun u => ⟨old.physical_interior _,old.anchor_clear u⟩
    M := M
    Dold := Dold }⟩

end Poincare4D.ActualOriginalRepairedCapApplication
#print axioms Poincare4D.ActualOriginalRepairedCapApplication.original_repaired_geometry
