import OriginalJointDataTarget
import ProtectedMidpointTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ActualOriginalCapFingerJointData
open ActualOriginalCapFingerInitialState
open ActualOriginalAccumulatedCapFingerStep
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualCollarImmersionBridge (planeCoordinates)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeWhitneyPipingWholeArcTube (nativeWholeArcTubeRead)
open ManifoldArcRealization (ArcModel ArcParameters arcSplit)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualCollarImmersionBridge (planeCoordinates)
open WholeWhitneyCollar (upper)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open CoreReembedding.ActualArcCassonTransport (startAxis exitAxis)

open ActualImmersionSelfPairs (doublePointImages NativeSelfTransverse)
open ActualFiniteTripleExclusion (selfTriples)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient)
open CoreReembedding


open ActualNativeWhitneyMiddleEdgeRooms (spherePairs)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

/-- Exact external preparation needed by the retained D producer, on one sphere/cap. -/
structure PairPreparation
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (R : ℝ) (z₀ : ℂ) where
  ι : Type
  S : CellBoundary 3 → X
  s₀ : CellBoundary 3
  E : ι ≃ expandedSphereHits S g R
  i : ι
  j : ι
  oX : DifferentialGeometry.ManifoldOrientation JFour X 4
  μ : ℤ
  mark : S s₀ = g z₀
  radius_pos : 0 < R
  sphere_smooth : ContMDiff SphereModel JFour ∞ S
  cap_smooth : ContMDiff IPlane JFour ∞ g
  sphere_rank : ∀ z, Injective (mfderiv SphereModel JFour S z)
  sphere_interior : ∀ z, JFour.IsInteriorPoint (S z)
  cap_rank : ∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)
  cap_interior : ∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)
  sphere_finite : (spherePairs S).Finite
  cap_finite : (doublePointImages g (closedBall (0 : ℂ) R)).Finite
  matched : matchedCircleWithBothThickeningsForPairProperty S g R E i j
  sign : μ = 1 ∨ μ = -1
  sign_i : ∀ v w, positiveFrame (E i).val.1 v w →
    orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2 (E i).property v w = -μ
  sign_j : ∀ v w, positiveFrame (E j).val.1 v w →
    orientedSpherePlaneCoefficient oX S g (E j).val.1 (E j).val.2 (E j).property v w = μ

/-- R1 preparation on the SAME original witness; no D, C, exit or R2 is assumed. -/
structure OriginalPairInputs (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) where
  F : ℂ → ieSet T (T.children 1 w).1
  g : ℂ → ieSet T (T.children 1 w).1
  witness : OriginalImmersionWitness T hT w F g
  preparation :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    PairPreparation (ieSet T (T.children 1 w).1) g
      ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))
      (originalDiskGluing T w (originalHit T w) : ℂ)

/-- DESIGN-OPEN R1: compatible original signed pair preparation. -/
def originalPairPreparationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    Nonempty (OriginalPairInputs T hT w)

/-- D and C together with retained SAME-D midpoint membership. -/
structure SelectedCorrection
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {g : ℂ → X} {R : ℝ} {z₀ : ℂ} (P : PairPreparation X g R z₀) where
  D : ProtectedOriginalSignedBoundaryData P.S g R P.E P.i P.j
  C : CorrectedOriginalWhitneyData D
  exit : initialExitPacket D

/-- Supplied by the enhanced D producer followed by correction on that SAME D. -/
def selectedCorrectionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (R : ℝ) (z₀ : ℂ) (P : PairPreparation X g R z₀),
    Nonempty (SelectedCorrection P)

end Poincare4D.ActualOriginalCapFingerJointData
