import ThickenedPreparationCore
import JointPreparationTarget
import OriginalWhitneyThickenedAtTarget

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


open ActualOriginalResidualGroupLabels (selectedResidualWhiskerClause)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
/-- Existing label and the retained thickened/whisker reads give preparation
on the original F/g, with all additional hypotheses explicit. -/
theorem pairPreparation_of_label
    (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2) :
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
    let z₀ := (originalDiskGluing T w (originalHit T w) : ℂ)
    ∀ (F g : ℂ → ieSet T v), OriginalImmersionWitness T hT w F g →
    ∀ (J : Type) [Fintype J]
    (S : C(CellBoundary 3,ieSet T v))
    (hg : Continuous (fun y : closedBall (0:ℂ) R => g y.val))
    (E : Option (Sum J J) ≃ expandedSphereHits S g R)
    (qUnit : CellBoundary 3) (y0 : closedBall (0:ℂ) R) (hu : S qUnit = g (y0:ℂ))
    (hy0 : (y0 : ℂ) = z₀)
    (oX : DifferentialGeometry.ManifoldOrientation JFour (ieSet T v) 4)
    (mu : J → ℤ) (sigmaUnit : ℤ),
    0 < R → ContMDiff IPlane JFour ∞ g →
    (∀ z ∈ closedBall (0 : ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0 : ℂ) R, JFour.IsInteriorPoint (g z)) →
    (ActualImmersionSelfPairs.doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    (∀ k, mu k = 1 ∨ mu k = -1) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inl k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = -mu k) →
    (∀ k : J, ∀ u w : EuclideanSpace ℝ (Fin 2),
      let i : Option (Sum J J) := some (Sum.inr k)
      positiveFrame (E i).val.1 u w →
      orientedSpherePlaneCoefficient oX S g (E i).val.1 (E i).val.2
        (E i).property u w = mu k) →
    selectedResidualWhiskerClause S ⟨fun y : closedBall (0 : ℂ) R => g y.val,hg⟩
      E qUnit y0 hu mu sigmaUnit →
    ActualOriginalWhitneyThickenedFamily.repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit →
    ∀ k : J, ∃ P : PairPreparation (ieSet T v) g R z₀,
      ∃ A : OriginalPairInputs T hT w,
        A.F = F ∧ A.g = g ∧ HEq A.preparation P := by
  intro v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro R z₀ F g hFg J _ S hg E qUnit y0 hu hy0 oX mu sigmaUnit
    hR hSmoothG hRankG hInteriorG hDoubleG hMu hLower hUpper hWhisker hThickened k
  obtain ⟨P⟩ := thickenedPreparationTarget_holds (ieSet T v) J S g R hg E
    qUnit y0 hu oX mu sigmaUnit hR hSmoothG hRankG hInteriorG hDoubleG
    hMu hLower hUpper hWhisker hThickened k
  let P₀ : PairPreparation (ieSet T v) g R z₀ := hy0 ▸ P
  exact ⟨P₀, ⟨F,g,hFg,P₀⟩, rfl, rfl, HEq.rfl⟩

end Poincare4D.ActualOriginalCapFingerJointData
