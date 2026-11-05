import OriginalZeroWhiskerCore
import IncomingMarkedCut
import IncomingMarkedChartConsumer

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalResidualGroupLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualPhaseLiftCompression ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualTwoCapCompressionSphere
open OriginalRawGenericWhitneyFilling
open DifferentialGeometry.Topology (CellBoundary)

theorem actual_original_central_residual_whisker_equality :
    originalCentralResidualWhiskerEqualityTarget :=
  originalCentralResidualWhiskerEqualityTarget_holds

theorem actual_original_central_residual_whisker_equality_literal :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
    letI := lChartedSpace (ieFamily T i)
    letI := lIsManifold (ieFamily T i)
    ∀ (k : Fin (T.kinkCount 1 i)) (β : Circle) (d : ℂ → ieSet T i)
      (κ δ a b : ℝ),
      let c := ieMarkedChart T i hT k
      0<κ → κ<TorusNeighborhood.collarWidth/2 → κ<1/4 →
      0<δ → δ<Real.pi/4 → fixedProfileFacts κ δ a b →
      (∀ z : ℂ, |‖z‖-1|<κ → d z=c (z,(β:ℂ))) →
      ∀ (S0 : C(CellBoundary 3,ieSet T i)),
        (∀ p, S0 p=twoLiftCompressionMap c d κ β (phaseClock δ b) (radialProfile a b) p) →
        ∀ x : ActualCapCoordHemisphereIdentification.disk, ‖x.val‖≤1-κ/2 →
          let qL := (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm x).val
          let qU := (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm x).val
          ∀ (R : ℝ), 0<R → ∀ (f : C(closedBall (0:ℂ) R,ieSet T i))
            (y : closedBall (0:ℂ) R), d x.val=f y →
            ∃ (hL : S0 qL=f y) (hU : S0 qU=f y),
              ∀ (W : WhiskeredWhitney.SheetWhiskers S0 f)
                (pL : Path W.leftAnchor qL) (pU : Path W.leftAnchor qU)
                (q : Path W.rightAnchor y),
                WhiskeredWhitney.whiskeredIntersectionLabel W hL pL q =
                  WhiskeredWhitney.whiskeredIntersectionLabel W hU pU q
 := actual_original_central_residual_whisker_equality

end Poincare4D.ActualOriginalResidualGroupLabels
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.actual_original_central_residual_whisker_equality
#print axioms Poincare4D.ActualOriginalResidualGroupLabels.actual_original_central_residual_whisker_equality_literal
