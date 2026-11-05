import OriginalResidualWhiskerCore

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualPhaseLiftCompression ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualTwoCapCompressionSphere
open OriginalRawGenericWhitneyFilling
open DifferentialGeometry.Topology (CellBoundary)

theorem actual_original_central_residual_phase_nullity :
    originalCentralResidualPhaseNullityTarget :=
  originalCentralResidualPhaseNullityTarget_holds

theorem actual_original_central_residual_phase_nullity_literal :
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
          ∃ (hL : S0 qL=d x.val) (hU : S0 qU=d x.val) (P : Path qL qU),
            ((P.map S0.continuous).cast hL.symm hU.symm).Homotopic
              (Path.refl (d x.val)) :=
  originalCentralResidualPhaseNullity_contract_iff.mp actual_original_central_residual_phase_nullity

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_original_central_residual_phase_nullity
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.actual_original_central_residual_phase_nullity_literal
