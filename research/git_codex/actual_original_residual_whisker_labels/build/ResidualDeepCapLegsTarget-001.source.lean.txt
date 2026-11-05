import OriginalResidualWhiskerTarget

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

/-- Both deep cap legs retain the actual disk segment and its reverse,
with their exact physical traces in the same selected sphere. -/
def residualDeepCapLegsTarget : Prop :=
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
          let r := 1-κ/2
          let qL := fun z : ActualCapCoordHemisphereIdentification.disk =>
            (ActualCapCoordHemisphereIdentification.lowerHomeomorph.symm z).val
          let qU := fun z : ActualCapCoordHemisphereIdentification.disk =>
            (ActualCapCoordHemisphereIdentification.upperHomeomorph.symm z).val
          ∃ α : Circle, x.val=‖x.val‖ • (α:ℂ) ∧
            ∃ z : ActualCapCoordHemisphereIdentification.disk, z.val=r • (α:ℂ) ∧
              ∃ (D : Path x z) (L : Path (qL x) (qL z)) (U : Path (qU z) (qU x)),
                (∀ t, (D t).val=(1-(t:ℝ)) • x.val+(t:ℝ) • z.val) ∧
                (∀ t, L t=qL (D t) ∧ U t=qU (D.symm t)) ∧
                (∀ t, S0 (L t)=d ((1-(t:ℝ)) • x.val+(t:ℝ) • z.val)) ∧
                (∀ t, S0 (U t)=d ((t:ℝ) • x.val+(1-(t:ℝ)) • z.val)) ∧
                S0 (qL x)=d x.val ∧ S0 (qL z)=d z.val ∧
                S0 (qU z)=d z.val ∧ S0 (qU x)=d x.val

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.residualDeepCapLegsTarget
