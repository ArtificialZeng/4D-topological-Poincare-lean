import IncomingImmersedCapCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingImmersedCap
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord)


/-- Literal original T/hT/v/j/beta consumer, all geometric success inputs discharged. -/
theorem incoming_immersed_cap_expanded_raw_consumer :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle),
      ∃ d : ℂ → ieSet T v,
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
        ∃ ε' : ℝ,0<ε' ∧ ε'<TorusNeighborhood.collarWidth/2 ∧
          (∀ z:ℂ,|‖z‖-1|<ε' → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
          (∀ z:Circle,fVal T v (d (z:ℂ))=TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
          ∃ κ:ℝ,0<κ ∧ κ<ε' ∧
            IsCompact (compactSourceCollar κ) ∧
            InjOn d (compactSourceCollar κ) ∧
            (∀ z∈compactSourceCollar κ,Injective (mfderiv IPlane JFour d z)) ∧
            IsCompact (d '' compactSourceCollar κ) ∧
            (∀ z∈compactSourceCollar κ,
              ∃ hp:(z,(β:ℂ))∈ThreeStageSmoothAtlas.annulus (TorusNeighborhood.collarWidth/2),
                fVal T v (d z)=TorusNeighborhood.innerOpenPoint T v j (annulusMark (z,(β:ℂ)) hp)) ∧
            ∃ H : C(I × ℂ, ieSet T v),
              (∀ z,H (1,z)=d z) ∧
              (∀ t z,|‖z‖-1|<ε' → H (t,z)=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)))
 := actualIncomingImmersedCapTarget_holds

end Poincare4D.ActualIncomingImmersedCap
#print axioms Poincare4D.ActualIncomingImmersedCap.incoming_immersed_cap_expanded_raw_consumer
