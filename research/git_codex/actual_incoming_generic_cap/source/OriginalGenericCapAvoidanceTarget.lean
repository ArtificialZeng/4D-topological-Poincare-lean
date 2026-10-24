import IncomingGenericCapMain
import TwoLiftOpposingAvoidance
import TruncC3CanonicalIncidence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingGenericCap
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (truncC3Map betaPt)
/-- SAME original incoming generic cap has a full actual annulus avoiding the
literal original opposing C3. Only original tree data are inputs. -/
def originalC3GenericCapAvoidanceTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let β := betaPt (T.sign 1 v j)
      ∃ (d0 d : ℂ → ieSet T v) (ε : ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧
        ContMDiff IPlane JFour ∞ d0 ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ, JFour.IsInteriorPoint (d z)) ∧
        (∀ z:ℂ, |‖z‖-1|<ε →
          d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
          d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        RelativeReplacement d0 d (ball (0:ℂ) (1-ε)) ∧
        NativeSelfTransverse d (closedBall (0:ℂ) 1) ∧
        selfTriples d (closedBall (0:ℂ) 1)=∅ ∧
        (selfPairs d (closedBall (0:ℂ) 1)).Finite ∧
        ActualPairInvolution d (closedBall (0:ℂ) 1) ∧
        (doublePointImages d (closedBall (0:ℂ) 1)).Finite ∧
        InjOn d (compactSourceCollar (ε/2)) ∧
        (∀ z:Circle, fVal T v (d (z:ℂ))=
          TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
        ∀ z:ℂ, |‖z‖-1|<ε → ∀ y, d z≠truncC3Map T w y

end Poincare4D.ActualIncomingGenericCap
#print axioms Poincare4D.ActualIncomingGenericCap.originalC3GenericCapAvoidanceTarget
