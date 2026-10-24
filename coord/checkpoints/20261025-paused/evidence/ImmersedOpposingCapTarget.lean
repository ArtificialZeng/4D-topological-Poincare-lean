import OriginalCollaredCapTarget
import OriginalDiskSourceTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualImmersedOpposingCapPreparation
open Set Metric Function Filter Topology TopologicalSpace unitInterval
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (IPlane JFour ICoord RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)
open ActualOriginalC3TransverseAssembly
open ActualPhaseLiftCompression ActualThirdCoreTrack
/-- Prepare a NEW actual incoming generator cap against the SAME original disk
carrying the new globally smooth immersed opposing map. No smooth cover or cap
genericity is an input; no old truncC3Map ledger is transferred. -/
def immersedOpposingCapPreparationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let β := betaPt (T.sign 1 v j)
    ∀ (g : ℂ → ieSet T v), ContMDiff IPlane JFour ∞ g →
      (∀ z ∈ (OriginalExpandedDisk T w : Set ℂ), Injective (mfderiv IPlane JFour g z)) →
      (∀ z, JFour.IsInteriorPoint (g z)) →
      OriginalSingleTorusIncidence (ieMarkedChart T v hT j)
        (crossingAngles (T.sign 1 v j)).1 β
        (fun y : OriginalExpandedDisk T w => g (y:ℂ))
        (originalDiskGluing T w (originalHit T w)) →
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
        (∀ z:ℂ, |‖z‖-1|<ε → ∀ y : OriginalExpandedDisk T w, d z≠g (y:ℂ)) ∧
        ∃ a : ℝ, 0<a ∧ a<ε ∧ a<1 ∧
          ∃ preparedCap : ℂ → ieSet T v,
            ContMDiff IPlane JFour ∞ preparedCap ∧
            (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour preparedCap z)) ∧
            (∀ z:ℂ, JFour.IsInteriorPoint (preparedCap z)) ∧
            NativeSelfTransverse preparedCap (closedBall (0:ℂ) 1) ∧
            selfTriples preparedCap (closedBall (0:ℂ) 1)=∅ ∧
            (selfPairs preparedCap (closedBall (0:ℂ) 1)).Finite ∧
            ActualPairInvolution preparedCap (closedBall (0:ℂ) 1) ∧
            (doublePointImages preparedCap (closedBall (0:ℂ) 1)).Finite ∧
            RelativeReplacement d preparedCap (ball (0:ℂ) (1-a/2)) ∧
            RelativeReplacement d0 preparedCap (ball (0:ℂ) (1-a/2)) ∧
            (∀ z:ℂ, |‖z‖-1|<a/2 → preparedCap z=d z) ∧
            (∀ z:ℂ, |‖z‖-1|<a/2 →
              preparedCap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
            InjOn preparedCap (compactSourceCollar (a/4)) ∧
            (∀ z:Circle, fVal T v (preparedCap (z:ℂ))=
              TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
            (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, preparedCap z≠g (y:ℂ)) ∧
            (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, preparedCap z≠g (y:ℂ)) ∧
            {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ preparedCap z∈range (fun y : OriginalExpandedDisk T w => g (y:ℂ))}.Finite

end Poincare4D.ActualImmersedOpposingCapPreparation
#print axioms Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparationTarget
