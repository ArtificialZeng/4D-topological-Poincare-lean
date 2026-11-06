import OriginalRepairedSphereMain
import OriginalSourceCollarCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualRepairedSphereCleanArcs
open Set Metric Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly ActualOriginalUnitPlaneNative
open ActualOriginalImmersionCapPair ActualImmersionSelfPairs
open ActualTruncatedThirdCoreIncidence (t₁)

/-- The distinguished original unit foot is strictly inside the original
expanded opposing disk, not merely a point of its closed-disk subtype. -/
def originalUnitFootInteriorTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      OriginalUnitPlaneData T hT w g →
      (originalDiskGluing T w (originalHit T w) : ℂ) ∈
        ball (0 : ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))

/-- Finite full self-pairs on the original closed disk give the actual full
self-pairs of its subtype map; no boundary pairs are discarded. -/
def diskSelfPairsSubtypeTarget : Prop :=
  ∀ (X : Type) (g : ℂ → X) (R : ℝ),
    (selfPairs g (closedBall (0 : ℂ) R)).Finite →
    {p : closedBall (0 : ℂ) R × closedBall (0 : ℂ) R |
      p.1 ≠ p.2 ∧ g p.1.val = g p.2.val}.Finite

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInteriorTarget
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtypeTarget
