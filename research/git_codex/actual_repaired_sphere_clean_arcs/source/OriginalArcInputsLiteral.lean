import OriginalArcInputsTarget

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

theorem originalUnitFootInterior_exact : originalUnitFootInteriorTarget ↔
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∀ g : ℂ → ieSet T (T.children 1 w).1,
      OriginalUnitPlaneData T hT w g →
      (originalDiskGluing T w (originalHit T w) : ℂ) ∈
        ball (0 : ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) := Iff.rfl

theorem diskSelfPairsSubtype_exact : diskSelfPairsSubtypeTarget ↔
  ∀ (X : Type) (g : ℂ → X) (R : ℝ),
    {p : ℂ × ℂ | p.1 ∈ closedBall (0 : ℂ) R ∧
      p.2 ∈ closedBall (0 : ℂ) R ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite →
    {p : closedBall (0 : ℂ) R × closedBall (0 : ℂ) R |
      p.1 ≠ p.2 ∧ g p.1.val = g p.2.val}.Finite := Iff.rfl

end Poincare4D.ActualRepairedSphereCleanArcs
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.originalUnitFootInterior_exact
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.diskSelfPairsSubtype_exact
