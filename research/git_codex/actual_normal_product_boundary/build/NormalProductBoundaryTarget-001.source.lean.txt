import TerminalNormalProductsMain

/-! Physical boundary of the SAME original rays and internally supplied normal products. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNormalProductBoundary
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers
open ActualPositiveStageCollar ActualTerminalAnnularShadows ActualTerminalNormalProducts

def originalProducts (T : LevelTree) (N : ℕ) : TerminalNormalProducts T N :=
  Classical.choice (terminalNormalProductsTarget_holds T N)

def originalProduct (T : LevelTree) (N : ℕ) (i : TerminalPort T N) :=
  thicken T N i ((originalProducts T N).tube i)

def normalProductBoundaryTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ),
    (∀ (a : PositiveBoundary T N) (t : I), t ≠ 0 →
      (actualRay T N (a,t) ∈ positiveBoundary T N ↔ t = 1)) ∧
    (∀ (a : PositiveBoundary T N) (t : I), t ≠ 0 →
      (actualRay T N (a,t) ∈ retainedStageBoundary T N ↔ t = 1 ∨ a ∈ edge T N)) ∧
    (∀ (i : TerminalPort T N) (p : (loopCircle × NormalDisk T N i) × PositiveTime),
      originalProduct T N i p ∈ retainedStageBoundary T N ↔ p.2.val = 1)

end Poincare4D.ActualNormalProductBoundary
