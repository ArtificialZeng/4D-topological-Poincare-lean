import TerminalShadowSmoothTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowSmoothPieces
open Set Metric Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows
open scoped ContDiff
theorem raw_terminalShadowSmoothTarget (h : terminalShadowSmoothTarget) :
  (∀ negative : Bool, ∃ (D : Piece → Set E) (F : Piece → E → Ambient),
    (⋃ j, D j) = square ∧
    (∀ j, IsCompact (D j) ∧ ContDiff ℝ ∞ (F j) ∧
      ∀ s t : I, ((s:ℝ),(t:ℝ)) ∈ D j → F j (s,t) = localPhysicalRay negative s t)) ∧
  (∀ (n : ℕ) (negative : Bool) (k : Fin n), ∃ F : E → Ambient,
    ContDiff ℝ ∞ F ∧ ∀ s t : I, F (s,t) = outsidePhysicalRay negative k s t) ∧
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (s t : I),
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle sign k (((s:ℝ)/2:ℝ):loopCircle)) =
        FiniteKinkPlumbing.localInclusion sign k (localRayPoint (sign k) s t) ∧
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle sign k (((1+(s:ℝ))/2:ℝ):loopCircle)) =
        FiniteKinkPlumbing.outsideInclusion sign (outsideRayPoint (sign k) k s t)) ∧
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (z : loopCircle) (t : I),
    actualRay T N (originalCircle T N i z,t) =
      stageBlock T N N le_rfl i.1 (FiniteKinkRetraction.homotopyFun (T.sign N i.1)
        (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle (T.sign N i.1) i.2 z))) := h
end Poincare4D.ActualTerminalShadowSmoothPieces
