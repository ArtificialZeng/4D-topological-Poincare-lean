import TerminalRayBlockInteriorTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalRayBlockInteriorNext
open Set Metric Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalShadowSmoothPieces (localRayPoint outsideRayPoint localPhysicalRay outsidePhysicalRay)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : terminalRayBlockInteriorTarget) :
  -- (1) EXACT contract law: the original finite BLOCK ray from an original terminal circle avoids the block's
  -- physical boundary for 0 < t < 1
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval),
    0 < (t : ℝ) → (t : ℝ) < 1 →
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∉ FiniteKinkBoundary.boundarySet sign) ∧
  -- (2) the same law for EVERY t < 1, including the core time t = 0
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval), (t : ℝ) < 1 →
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∉ FiniteKinkBoundary.boundarySet sign) ∧
  -- (3) sharpness: at t = 1 every original terminal-circle point IS physical boundary
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle),
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm 1, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
        ∈ FiniteKinkBoundary.boundarySet sign) ∧
  -- (4) exact physical radii of root's two actual half representatives
  (∀ (negative : Bool) (s t : unitInterval),
    min ‖(localPhysicalRay negative s t).1‖ ‖(localPhysicalRay negative s t).2‖ = (t : ℝ) * normalRadius) ∧
  (∀ (n : ℕ) (negative : Bool) (k : Fin n) (s t : unitInterval),
    ‖(outsidePhysicalRay negative k s t).2‖ = (t : ℝ) * normalRadius ∧
    ‖(outsidePhysicalRay negative k s t).1‖ < FiniteKinkPorts.outerRadius n) ∧
  -- (5) both actual half representatives: physical boundary EXACTLY at t = 1
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (s t : unitInterval),
    (FiniteKinkPlumbing.localInclusion sign k (localRayPoint (sign k) s t) ∈
        FiniteKinkBoundary.boundarySet sign ↔ (t : ℝ) = 1) ∧
    (FiniteKinkPlumbing.outsideInclusion sign (outsideRayPoint (sign k) k s t) ∈
        FiniteKinkBoundary.boundarySet sign ↔ (t : ℝ) = 1)) ∧
  -- (6) original canonical chart coordinates of every ray point with t < 1
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval), (t : ℝ) < 1 →
    ∃ (i : ChartIndex n) (p : sourceSet i),
      chartMap sign i p = FiniteKinkRetraction.homotopyFun sign
        (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)) ∧
  -- (7) the SAME original Stage: actual terminal rays and annular shadows through the canonical block chart
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (z : loopCircle) (t : unitInterval), (t : ℝ) < 1 →
    ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
      actualRay T N (originalCircle T N i z, t) =
        stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p)) ∧
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (r s : unitInterval), (r : ℝ) < 1 → (s : ℝ) < 1 →
    ∀ q : loopCircle × unitInterval, ∃ (c : ChartIndex (T.kinkCount N i.1)) (p : sourceSet c),
      shadow T N (originalCircle T N i) r s q = stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p)) := hT

end Poincare4D.ActualTerminalRayBlockInteriorNext

#print axioms Poincare4D.ActualTerminalRayBlockInteriorNext.exactRaw
