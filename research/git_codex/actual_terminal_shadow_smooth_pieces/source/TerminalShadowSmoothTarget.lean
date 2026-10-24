import BoundarySmoothPiecesMain
import TerminalAnnularShadowsMain
import Poincare4D.FiniteTubeCoreCoordinates
import Poincare4D.LocalPlumbingInwardCollar

/-! Physical representatives of the SAME original terminal annular shadows.
No changed-C_j geometry, prescribed framing or embedded disk is supplied here. -/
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
abbrev E := ℝ × ℝ
abbrev Piece := ActualPeriodicBoundarySmoothPieces.Piece
def square : Set E := Icc 0 1 ×ˢ Icc 0 1

def localRayPoint (negative : Bool) (s t : I) : LocalPatch negative :=
  GlobalPlumbingRetraction.localHomotopy negative
    (unitInterval.symm t,TwoKinkGeneratorTubes.oldLocalCore negative s)

def localPhysicalRay (negative : Bool) (s t : I) : Ambient :=
  KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
    (localRayPoint negative s t)

def outsideRayPoint {n : ℕ} (negative : Bool) (k : Fin n) (s t : I) :
    FiniteKinkPorts.Outside n :=
  FiniteKinkRetraction.outsideHomotopy n (unitInterval.symm t,
    FiniteKinkGeneratorTubes.translatedOutside k
      (TwoKinkGeneratorTubes.oldOutsideCore negative (unitInterval.symm s)))

def outsidePhysicalRay {n : ℕ} (negative : Bool) (k : Fin n) (s t : I) : Ambient :=
  (((outsideRayPoint negative k s t).1 : Plane),(outsideRayPoint negative k s t).2)

def terminalShadowSmoothTarget : Prop :=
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
        (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle (T.sign N i.1) i.2 z)))
end Poincare4D.ActualTerminalShadowSmoothPieces
