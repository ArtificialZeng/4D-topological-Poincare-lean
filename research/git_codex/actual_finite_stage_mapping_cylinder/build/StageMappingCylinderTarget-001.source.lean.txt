import StageRetainedBoundaryMain
import StageConnectingMain
import CorrectedFiniteConsumers

/-! The full original finite-stage topological mapping-cylinder obligation.
Freedman 1982 p.379; its boundary layers are used on p.389. This is NOT the
piecewise smooth or prescribed Kirby-framed theorem. No existence is assumed.
The source, core, negative face and all markings are the existing original ones. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary ActualStageConnectingSpine

def negativeFace (T : LevelTree) (N : ℕ) : Set (Stage T N) :=
  range (stageRootMark T N)

def positiveBoundary (T : LevelTree) (N : ℕ) : Set (Stage T N) :=
  closure (retainedStageBoundary T N \ negativeFace T N)

abbrev PositiveBoundary (T : LevelTree) (N : ℕ) := positiveBoundary T N
abbrev Spine (T : LevelTree) (N : ℕ) := connectingSpine T N

def coreBoundary (T : LevelTree) (N : ℕ) : Set (Stage T N) :=
  range (fun z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 0 (rootVertex T))) =>
    stageRootMark T N (z,GlobalPlumbingCore.normalZero))

def edge (T : LevelTree) (N : ℕ) : Set (PositiveBoundary T N) :=
  {a | a.val ∈ negativeFace T N}

def coreEdge (T : LevelTree) (N : ℕ) : Set (Spine T N) :=
  {c | c.val ∈ coreBoundary T N}

def negativeCylinder (T : LevelTree) (N : ℕ)
    (p : C(PositiveBoundary T N,Spine T N)) : Set (MappingCylinder p) :=
  mappingCylinderProduct p '' (edge T N ×ˢ (univ : Set I)) ∪
    mappingCylinderOriginal p '' coreEdge T N

/-- All identifications are outputs on the literal original objects. -/
structure StageMappingCylinderPresentation (T : LevelTree) (N : ℕ) where
  projection : C(PositiveBoundary T N,Spine T N)
  realization : MappingCylinder projection ≃ₜ Stage T N
  on_core : ∀ c : Spine T N, realization (mappingCylinderOriginal projection c) = c.val
  on_positive_boundary : ∀ a : PositiveBoundary T N,
    realization (MappingCylinderHomotopy.freeEnd projection a) = a.val
  corner_eq : positiveBoundary T N ∩ negativeFace T N =
    stageRootMark T N '' FiniteCorrectedOuterMark.torusBoundary (T.kinkCount 0 (rootVertex T))
  projection_edge : MapsTo projection (edge T N) (coreEdge T N)
  relative_negative_face : realization '' negativeCylinder T N projection = negativeFace T N

/-- UNPROVED until an actual all-height producer is supplied. Target compilation,
the height-zero case and conditional gluing lemmas do not prove this target. -/
def finiteStageMappingCylinderTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ), Nonempty (StageMappingCylinderPresentation T N)

end Poincare4D.ActualFiniteStageMappingCylinder

#print axioms Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget
