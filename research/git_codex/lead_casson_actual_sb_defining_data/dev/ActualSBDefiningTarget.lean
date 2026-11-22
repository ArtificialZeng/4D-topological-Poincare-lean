import ActualWholeChildFiniteModel
import Nov18SmoothStageClosed
import SpinesR3Instances
import DifferentialGeometry.Topology.Manifold.Homeomorph.Transport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set
open scoped Manifold

namespace Poincare4D.ActualSBDefining
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (FullHandle Stage SmoothStage SBDefiningData)
open CassonDesignRealization.ArbitraryTree (actualFiniteModel)
open CorrectedPresentation (definingRegion)

/-- The exterior of the accepted original defining interiors. -/
abbrev Exterior (T : LevelTree) (n : ℕ) :=
  {x : FullHandle T | x ∉ ⋃ v, interior (definingRegion T n v)}

/-- One fixed choice from the accepted November 18 certificate at every stage. -/
def certifiedSmoothStage (T : LevelTree) (n : ℕ) : SmoothStage T n :=
  Classical.choice (ParentCollarLead.smoothStageTarget_holds_nov18 T n)

/-- Exact record output with the specified region, finite model and smooth-stage fields. -/
def ActualSBDefiningDataTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T),
    ∃ D : SBDefiningData T, D.region = definingRegion T ∧
      (∀ n, HEq (D.finiteModel n) (actualFiniteModel T n)) ∧
      D.smoothStage = certifiedSmoothStage T

end Poincare4D.ActualSBDefining
