import TopCellShellIsotopySpec
import TopCellIsotopy

noncomputable section
open Set Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyDerivedHandlePair

/-- **DS-026**: the same original shell ambient isotopy contract.  The proof is
`DS026.topCellShellIsotopy` (the Alexander trick on the inverse compression, extended parametrically
through the global-source chart); this theorem only repackages it at the official contract type. -/
theorem topCellShellIsotopy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E :=
  DS026.topCellShellIsotopy E
