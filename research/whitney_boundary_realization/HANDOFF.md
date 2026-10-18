# Boundary realization: current stopping point

Under the latest root steering, this dedicated branch stops here and work moves to independent Mathlib foundations. All 22 proof sources listed in PROGRESS.json have individually completed official Lean 4.35 whole-source checks. The last source, ActualBoundaryBands.lean, completed with exit 0 and empty diagnostics. Seven selected terminal axiom queries in BoundaryTerminalAxioms.lean return only propext, Classical.choice and Quot.sound; this is not an all-public gate or an independent peer review.

The new terminal exists_actual_boundary_band_map constructs actual moving and stationary open neighborhoods around the entire model boundary, a continuous glued map, exact disk-zero and whole moving-normal-plane formulas, and its complete original-surface inverse-image condition. It derives the curved-chart corner agreement from actual coordinate formulas and excludes remote sheets using the closed original map and full central fibers. No collar or ambient boundary chart is supplied as a hypothesis.

Full BoundaryWhitneyMove.BoundaryData is still not constructed: the uniform product-domain parametrization, complete movingPatch restriction, and final boundary collar extraction remain. The common positive corner gauge is an explicit intermediate input; other files construct it from actual opposite crossing data but that final consumer has not been combined here. No framing extension across the disk is asserted.

The root-directed independent extraction now targets RelativeSmoothGerm.lean (cutoff replacement preserving every baseline agreement point) and checks OpenBandGluing.lean against existing Mathlib neighborhood-filter and continuous-map gluing APIs. Frozen old sources and canonical/reference/configuration remain unchanged.
