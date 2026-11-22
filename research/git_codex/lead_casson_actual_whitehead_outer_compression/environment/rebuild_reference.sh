#!/bin/sh
set -eu
scope=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
python3 "$scope/environment/setup_overlay.py"
for module in \
  DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronLocalConnectedness \
  DifferentialGeometry.Topology.PiecewiseLinear.ComponentComplex \
  DifferentialGeometry.Topology.PiecewiseLinear.CenteredDiskSimplexMap \
  DifferentialGeometry.Topology.PiecewiseLinear.AffineOrientation \
  DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphOpen \
  DifferentialGeometry.Topology.PiecewiseLinear.SingularGeneralPosition \
  DifferentialGeometry.Topology.SphereSeparation.PermutationDeletion \
  Mathlib.Data.Fin.SuccPredOrder Mathlib.Data.Prod.Lex Mathlib.Data.Sum.Order \
  DifferentialGeometry.Topology.PiecewiseLinear.Orientation
do
  python3 "$scope/environment/build.py" reference "$module"
done
