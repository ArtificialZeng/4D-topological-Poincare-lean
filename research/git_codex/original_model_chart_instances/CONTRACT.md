# CX-ORIGINAL-MODEL-CHART-INSTANCES

Provide actual continuous linear equivalences from the existing Two.Space and
Three.Space to the existing Poincare4D.Euclidean4. Reuse mathlib
ContinuousLinearEquiv.ofFinrankEq and original finrank_space theorems.
Use Homeomorph.chartedSpace and ChartedSpace.comp to transport an existing
ChartedSpace Euclidean4 M structure to either original model. The original
TopologicalSpace M is an unchanged parameter, never constructed or replaced.
The standard type is exactly the existing BasicTopology.lean abbreviation
EuclideanSpace Real (Fin 4); the one-handle already uses that same type.

These are concrete API adapters and smoke instantiations of existing mathlib
facts, not new classification or handle geometry theorems. Consumer: root's
chart_handle_comparison. No edits to that scope or frozen producers.
