# Primary source/API ledger

This packet uses actual installed Mathlib and project APIs. No external page attribution or new topological theorem is assumed.

Let `M` be `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib`. The inherited project Mathlib pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`; it was not rechecked through Git. Exact source and resolved object hashes are in `DEPENDENCIES.json`.

| Source relative to M | API actually used |
| --- | --- |
| `AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean` | `FundamentalGroup`, `FundamentalGroup.fromPath`, `FundamentalGroup.toPath`: the actual based vertex group and its path-homotopy quotient. `mul_def` records the reverse-chronological End multiplication convention. |
| `Topology/Homotopy/Path.lean:239` | `Path.Homotopic`; `Quotient.mk`, `Quotient.eq`; `.map`, `.hcomp`, `.pathCast` and `.symm₂` transport actual path homotopies and endpoint equalities. |
| `AlgebraicTopology/FundamentalGroupoid/Basic.lean` | `Path.Homotopic.trans_assoc`, `trans_symm`, `trans_refl`, and quotient `trans_assoc`, `symm_trans`, `refl_trans`: the proved groupoid cancellation laws used on the actual approach classes. |
| `AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean:79` | `SimplyConnectedSpace.paths_homotopic`, applied only to the SOURCE spaces, never the working ambient V. |
| `Topology/Path.lean:346` | `Path.map`, `Path.map_trans`, `Path.cast` at line 379: original full point maps and explicit endpoint transports. |
| `Topology/Homeomorph/Lemmas.lean:411` | `Topology.IsEmbedding.toHomeomorph`, the actual homeomorphism onto the entire original range. Compact-source `Continuous.isClosedEmbedding` supplies its embedding input. |
| `Topology/Homotopy/Path.lean:64` | `Path.Homotopy.source` and `.target`: stationarity of both endpoints gives the upper/lower semicircle gluing equalities. |
| `Topology/Homotopy/Contractible.lean` | `ContinuousMap.id_nullhomotopic`, `Nullhomotopic.comp_right`, `Nullhomotopic.comp_left`; interval contractibility comes from `convex_Icc.contractibleSpace`. |

Original project sources are read-only:

| Source | Role |
| --- | --- |
| `../clean_sphere_arcs/source/CleanSphereArcsTarget.lean` | Exact `SphereTwo` metric unit sphere and original `CleanArcPair` infrastructure. |
| `../actual_whitney_circle_filling/source/WhitneyCircleTarget.lean` | Original `CleanArcPair`, `circleTime`, and complex `ClosedDisk`. |
| `../actual_whitney_circle_filling/source/WhitneyCircleGeometry.lean:76` | The unchanged actual `circleMap`; `continuous_circleTime`, `circleTime_eq_of_im_zero`, and `circleMap_isClosedEmbedding` (line 105). |
| `../actual_det_level_component/source/ActualDETComponentTarget.lean:16` | Original inherited-topology `LevelComponent` in literal `FullLevel U g c`, used by the native no-ambient-SC consumer. |
| `../actual_whitney_circle_filling/source/ActualWhitneyCircleConsumer.lean` | Existing actual component/circle interfaces, imported unchanged. The old SC-based filling producer is not used to prove the new filling. |

The actual source-S² theorem is `DifferentialGeometry.Topology.sphereTwoSimplyConnectedSpace` at line 144 of `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/FundamentalGroup/Sphere.lean`. Its `SphereTwo` is definitionally the same original sphere used here.

The final existing disk adapter is `Poincare.Topology.exists_disk_extension_of_nullhomotopic`, line 224 of `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/PoincareLib/Topology/Homotopy/Sphere/SphereDiskExtension.lean`. It takes the newly proved nullhomotopy of the original Circle map and returns the original complex closed-disk map with its exact full boundary equation.

No DS097/DS204 finite pairing theorem, actual group-ring vanishing, sign comparison, ambient-SC inference, immersion or framing theorem is imported as a hidden input.
