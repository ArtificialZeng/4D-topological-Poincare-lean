# Exact source/API ledger

The mathematical argument is the inverse-function theorem followed by compactness of a closed discrete coincidence subset. The primary sources below are the installed library source actually used; no unverified page attribution is asserted.

Let `M` denote `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib`. The inherited project pin is `56a005855ea17e0b0958f73ec801ae140b0a1679`; it was not rechecked through Git. Exact file and resolved object hashes are recorded in `DEPENDENCIES.json`.

| Source relative to M | Exact API and role |
| --- | --- |
| `Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean:118` | `HasStrictFDerivAt.toOpenPartialHomeomorph`; `mem_toOpenPartialHomeomorph_source` at line 134. Actual IFT producer; `OpenPartialHomeomorph.injOn` isolates the difference-map fibre. |
| `Analysis/Calculus/ContDiff/RCLike.lean:45` | `ContDiffAt.hasStrictFDerivAt'`: smooth coordinate maps plus their genuine derivative yield strict derivatives. Plain `HasFDerivAt` is not used alone as an IFT hypothesis. |
| `Geometry/Manifold/ContMDiff/Defs.lean:184` | `contMDiffAt_iff`: continuity and smoothness in genuine preferred extended charts. Its source model is the standard boundaryless two-sphere model, whose range is all Euclidean2. |
| `Geometry/Manifold/MFDeriv/Defs.lean:313` | `HasMFDerivAt`: the ordinary coordinate derivative is conjugated by the preferred tangent-coordinate equivalences. These precise equivalences are used in the adapter, not an arbitrary identification of tangent spaces at different points. |
| `Geometry/Manifold/MFDeriv/Basic.lean:651` | `MDifferentiableAt.hasMFDerivAt` supplies the coordinate derivative of the actual original map. |
| `Geometry/Manifold/Instances/Sphere.lean:352` | `EuclideanSpace.instChartedSpaceSphere`; preferred charts are genuine stereographic charts on the original metric unit sphere. No replacement sphere/ambient is introduced. |
| `Topology/DiscreteSubset.lean:70` | `isDiscrete_iff_forall_mem_exists_isOpen`: derived isolated coincidence pairs make the actual coincidence subset discrete. |
| `Topology/Compactness/Compact.lean:1054` | `IsCompact.finite`: compact discrete subset is finite. `isClosed_eq` gives closedness from the original continuous maps into Hausdorff V. |

Original project APIs, read-only in this worktree:

| Source | Role |
| --- | --- |
| `../clean_sphere_arcs/source/CleanSphereArcsTarget.lean` | Original `SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, `Plane`, and `SphereSheetArcConclusion`; actual full ranges stay in the conclusion. |
| `../clean_sphere_arcs/source/SphereFiniteAvoidance.lean:10` | Existing `euclideanPlaneEquiv`, only a linear change of the true source model coordinates. |
| `../clean_sphere_arcs/source/CleanSphereSheetArcs.lean:50` | `cleanSphereSheetArcsTarget_holds`, unchanged predecessor consuming the finiteness now proved here. |
| `../actual_regular_middle_level_boundary/NativeFiberChartTransport.lean:59` | `ActualRegularMiddleLevelBoundary.FullLevel`, literal subtype of the original capped W at level c. |
| `../actual_regular_middle_level_smooth/ActualFullLevelSmoothStructure.lean:63` | `actualFullLevelSmoothChartedSpace`, the same original full-level atlas over `EuclideanHalfSpace 4`; `actualFullLevel_isManifold` follows at line 67. |
| `../actual_det_level_component/source/ActualDETComponentTarget.lean:16` | `LevelComponent` and `ComponentEnvironment` on the original inherited-topology connected component, not a substitute ambient. |
| `../actual_whitney_circle_filling/source/ActualWhitneyCircleConsumer.lean:57` | `actual_component_whitney_circle_core`, retains `ActualWorkingComponentSC` and produces the embedded circle plus continuous disk in that same component. |

The generic proof uses the target model's genuine `extChartAt J (f a)` even when its target is a half-space. All local inversion takes place on the difference map from Plane×Plane to Euclidean4, never on the five-dimensional W itself.
