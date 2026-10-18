# Narrow API inventory

The pinned Mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The official compiler reports Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Apple Darwin.
See `evidence/versions.json`.

The exact-word case-insensitive search for `microbundle`/`microbundles` in
Mathlib and the pinned DifferentialGeometry library returned no matches.
The command, exit code, and complete output are recorded in
`evidence/microbundle-api-search.json`. This is an inventory of the pinned
libraries, not a claim about all existing Lean code.

Relevant APIs reused:

| API | Source relative to pinned Mathlib | Use |
| --- | --- | --- |
| `OpenPartialHomeomorph` | `Mathlib/Topology/OpenPartialHomeomorph/Defs.lean` | Genuine open source/target, continuous maps in both directions, inverse laws |
| `OpenPartialHomeomorph.trans`, `.symm` | `Mathlib/Topology/OpenPartialHomeomorph/Composition.lean` | Germ equivalence composition and inversion |
| `ChartedSpace`, `chartAt`, `mem_chart_source` | `Mathlib/Geometry/Manifold/ChartedSpace.lean` | Existing arbitrary topological atlas |
| `ContinuousOn.comp`, `.prodMk`, `.add`, `.sub`, `.isOpen_inter_preimage` | `Mathlib/Topology/ContinuousOn.lean` and topological group imports | Difference coordinates and the open target proof |
| `TopologicalSpace.Opens.instChartedSpace` | `Mathlib/Geometry/Manifold/HasGroupoid.lean` | Exact existing open-submanifold atlas on the actual puncture |
| `Manifold.metrizableSpace` | `Mathlib/Geometry/Manifold/Metrizable.lean` | Supply the primary sources' metrizable-manifold hypothesis |
| `IsProperMap.isCompact_preimage` | `Mathlib/Topology/Maps/Proper/Basic.lean` | Obtain puncture noncompactness from the existing proper map from Euclidean4 |

The existing `FiberBundle` and `Trivialization` APIs in
`Mathlib/Topology/FiberBundle/` concern bundles with full product targets over
base opens. They do not supply the missing germ microbundle definition.
The tangent vector bundle in
`Mathlib/Geometry/Manifold/VectorBundle/Tangent.lean` uses differentiable
coordinate changes (the file explicitly assumes a C¹ manifold when
constructing its vector-bundle structure). It cannot supply the topological
tangent microbundle before smoothing.

Existing project results reused by exact name:

- `Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4`
  from pinned `Poincare4D/PunctureContractibility.lean`.
- `Poincare4D.secondCountableTopology_of_homotopyEquiv_sphere4`
  from pinned `Poincare4D/BasicTopology.lean`.
- `Poincare4D.ProperRecognition.exists_proper_homotopy_equivalence_puncture`
  from `proper_recognition/round2/ActualProperEquivalence.lean`.
- `Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product`
  from `proper_recognition/round5/ActualBareProductConsumer.lean`.

All 24 research dependencies of the last result have been copied unchanged
into `dependencies/` and compiled into `objects/`. The copies are local build
inputs, not edits to the originals. The package, DifferentialGeometry and
canonical Poincare4D objects remain read-only references. No external research
object directory occurs in this task's `LEAN_PATH`.
