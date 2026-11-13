# LEAD-CX-ROW7-ADAPTERS plan

2026-11-13. Claude leads. The task is the bounded topological portion of revision-2 review section 4, row 7. Revision 3 has frozen files, so the statements align with `PlacementContractR3`, its corrected carrier and its defining-data indexing.

## Contract alignment

`CorrectedStageR3.Handle T` is `ArbitraryTree.RootHandle T`. Its finite `Stage` is the union of original corrected `nodeBlock` images. `PlacementGeometryR3.FullHandle T` is definitionally the same compact standard root handle. Revision-3 `SBDefiningData.region n v` uses vertices of level n+1. The existing `actualRegions T` starts at level zero. This adapter uses the exact existing regions with the index shifted by one and proves that dropping the root level preserves the limit set and quotient relation.

The prepared LEAN_PATH omitted the two revision-3 modules. Their officially compiled objects, verified against CorrectedStageR3-001 and PlacementGeometryR3-002 and the frozen source hashes, were copied into this scope's objects directory. DEPENDENCIES.json records provenance. The prepared environment files and runners are read-only. Probe 002 passes with the actual revision-3 types and all requested #check inputs.

## Topological fields supplied

| Revision-3 field or interface | Topological adapter |
|---|---|
| SBDefiningData.region | Exact `ArbitraryTree.region T (n+1) v` |
| SBDefiningData.compact, nonempty, disjoint | Existing actualRegions witnesses at level n+1 |
| SBDefiningData.nested | Existing subset nesting, as an explicitly weaker topological projection |
| Region layer cover | Existing nodeBlock plus exact child-cap union, shifted consistently |
| SBDefiningData.limitSet, relation, K, q | Same defining formulas on the shifted sequence, with a homeomorphism from actualRegions.Space preserving every quotient point |
| Quotient ends | Existing endHomeomorph transported to that K, with entire branch fibres, connected-component equation and finite-region control in every open quotient neighbourhood |
| Corrected infinite block carrier | Existing InfiniteCorrected.homeomorph, homeomorph_block and homeomorph_root_outer, with injectivity of its composition into the defining quotient |
| Root outer mark | Original complete root solid torus, exclusion from the limit, quotient injectivity, and the revision-3 finite rootMark equation |

The accepted blockSpine and finite/all-node spines will be checked as suppliers. Their block witnesses apply to the same literal blocks. Revision-3 generatorCircle uses the explicit corrected attaching map, so its edge equation is a separate corrected-spine interface from the revision-2 raw generator equation. This task's canonical region and quotient statements use the corrected nodeBlock and InfiniteCorrected carrier.

## Fields remaining open

`SBDefiningData.nested` requires containment in the parent's relative interior. This task supplies set inclusion. The geometric `slice` field, finiteModel with finite_coherent and its exterior/root realization, smoothStage, exteriorCharts, exteriorManifold, finite_forward and finite_inverse remain geometric obligations. The canonical retained atlas fields in RetainedGeometry also require their finite-chart realization. Calibration and corrected-spine completion have their own suppliers or later tasks. This adapter constructs the topological projection and quotient/end comparison with the original actual witnesses.

The source existence target, controlled reembedding, the smooth source presentation and the original Poincare theorem remain open.

## Frozen statements and implementation order

`CorrectedPresentationTarget.lean` will freeze four Props before implementation.

1. `topologicalDataTarget` supplies a topological defining-region record with the exact shifted actual regions, compactness, nonemptiness, subset nesting, disjointness and layer cover.
2. `quotientEndsTarget` supplies the quotient comparison preserving every original point, the transported homeomorphism from the original branch space onto the quotient end set, whole-fibre and connected-component equations, and finite-region containment in each open neighbourhood of an end.
3. `correctedUnionTarget` uses the existing corrected block-union homeomorphism and retains all original block and root points. Its composition into the defining quotient is injective.
4. `rootMarkTarget` supplies the full root mark's limit exclusion, quotient injectivity and pointwise equality with every revision-3 finite rootMark.

A conditional bridge for a future revision-3 SBDefiningData whose region field equals this sequence will identify its K and q with this same topological quotient. Its explicit region equality will be retained in its theorem type and report.

After the official target build and TARGET_FREEZE.sha256, implement region/index identities, quotient/end transport, corrected-union/root adapters, and an exact-type/provenance/standard-three throwing audit. Each module is officially compiled before the next begins. HANDOFF.md is updated after every completed item.
