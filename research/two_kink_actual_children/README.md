# Actual two-child attachment and the killed parent fundamental group

This batch constructs one actual simultaneous finite attachment: a two-kink parent with one actual one-kink child block attached to each of its two different generator tubes. Both parent kink signs and both child kink signs are arbitrary.

The terminal theorem is

```lean
parent_fundamentalGroup_map_eq_one
  (parentSign childSign : Bool → Bool)
  (g : FundamentalGroup (Parent parentSign) (actualBasepoint parentSign)) :
  FundamentalGroup.map (parentInclusion parentSign childSign)
    (actualBasepoint parentSign) g = 1
```

The induced parent group homomorphism is also proved literally equal to the trivial homomorphism by `parent_fundamentalGroup_hom_eq_one`. Neither triviality, simple connectivity, a filling, nor a chosen fundamental-group presentation is an input to these statements.

## Genuine attaching family and quotient

`attachMap parentSign k` composes the actual `TwoKinkGeneratorTubes.tube` with the previously proved `BoundaryTubeMarking.torusCoordinates`, scaling the complete child's outer normal disk to the actual tube radius. The whole map is a closed embedding; the two entire images are disjoint by the previously proved actual tube disjointness.

`Next parentSign childSign` is the literal `FiniteMarkedAttachment.Space` for this explicit family. Thus its topology is the actual ordinary adjunction quotient of the disjoint sum of the two complete child blocks and the complete parent block. `nextTopology` exposes exactly the inferred original quotient topology, as an instance-reducible definition; it does not choose another topology or supply geometric data. The enlarged `synthInstance.maxSize` is an elaborator search-resource setting for this nested quotient expression.

Compactness and Hausdorffness follow from the existing finite-adjunction theorems applied to the now constructed actual family. Parent inclusion and each child inclusion are actual closed embeddings; the two child images are disjoint. None of these properties is an extra field.

## Actual child core disks fill the two actual tube centres

`traceCore k` is the actual child's outer-circle parameter with zero normal coordinate, valued in the corresponding component of the complete attaching trace. `childCore childSign k` inserts the existing actual global singular core disk into that component of the child sum.

`childCore_boundary` uses the proved `GlobalPlumbingFilling.coreDisk_boundary`. `coreFilling` is the actual composition of this disk with the adjunction child map. The quotient coherence and exact `torusCoordinates_core` formula give `coreFilling_boundary`: its entire boundary is the actual parent tube-centre circle, parameterized by the proved boundary-circle homeomorphism.

The existing explicit radial contraction of this actual filling produces the nullhomotopy. Precomposition with the inverse boundary-circle homeomorphism yields `attached_centerCircle_nullhomotopic` for the whole actual centre circle after parent inclusion. The child core remains the actual singular disk; an embedded ordinary filling disk is not assumed.

## Entire parent group map, derived from the two generators

`parent_kills_tubeBasedLoop` first uses the constructed child-disk nullhomotopy to kill the image of the unit-speed tube loop. Mapping the explicit connector–tube-circle–reverse-connector loop into the actual next space then gives the identity by path-class inverse cancellation.

The frozen based-tube comparison identifies precisely these connector-adjusted actual loops with the two free letters of the actual parent fundamental group. `parent_kills_free_generator` kills each such letter. `FreeGroup.ext_hom` then proves the composite homomorphism on all free words is trivial; the actual free-group isomorphism is surjective, giving the terminal assertion for every actual parent loop class.

This proves considerably more than filling two unspecified loops: the filled loops have been independently identified with the actual displayed free basis, and the conclusion concerns the entire actual parent group map.

## Frozen sources and verification

The two final proof-source hashes and declaration counts are in `source-freeze.json`. Run `python3 research/two_kink_actual_children/verify.py` from the project root for official Lean 4.35.0 complete source compilation and all 26 public axiom queries. The checker resolves the actual source closure, checks the frozen snapshots of the based-tube, fundamental-group, and tube-comparison dependencies, and compares source/configuration/provenance hashes. Results and fresh objects are in `evidence/`.

The imports keep the frozen research based-tube branch without simultaneously importing canonical copies of the same new constants. Old frozen proof sources, the reference library, and canonical aggregates were not edited. The archived `Inspect.lean.txt` was only an elaborator diagnostic and is not part of the exported proof batch.

## Scope

The result is an actual compact Hausdorff two-child attachment and a proof that its actual parent inclusion kills the entire parent fundamental group. It does **not** prove that `Next` is simply connected, compute the new space's fundamental group or its rank, give the complete manifold atlas across the simultaneous attaching edges, compare the tube coordinates with the required zero framings, or prove general Casson-handle standardness.
