# Free normal-loop classification

Frozen source: `FreeNormalLoopClassification.lean`, SHA-256
`0f44176ccc8bd30386a8761d21c87454b1efd61f1c20eb4dc18b596298f53ab5`.
Namespace: `Poincare4D.FreeNormalLoopClassification`.
The sole new research dependency is the frozen `NativeWindingTransport`.
Canonical modules, original references, and configurations are unchanged.

## Proved statements

`normalMaps_homotopic_of_winding_eq` takes arbitrary actual continuous maps
`α β : C(loopCircle, FramingInvariant.PuncturedDisk r)` and the sole comparison
condition

```text
normalWinding (baseCircleLoop.map α.continuous)
  = normalWinding (baseCircleLoop.map β.continuous).
```

It proves `α.Homotopic β`. In particular, it does not assume equality of
`α 0` and `β 0`, positive-real target values, or equality of their radii.
There is no separate `0 < r` hypothesis: the given actual map supplies a
point of the punctured disk, hence a point of its positive-radius interval.

`peripheralParallels_homotopic_of_free_winding_eq` applies this result to the
actual normal radius and both signs of the plumbing. Its conclusion is a
homotopy of the actual `ChildNormalLoop.peripheralParallel` maps **inside
the actual `CoreComplement` subtype**. Avoidance of the core at every time
comes from the existing actual peripheral construction, not an additional
avoidance assumption.

## Proof construction

* `phaseCenteringHomotopy` subtracts `t` times a real representative of a
  target-circle map's actual value at zero. It is a continuous joint map,
  with the original and centered circle maps as its exact endpoints.
* The previously proved native winding transport gives equal winding for
  the two centered, zero-based actual interval loops. Injectivity of
  Mathlib's native `AddCircle.windingNumberIso` makes those actual paths
  homotopic relative to their endpoints. Descending their paths to the
  circle gives the centered circle maps exactly, on all circle parameters.
  Composing with the two actual centering homotopies proves the free
  phase-map homotopy. No free-homotopy classification is taken as input.
* The actual `normalCoordinates` homeomorphism identifies the punctured
  disk with `Ioc 0 r × loopCircle`. Its radial component is a continuous
  map to the genuinely nonempty convex interval `Ioc 0 r`. The established
  convex-set contraction gives a genuine joint homotopy between the two
  radial maps. Combining radial and phase homotopies and composing with
  the inverse homeomorphism proves the original normal-map homotopy.
* The existing actual peripheral-homotopy consumer then sends this
  homotopy to the core complement.

The intermediate APIs `circleMaps_homotopic_of_native_winding_eq`,
`pathToCircle_centeredLoop`, and `normalWinding_map_eq_angle` retain the
actual positive base-circle parametrization and native winding convention.

## Reproduction and scope

From the workspace root:

```text
python3 research/free_normal_loop_classification/check.py
python3 research/free_normal_loop_classification/verify.py
```

The direct source check uses official Lean 4.35.0 and has an empty diagnostic
log. The author gate freshly rebuilds the frozen native-transport dependency
and this entire source into `evidence/objects`, then queries all nine public
declarations. Results and before/after actual import/configuration hashes are
recorded in `evidence/verification.json`. This author gate is distinct from
independent peer review.

The completed author gate is **PASS**: the dependency and entire new source
both have empty diagnostics, all **9** public queries use only `propext`,
`Classical.choice`, `Quot.sound`, and all **4986** actual import-closure
sources plus **10** configuration/freeze/checker records have unchanged
hashes. The forbidden-token and unresolved-import lists are empty.

The result concerns actual continuous normal sections and actual peripheral
free homotopies. It does not assert ambient isotopy, preferred or zero
framing, or a completed four-dimensional recognition theorem.
