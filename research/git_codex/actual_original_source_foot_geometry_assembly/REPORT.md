# Actual source-foot geometry assembly

Status: **AUTHOR_COMPILED_CONDITIONAL_SUPPLIER**. This is the actual geometry and restriction consumer of the frozen finite planar target. It does not supply finite planar motion or the final original theorem.

The exact raw is `ActualFiniteSourceFootTarget.lean` at `e4b1c177ee83b33fbf5d0739351b67ee4f4623c6`. Its bytes, source/object/log receipt and effective provider are checked by `environment/verify_receipts.py`.

## API

Import `ActualSourceFootNormalizationAssembly`.

```lean
Poincare4D.ActualOriginalFiniteSourceFootNormalization.actualSourceFootNormalization_of_planar
  (hPlanar : finitePlanarClosedDiskTarget) : actualSourceFootNormalizationTarget
```

This theorem has exactly one conditional input. For the caller's same cap, packet P, compatible G, positive cut a, CutRadius proof ha, n and equivalence κ, it returns `Nonempty (ActualSourceFootNormalization cap P G a ha n κ)`.

`SourceFootGeometryCore` derives strict inclusion of every **whole closed source foot disk** in the open unit disk from `source_interior_radius G ha`. It derives pairwise disjointness from `actual_source_disjoint G` and `a < G.delta`. The same module proves whole target closed port disks lie strictly inside the literal `FiniteKinkPorts.outerRadius n` disk and are pairwise disjoint, using the actual finite-port center bounds/separation and actual port radius. The main theorem transports target labels through `κ.prodCongr (Equiv.refl Bool)` and calls hPlanar on `P.representatives × Bool`.

`PlanarDiskRestrictionCore` proves entire closed-disk membership iff from the exterior formula and injectivity of the global h. The proof constructs the exterior preimage `Q⁻¹ • star (h z)` explicitly. Whole closed-foot image equality uses the inverse displacement `(a/b) • star (y-t)`. Homeomorphism preservation of interiors then gives whole open-foot image equality and the actual open-foot membership iff for arbitrary ambient points.

`SourceFootOutsideCore` restricts **that same h** to the genuine whole source disk and then to the actual `OutsideBase G a`, obtaining `FiniteKinkPorts.Base n`. Target outside membership quantifies over every actual target label; κ.symm supplies its source label. The inverse is the restriction of the same disk homeomorphism's inverse, with both continuity proofs supplied. `outside_eq` is pointwise rfl. The exterior formula holds on the actual Circle; the full foot formula holds for every `‖u‖ ≤ a` with the frozen source membership proof.

No label is selected. Every statement quantifies over n without assuming `0 < n`; the empty-label case is included. There is no successful disk map, outside map, containment, disjointness or foot formula supplied independently by the caller.

## Final official evidence

All five final receipts are exit0, zero warnings, standard axioms only:

| Module | Receipt |
| --- | --- |
| SourceFootGeometryCore | 002 |
| PlanarDiskRestrictionCore | 002 |
| SourceFootOutsideCore | 002 |
| ActualSourceFootNormalizationAssembly | 001 |
| AuditActualSourceFootNormalizationAssembly | 001 |

The strict gate reports `ALL34/private0/generated22/closure19653/std3/no_unsafe`, checks all declarations in the five owned modules, the exact one-hypothesis raw type and 23 actual transitive supplier edges. The gate does not replace a missing supplier with a check that its name merely exists in the environment.

The source-bound verifier passes all five final source/snapshot/log/object/environment/wrapper bindings, the frozen raw Git bytes, three immediate providers and two inherited library object origins. The two library origins reuse the validated compatibility overlay; their reference source hashes are recorded, but no new library source receipt or full-library acceptance is claimed. Legacy immediate-provider receipt fields that were never present remain explicitly recorded as missing.

The environment is the validated root environment with only this scope's unique objects directory prepended. Provider order, compatibility alias metadata, wrapper and finite guards remain intact: 240 seconds, 8 GiB, 8M heartbeats, with previous killed-build refusal preserved. No provider was replaced and no library was rebuilt. The largest final recorded RSS is 4,756,062,208 bytes.

## Preserved history and limits

`SourceFootGeometryCore001` failed on the choice of the closed-ball interior theorem; 002 uses the appropriate `interior_closedBall'`. `PlanarDiskRestrictionCore001` had two ordinary `simp made no progress` errors after over-expansion; 002 uses explicit expressions before star/smul reduction. `SourceFootOutsideCore001` was mathematically accepted with two style warnings; 002 removes those warnings. All attempts, snapshots and logs remain available. The main theorem and strict gate passed on their first attempts.

The prior runtime capacity fault was recovered once, as instructed. It did not recur. No model, account, provider or guard fallback was used.

Only `finitePlanarClosedDiskTarget` remains conditional here. The genuine finite planar motion producer, root's radial/common-cut consumer, original normalized Ready assembly, prescribed framing, smoothness, and the full theorem are outside this contribution. Independent semantic review is pending.
