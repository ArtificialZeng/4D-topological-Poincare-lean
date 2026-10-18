# Proposed maintenance: retain the periodic tube's open extension

Author: `supported_avoidance`. This is a replacement-module trial, not a change
to canonical or any historical frozen source. The proposed source is
`ProposedExplicitPeriodicTube.lean`; its full namespace is deliberately the
original `Poincare4D.ExplicitPeriodicTube`, and its only import is the unchanged
`Poincare4D.BoundaryPeriodicTube`. It must not be imported together with the
historical module defining the same constants.

## Minimal change and mathematical reason

The proposal is feasible without additional Jacobian arguments or geometric
hypotheses. `CompactCoreTube.exists_uniform_openEmbedding` already constructs
an open V containing zero on which the actual `periodicFamily` is openly
embedded on the whole product `loopCircle × V`. The original radius proof
already derives that the entire closed disk of its small candidate radius
has its literal `(Re w, Im w)` coordinates in V.

The new theorem `exists_radius_with_open_extension` retains exactly these
witnesses in its conclusion, along with both former embedding conclusions.
The old `exists_radius` **statement is unchanged** and is now a consequence.
The public `radius` explicitly chooses the stronger theorem's witness.
Its positivity, width bound, closed embedding, and open-interior embedding
proofs take their facts from that same stronger witness. The definitions of
`transverseCoordinates`, `diskMap`, `tube`, `interiorTube`, `center`, and
constant `pushOff`, and their literal formulas, are unchanged.

Changing only the proof of the old weaker existential would not suffice:
`Classical.choose` is specified by its proposition, and the old proposition
does not expose the discarded V. The proposal really changes the selection
predicate. It does **not** prove that this new selected radius equals the
historical radius, nor identify a historical tube/foot/mark with its updated
version. After maintenance, all dependent objects consistently refer to the
same updated public `radius` and must be recompiled.

## New usable contracts, all proved from the actual construction

The proposed source preserves all 25 existing public APIs and adds 16:

- `exists_radius_with_open_extension`, retaining V, its openness and zero,
  all closed-disk membership, and the actual product open embedding.
- `openTransverse` and its openness, zero-membership, closed-disk membership,
  and `isOpenEmbedding_periodicFamily_openTransverse`.
- `closedDisk_mem_inverseLocus`, at every circle parameter and every point
  of the full closed normal disk, including its transverse boundary.
- `normalNeighborhood`, an actual open subset of the complex plane containing
  `closedBall 0 (radius negative)`, and its actual coordinate homeomorphism.
- `extensionCoordinates` with the exact inverse plane-coordinate equation.
- `ambientTube : C(loopCircle × normalNeighborhood negative, BoundarySpace negative)`,
  its proved open embedding, and `ambientTube_restrict` giving pointwise
  equality with the same `tube` on the **whole** original closed disk domain.

The extension map is the original `periodicFamily` composed with actual
coordinate homeomorphisms. It is not a newly chosen map from an embedding
specification. Neither an extension nor local-inverse hypothesis is added.
The coordinates of a plane point are read back by the actual inverse to
`planeCoordinatesOn`; `planeCoordinates_extensionCoordinates` proves this
reading is exact.

Thus the lateral tube-side issue identified in the preceding read-only audit
can be removed by coherent project maintenance: one has an open ambient
extension around every parameter of the selected closed tube. This does not
by itself supply the separate cut-fold boundary-to-S3 homeomorphism, whole
dumbbell local flatness, a global bicollar, or Kirby/preferred framing.

## Consumer assessment and risks

A direct search of the canonical sources found no external use of
`ExplicitPeriodicTube.exists_radius`, no external unfolding of that radius,
and no external use of its `choose_spec`. The external direct references use
the public positivity/width bounds, literal map formula, and embedding APIs.
The unrelated `PlumbingCornerModel.radius` is a different declaration.

Before the last appended boundary consumers, the actual reverse-import
closure had 43 proof modules (including `CutSeamEdgeChart`) plus the aggregate.
This is only a preliminary count. The consumer regression script recomputes
the graph from the final stable canonical baseline; it does not assume this
number or a manually chosen list. Historical research copies/snapshots are
not silently migrated or rewritten.

The main technical risk is stale objects, not a missing geometric premise:
new and old definitions have the same names but may have different chosen values.
Every reverse-import-dependent object and the aggregate must be rebuilt
together. The old public *types* should remain identical, while definitional
values may change. Frozen snapshots retain their historical constants and
proof objects as separate releases.

`proposed-module.diff` records every change from the canonical historical
module. Only this module is replaced in the planned full source mirror;
all other copied proof bodies remain byte-for-byte identical. A failed
consumer will be reported rather than adapted covertly or asserted equal to
its old value.

## Actual author checks

The source is frozen at SHA256
`e52f2f06b90beffa22f640fbd35b870d50c58f9ea3f364001ffe8cc4020b3fd3`.
`evidence/verification.json` records a fresh complete-source official
Lean 4.35.0 compile with empty diagnostics, all 41 public axiom queries using
only `propext`, `Classical.choice`, `Quot.sound`, zero forbidden tokens or
unresolved imports, and 4986 actual import-header sources / 5022 total tracked
hashes unchanged. This is author verification; root is independently reviewing
the proposed module.

Root independently accepted the proposed 1/41 module; its separate evidence is
in `research/explicit_periodic_tube_margin_peer_review/`.

## Final complete-mirror consumer regression: PASS

`consumer-evidence/verification.json` records the actual completed run against
the stable canonical **486 / 8182-query** baseline. Its source manifest was
copied before the experiment. All 529 local sources (486 Poincare4D proof
modules, 41 vendored reference modules, and the two local aggregate sources)
were mirrored. Exactly one mirrored module differs from the canonical source:
`Poincare4D.ExplicitPeriodicTube`, with the frozen proposed bytes above.

The actual reverse-import closure has **47 modules: 46 proof modules and the
Poincare4D aggregate**. Every one was freshly compiled by official Lean 4.35.0,
with exit 0 and empty diagnostics. No consumer proof body was edited. This
includes the final added `CutSeamEdgeChart`, `CutSeamEdgeBoundary`,
`UnitBallHalfSpace`, and `FootAwayHalfSpace` consumers. The exhaustive list and
the actual parsed import graph are in
`consumer-evidence/reverse-import-closure.json`; every compiler command and
exit is recorded in the final verification JSON, with a separate empty log.

All **25 historical public API type outputs are byte-for-byte identical**
between independent old-canonical and new-mirror environments. This compares
types, not the old and new chosen values. The fresh aggregate passes all
**8198 axiom queries** (8182 original plus 16 added declarations), using only
`propext`, `Classical.choice`, and `Quot.sound`. There are zero forbidden tokens
in the proposed source and zero unresolved imports. **6780 actual import-header
sources and 12172 total tracked source/config/cache hashes** are unchanged
before/after; all original canonical sources remain unchanged.

The first attempt stopped before proof elaboration because a sparse local
Poincare4D object prefix hid an unaffected canonical import. It is preserved
under `consumer-evidence/attempt-01-incomplete-local-object-namespace/`; it is
not counted as a successful run. The successful run starts with a complete
copy of the ordinary canonical local object cache, then removes **all**
objects and sidecars of the 47 affected modules before rebuilding them.
Unchanged cache objects are explicitly hashed against their canonical source
objects and rechecked afterwards. No reference namespace or package was
shadowed with an incomplete directory.

`consumer-evidence/fresh-affected-object-hashes.json` identifies only the 47
fresh compiler outputs. The script's broader `fresh-object-hashes.json` records
the final working cache, which also contains the reused unaffected objects;
the two sets must not be conflated. This is an author maintenance regression,
not a fresh semantic peer audit of every historical canonical proof.

The experiment makes the planned coherent migration reviewable. Canonical,
reference, configuration, aggregate, and original audit source files were
never edited by this trial. Historical snapshots retain their weaker choice;
formal promotion and its new whole-engineering gate remain root's next action.
