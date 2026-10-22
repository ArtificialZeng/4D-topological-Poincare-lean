# Original raw generic Whitney filling: compiled CP1–CP3

The exact original-input contract is proved through CP3. The public theorem is
`Poincare4D.OriginalRawGenericWhitneyFilling.originalRawIsolatedFinal` in
`source/IsolatedOriginalConsumers.lean`. This is an author-compiled packet,
available for root's independent substantive review.

The raw inputs remain the original half-space-model ambient manifold, original
`O/T/Q/S/a/b/A : TubeArcData` geometry, and original continuous `D : ClosedDisk → X`
with its old circle boundary equation. All three frozen targets have exactly
the same raw input prefix. There is no raw `WholeCollar`, interior filling,
protected injection, generic map, no-triple assertion, normal form or successful
isolated packet premise. There is no `Boundaryless` hypothesis on the ambient.

## Actual mathematical construction

CP1 calls C3's proved `ActualMatchedWhitneyCollar.original_raw_whole_filling`
on the original `A/D`. Its actual output choices `C/E/F/N`, boundary comparison,
original edge parametrizations and open whole-frontier collar agreement are
retained. It then calls the sealed preceding
`ActualEmbeddedCollarGenericDisk.actualGenericDiskFinal` on those same choices.
The output is a global smooth complex-source map, derivative injection and
target interiority on the literal `planeCoordinates ⁻¹' lens`, native tangent
self-transversality, finite actual self-pairs, their actual free swap involution
and finite actual double-point images. It also retains the actual compact
protected carrier `K`, the closed embedding of `C` on `K`, and a continuous
homotopy from the produced `F` to the restricted map fixed on the open
whole-frontier neighborhood `interior K`.

CP2 derives the hypotheses of CD's actual proved
`finiteTripleExclusionTarget_holds` for the same CP1 map `d`. Set
`S = planeCoordinates ⁻¹' lens`, `P = planeCoordinates ⁻¹' K`, and
`U = (planeCoordinates ⁻¹' interior lens) \ P`. Compactness of `S`, openness
of `U` and `U ⊆ S` are proved. A point of `S \ U` lies in `P`: if its lens
coordinate is not interior, it lies on the frontier and hence in `interior K`.
The original map's equality with the same embedded `C|K` therefore proves
injection on `S \ U`; this is derived, not assumed. The actual supplier gives
the relative no-triple replacement `γ`. Its homotopy is fixed outside `U`, so
`γ` equals the same `C` on `K`. Concatenating it with the actual CP1 homotopy
preserves `F`, its exact original edges and the open fixed collar. The target
also explicitly states that any three preimages in `S` with equal images have
two equal source points.

CP3 adds data to this same CP2 map without changing any of its choices. The
actual no-triple assertion first proves that a fiber at a self-pair has exactly
its two source points, and that any other self-pair with that target image is
the same pair or its swap. The existing
`SimultaneousSphereArcs.finite_matching_representatives` is reused on the actual
finite self-pair subtype. Its chosen representatives are in bijection with
the actual double-point images. C3's actual
`normal_form_of_actual_self_pair` then supplies simultaneous coordinate axes
for the original two source branches at each selected pair.

The compact exclusion step is proved here. At a selected pair `(x,y)`, choose
`ρ = min nf.radius (dist x y / 3)` and disjoint source balls of radius `ρ`.
The complement of their union in the entire compact `S` is compact. The
no-triple fiber theorem shows its image misses the selected double point.
Remove that compact image from an open target neighborhood and the actual
normal-form chart source. Intersect each source ball with the preimage of
this shrunken target set. The resulting two open branch neighborhoods obey
the actual normal-form formulas and satisfy, for every `z ∈ S`,

```text
d z ∈ target i ↔ z ∈ source_left i ∨ z ∈ source_right i.
```

Thus there is no hidden third source sheet anywhere in the actual compact
source. Finite Hausdorff separation of the actual double-point images, followed
by these shrinkings, makes all chosen target neighborhoods pairwise disjoint
and isolates each actual image. All 31 fields of `IsolatedDoublePointPacket`
are constructed. The empty self-pair family is also covered.

The topological lens/disk comparison `E` is retained as topological data.
Derivatives and complex-source comparisons use the actual real continuous
linear equivalence `planeCoordinates`. The homotopy starts at the actually
produced/inserted `F`; no homotopy from `D ∘ E` fixed on an open collar is
claimed from the mere old boundary equation on `D`.

## Compiled checkpoints and evidence

| Checkpoint | Official compiled gate | Owned declarations |
| --- | --- | ---: |
| CP1 | `build/AuditOriginalRawGeneric-001.json` | ALL7 |
| CP2 | `build/AuditOriginalNoTriple-001.json` | ALL16 |
| CP3 | `build/AuditIsolatedDoublePoints-001.json` | ALL76 |

The final audit covers every owned declaration in 17 proof/target/consumer
modules, including 13 generated declarations (there are zero private declarations);
all three audit modules introduce
zero declarations. It checks transitive axiom dependencies against exactly
`propext`, `Classical.choice`, `Quot.sound`, and rejects owned axiom declarations,
unsafe constants, partial definitions and `implementedBy`. All 20 local modules
have source-bound successful final receipts and compiled objects. Exact expanded
raw consumers compile for all three frozen targets; the supplied-geometry
consumer also expands the preceding actual generic producer's type with the
literal source set.

The compiler is the official Lean 4.35.0 release, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, binary SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
The wrapper sets `autoImplicit=false`, 8,000,000 heartbeats, a 240-second
watchdog and a 5-GiB RSS bound. Across 25 recorded Lean attempts the observed
maximum RSS was 4,400,660,480 bytes. There were three failed attempts and no
locally recorded Lean watchdog kills. The host's reported bounded execution
stop is retained in the same-session continuation record; it is distinct from
the wrapper's per-Lean-process receipts.

All failures remain with their exact source snapshots, logs and receipts:

- `OriginalRawGenericTarget-001`: an existing dependency directory shadowed
  the already compiled `DifferentialGeometry...FiniteRefinement` module. The
  existing verified object directory was prioritized; no dependency was rebuilt.
- `ActualPairRepresentatives-001`: a source parser error, corrected before 002.
- `FiniteIsolatedDoublePoints-001`: record layout and implicit `Pairwise`
  application errors, corrected before 002.

The source hashes of all frozen targets are unchanged. The first successful
target compile precedes the first corresponding Core proof attempt. CP1/CP2
remain sealed with their original archived environments. CP3 adds only C3's
existing normal-form object directory; it does not rebuild or change CP1/CP2.
Every receipt is checked against its own archived environment rather than
misreporting the current search path as its historical configuration.

The first delivery-verifier run rejected an overly strict comparison of the
old and new configuration dictionaries: CP3 also records the same added object
directory in a descriptive metadata field. The checker now verifies that exact
metadata addition as well as the sole search-path addition. Its failed script,
traceback and receipt are retained as `build/verify_delivery-001.*`; the
successful corrected run is retained as `build/verify_delivery-002.*`. These
are verifier runs, separate from the 25 Lean attempts. Their snapshot and log
hashes are also checked before final sealing.

`environment/reference-inputs.json` pins 11 named actual supplier modules by
current source, compiled object and successful receipt hashes, with local
snapshots. `verification.json` records the checked counts and final bindings.
The preceding embedded-collar packet's entire 154-entry manifest is unchanged.
Only this exclusive scope was written; no Git, model dispatch, dependency
rebuild or foreign author edits were used. Host commit identifiers in the task
records are reported provenance, not Git-verified claims.

## Exact residual DAG

CP1, CP2 and CP3 of this frozen contract are proved. This packet does **not**
promise that every actual self-pair source point lies in the interior of the
lens. The branch neighborhoods are open in the global complex source and
their no-hidden-sheet assertion is restricted to the literal compact `S`.
Native self-transversality, no triples and an embedded protected collar do
not by themselves discharge this extra source-interiority requirement.
Root's separate protected boundary-curve avoidance task supplies that later
condition. This packet is not labelled a completed kinky-handle/Whitney immersion.

After that separate avoidance step, the remaining project DAG includes
prescribed Whitney framing, embedded/disjoint Whitney disks, DET and sheet
clearing; then Whitney moves and geometric handle cancellation/M3; then the
same-`W` product construction and original Freedman theorem. None of those
conclusions is claimed here.
