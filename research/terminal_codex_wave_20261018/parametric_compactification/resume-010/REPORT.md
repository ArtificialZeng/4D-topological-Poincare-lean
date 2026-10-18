# Independent review of the actual original-map raw-entry producer

**Semantic review PASS for the exact bounded statements.** I found no
mathematical blocker in the complete 597-line `HandleRawEntry.lean`. This
reviewer authored none of the five target sources. Root owns acceptance;
no canonical integration is part of this review. The original Poincare
theorem remains incomplete.

The new source SHA256 is
`c3372cd8a944c7340047c8c07de524870495fdb364fe3f82e4df98b64ee88c7a`.
I read the full literal proof, `RAW_ENTRY_HANDOFF.md`,
`RAW_ENTRY_SOURCE_FREEZE.json`, `RAW_ENTRY_FINAL_FREEZE.json`,
`raw-entry-environment.json`, and the final author verification. All files
listed in the author final manifest match their recorded hashes.

The preceding four sources are byte-identical to the exact sources reviewed
in `resume-009`. Its root-acceptance receipt matches its verification,
report and final-freeze hashes, and all 39 controlled frozen artifacts were
rechecked. I explicitly reuse that accepted source-level mathematical
review for those four sources. All five target sources are nevertheless
freshly recompiled in this review; no previous target object is a fallback.
The exact five source identities are in `SOURCE_FREEZE.json`.

## The original parameter space and genuine geometric assumptions

`FixedGlobalEmbeddings U V` (`HandleRawEntry.lean:16–18`) is literally the
subtype of the original compact-open `C(U,X)` consisting of injective maps
which equal the original inclusion on points of `V`. Here `U` is an open
subset of a Hausdorff locally compact ambient `X`. The maps take values in
`X`; their images are not assumed to lie in `U`. `fixedGlobalInclusion`
constructs the actual inclusion member, including its injectivity and
fixed-set proof.

The chart is an actual `OpenPartialHomeomorph (Fin 4 → ℝ) X`. The explicit
geometric inputs are:

- The entire closed native sup-norm ball of radius five lies in the chart
  source, and its whole chart image lies in the original domain `U`.
- Every point of `∂([-1,1]²) × closedBall(0,5)` lies in the original fixed
  set `V` after applying the chart. This is the whole attaching-side collar
  through free radius five. It does not mean that all of the free-radius-five
  face with interior side coordinates is assumed fixed.
- The protected set `D : Set U` meets the compact handle only at its entire
  original source boundary, in the precise form of `hD` in the terminal
  theorem.

The proof does not supply this expanded chart/collar geometry from a closed
product-pair homeomorphism. In particular, the full radius-five chart-source
condition is not silently replaced by a smaller closed handle. `V` is a set,
and no openness of `V` is needed by this bounded statement.

The actual compact handle has unweighted coordinates
`((b0,b1),z) ↦ ![b0,b1,z0,z1]`, with `|b_i|≤1` and `‖z‖≤4`. Its coordinates
have norm at most four. `chartHandle` and `domainChartHandle` are the actual
chart map and its lift to the original `U` (`:24–69`). The required closed
embedding property follows from continuity, compactness of the actual
source, Hausdorffness and chart injectivity. It is not a caller certificate.

## The compact-open restrictions are produced

`originalRestriction` evaluates the same original global map on
`domainChartHandle`. Evaluation is jointly continuous in the actual
compact-open topology (`:71–74`).

`chartRangeNeighborhood` is the preimage of the compact-open condition that
the **compact handle restriction**, rather than the entire image of `U`,
lies in the open chart target (`:76–85`). It is open and has a proved
inclusion member. On this open neighborhood, `rawCoordinates` applies the
actual chart inverse to those original values. Its continuity uses the
inverse only on the chart target, where it is genuinely continuous
(`:87–97`). No global continuity of a partial-chart inverse is claimed.

The further `coordinateSmallNeighborhood` is an actual open compact-open
condition that the error in all four pulled-back coordinates has sup norm
less than `1/4`. At the inclusion the error is zero, giving its explicit
membership witness (`:99–115`). These are constructed open neighborhoods in
the original parameter topology, not assumed range/smallness predicates
attached to a caller-provided local embedding.

The tail estimate (`:137–154`) is valid on the entire original compact
source: its original tail norm is at most four, its tail error is less than
`1/4`, so its actual pulled-back tail norm is strictly below five. The
literal `chart_raw` equality identifies the charted raw coordinate with the
same original map value.

## Same-map wall exclusion and the center/component argument

`raw_fixed_sides` (`:162–173`) uses the original fixed set and attaching
collar to prove literal inclusion values on the original side boundary.

The key `raw_wall` argument (`:180–219`) concerns an apparent raw-coordinate
output with both side coordinates bounded by one and at least one on its
wall. The proven free-tail bound makes this output a point of the expanded
radius-five chart. Its chart value lies in **both** the original `U` and
the old fixed set `V`. The same original global map therefore fixes that
physical output point. Its image of the original handle input is that same
point by `chart_raw`. Injectivity of that very original map on `U` forces
the original input point to equal the fixed wall point. Chart injectivity
then shows that the original input was itself on its side boundary.

This is why the expanded collar is used: an apparent wall output may have
free coordinate beyond radius four. The argument cannot replace the old
collar point by a point known only to lie in the original compact handle.
It uses no premise `h(U) ⊆ U`; the particular comparison point is constructed
inside `U` from the chart/collar geometry.

`sideInteriorDomain` is the actual product of two open intervals with the
entire closed free-radius-four ball. It is preconnected, and it has the
explicit center witness `((0,0),0)` (`:221–265`). The raw-coordinate image
cannot meet the excluded closed side wall. Thus it is contained in the
union of two disjoint open sets: both side coordinates strictly inside,
or at least one strictly outside. The error bound at the actual center
places a point in the inside set. The standard preconnected-image theorem
then puts the whole image in that same inside set (`:265–290`).

This argument controls the whole connected source, not only a chosen path
or a single free-coordinate slice. The free-radius-four boundary remains
in this domain. The subsequent case split on original attaching boundary
versus interior gives both side bounds and the exact proper-boundary iff
for every source point (`:292–310`).

## Actual Emb2 entry and literal chart compatibility

`rawHandleMap` repackages those proved side bounds and the actual tail
coordinates as a map into the original `Space2`. Its coordinate equality
is literal (`:312–330`). Injectivity is derived by pushing an apparent
equality back through the chart equation and using the same original
global injection. Fixed-side values and proper-boundary iff are already
proved. They construct the actual original `Emb2` member; these properties
are not input (`:332–357`).

`rawIndexTwoEntry` is continuous into that real subtype of the compact-open
map space. Its chart theorem says precisely that charting this raw map
recovers the original global map on `domainChartHandle`. At the inclusion
it is exactly `inclusionEmbedding2` (`:359–376`). Raw entry requires the
attaching boundary fixed; it does not falsely require the original raw
map's free-radius-four face to equal inclusion. The accepted deformation
preserves the entire original source boundary relative to that raw map.

`exists_raw_indexTwo_restriction` (`:391–432`) pulls back any actual open
Emb2 neighborhood of inclusion through this constructed entry. It flattens
the nested open parameter restrictions through the actual open embeddings
and their homeomorphism onto range. This produces an actual open `P` in
the original `FixedGlobalEmbeddings U V`, its inclusion witness, and the
continuous raw restriction `e : C(P,Q)`. The recovered parameter equality
proves the literal original chart equation; the inclusion parameter is
still literal inclusion. No wanted local map, source reparametrization,
image-constancy or neighborhood-membership certificate is a caller input.

## Ambient and original-domain frontiers are derived

`coordinateHandleInterior` is the actual set with both side coordinates
strictly inside and tail norm strictly below four. It is open, lies in the
expanded chart source, and its chart image lies in the full compact
handle image (`:434–465`). The open partial homeomorphism makes that image
open in `X`.

If an original source point is outside the entire `sourceBoundary2`, it
has exactly those strict inequalities. Its chart image is consequently in
the ambient interior of the handle image, so cannot lie in its frontier.
This proves `chartHandle_frontier` (`:470–489`). The range of
`domainChartHandle` is the inverse image of the ambient handle range under
the open inclusion `U → X`. Continuity and openness give the correct
preimage-frontier identity, producing `domainChartHandle_frontier`
(`:498–516`). The terminal caller supplies neither a frontier certificate
nor a source-topology certificate. Its `hD` remains the explicitly stated
geometric protection condition for the chosen `D`.

## The terminal consumer and all seven conclusions

`exists_actual_indexTwo_handle_step` (`:523–595`) first applies the new raw
restriction producer to the already accepted actual
`originalIndexTwoNeighborhood`. The map `e`, its membership and the exact
compatibility equation are therefore outputs of the producer, removing
the previous four-file checkpoint's explicit raw-entry inputs.

It then invokes the frozen `exists_indexTwo_handle_addition` with the
actual derived closed handle and frontier theorem. That accepted chain
derives complete image constancy of the local deformation, constructs
joint source homeomorphisms, and uses the independently accepted root
closed-extension theorem to obtain ambient source homeomorphisms. The
global map remains the original global `h` precomposed with these actual
source homeomorphisms. No global output range condition is used.

The terminal output is an actual continuous compact-open family
`Ψ : C(P × I, C(U,X))`, with:

1. `Ψ(p,0)` equal to the same original input map.
2. Every time slice injective.
3. Original values at every point outside the interior of the actual compact
   handle in `U`.
4. Original values at **every** point of the protected `D`.
5. At time one, the literal original chart value on all side coordinates
   and the whole free-radius-one core.
6. The original inclusion parameter equal to inclusion throughout time.
7. Every time slice of every retained parameter in the prescribed global
   open neighborhood `Q ⊆ C(U,X)`.

For the seventh property, the already constructed family is curried again
in time. Compactness of the actual unit interval makes the condition
`∀t, Ψ(p,t) ∈ Q` open. Its inclusion witness follows from the exact
stationary inclusion formula and the original `Q` witness. The proof
shrinks and flattens the actual original parameter neighborhood, retaining
all preceding conclusions (`:550–595`). It does not input a trajectory or
assume that a pointwise-small initial map already has a controlled
trajectory.

The generic output predicate is continuity plus injectivity. No native
`IsEmbedding` conclusion is inferred from those two properties in an
arbitrary topological ambient space. An original topological embedding
retains that property under the actual source homeomorphisms. The output
also does not assert blanket fixation of all `V` beyond the protected-set
and support statements; its parameter **inputs** fix the original `V`.

This is the actual index-two single-handle raw-entry and correction
consumer. It does not construct expanded charts/collars from closed pairs,
produce finite handle geometry, consume other handle indices, or prove
finite fragmentation, full E–K, S2 or the original Poincare theorem. No
subsequent uniform-handle source is imported or reviewed.

## Review and prerequisite provenance

The new semantic read also checked the actual original `Emb2`, Source2,
Space2 and central/boundary deformation definitions. Relevant Mathlib
prerequisites inspected include compact-open range openness and currying,
connectedness of the actual closed ball, the disjoint-open-set
preconnected-image argument, openness of a partial-homeomorphism image
on its source, and the continuous-open-map frontier identity.

Target independence is literal: I authored none of the five targets. Some
older reused prerequisites were authored by this reviewer and have their
own independent accepted receipts. Root authored `ClosedExtensionFamily`,
which is selected from the accepted independent prefix, not rebuilt here.
The raw `CompactEmbeddingFamily` retains the accepted raw module identity;
its unused promoted counterpart is not additionally imported. No target,
reference, canonical module, dependency configuration or old evidence is
edited.

One malformed read-only shell command failed during source inspection
before the corrected read. It invoked no Lean and made no file write;
`failed-read-attempt.json` preserves the incident. Native logs and the
complete gate results are recorded below and in `verification.json`.

## Fresh native compilation and complete owner census

The official executable reports Lean 4.35.0, arm64 Darwin, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The independent runner creates
an initially empty own output prefix, removes the author's target prefix,
checks that none of the five target objects exists in any remaining
prefix, and compiles all five whole frozen sources with explicit `-o`.
The earlier resume-009 target prefix is not used as a fallback either.
Each whole-source log is empty: zero errors, warnings or other diagnostics.
No fresh reference module was needed, and no old library was rebuilt.

| Whole source | All native owned declarations | Public, noninternal |
| --- | ---: | ---: |
| HandleImageConstancy | 11 | 3 |
| HandleSourceReparametrization | 33 | 8 |
| IndexTwoSourceReparametrization | 41 | 10 |
| IndexTwoHandleAddition | 1 | 1 |
| HandleRawEntry | 88 | 20 |
| Total | 174 | 42 |

These counts were measured, not imposed. The native audit sets
`setExporting false` and iterates every constant owned by the five actual
modules, without filtering on public declaration names. It covers all
private and generated declarations: 105 private and 132 internal
declarations, which are overlapping categories. Each declaration is checked
by native `collectAxioms`, with only `propext`, `Classical.choice` and
`Quot.sound` allowed and observed. New axioms, unsafe, partial and
`implemented_by` declarations are rejected. The exact owner/name/internal/
private/axiom-set census matches the author's 174-row census. Its first
four owners also match the root-accepted prior 86-row census exactly.

All five independently fresh object hashes match the author's fresh object
hashes. The four unchanged objects additionally match the earlier
root-accepted independent objects byte for byte. This is a provenance
comparison after fresh compilation, not reuse of those objects in the new
target load path. The native loader selects all five target objects as
regular files from this review's own prefix.

The literal recursive source-header inventory exactly matches the native
loader: 5,585 modules, with 5 fresh targets and 5,580 reused dependencies.
The only module added to the previous source-header closure is
`HandleRawEntry`; the new explicit connectedness import was already in that
closure. Every reused source/object pair is identical to the earlier
root-accepted review's provenance, the author's recorded cache, and a frozen
independent receipt from the accepted prefixes. The exact prefix order is
preserved after the new own output prefix. No author/development target
fallback, promoted/raw duplicate CompactEmbeddingFamily import, or later
uniform-handle source is present.

All 57,759 independently locked source/object/native-artifact/compiler/
configuration/receipt hashes are unchanged before and after the gate. This
includes the old review's controlled artifacts and root-acceptance receipt,
the full author final manifest's listed evidence files, all actual reused
module source/object families and the official compiler/configuration
files. The author locked 57,667 paths; 57,666 are common and match exactly.
The omitted author-only path is its auxiliary `PriorLoader.lean`, replaced
by this independent gate's auxiliary command; 93 extra review/receipt paths
are locked here. The full differences are recorded in
`evidence/provenance-and-census-comparison.json`.

Raw compile, native loader and all-declaration logs are preserved with the
complete native census, per-owner census, source resolution, exact reuse
receipts and before/after hashes. There was one completed native attempt
and no failed Lean invocation. A final read-only recheck and full review
artifact/object freeze are recorded in `FINAL_FREEZE.json`.
