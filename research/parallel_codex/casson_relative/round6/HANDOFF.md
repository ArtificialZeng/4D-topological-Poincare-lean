# Round six checkpoint: actual ambient charts across the whole cap seams

**The full setwise Filled / retained closed solid-torus pair is still
unproved.** The new checked geometry is local flatness of the existing old
spanning disk at BOTH complete closed caps and EVERY cap/parent seam point.
It is a prerequisite for the full ambient disk neighborhood, not that
whole neighborhood or an unknot/framing certificate.

The terminal theorem is
`Poincare4D.Round6AmbientCapCharts.originalCap_local_flat`
in `AmbientCapCharts.lean:189`. For every `sign` and every old cap parameter
`p : Bool × HandleDisk`, it constructs an actual
`OpenPartialHomeomorph S3 E3` whose source contains the corresponding point
of the OLD `GeneratorFiniteSpanningDisk.finiteSpanningDisk sign`, and proves
for **every** sphere point in that open source:

```
x ∈ range (finiteSpanningDisk sign)  ↔  (e x) 2 = 0.
```

There is no neighborhood, disk embedding, chart, framing, or pair-existence
hypothesis. `HandleDisk` is closed, so this covers the entire attaching
circle of each cap as well as its interior. The same two constructed charts
cover the complete caps and extend into their actual parent ribbons. The
full longitude is retained, including both periodic joins.

## Actual construction and consumer chain

Write `r = smallRadius (FiniteSingleCancellation.tubeRadius sign)`.
The finite consumer discharges all conditions from sign. Set

```
eta = (min protectedRadius outsideRibbonRadius - r) / 4 > 0
v ∈ [-r/2,r/2]
a(v) = sqrt(r*r-v*v) > 0.
```

`ActualCapNeighborhood.lean` constructs whole actual child disks at normal
points `±a(v)+i*v`. Their norm is **r**, so these are genuine boundary caps
in the old small-radius Filled model, not interior caps. Their middle
slice is exactly the old `capMap`.

Across each complete cap boundary, the construction continues into the
actual full protected parent tube at unchanged longitude and normal point
`±(a(v)+eta*t)+i*v`, `t∈[0,1]`. This point has norm at least r and lies
strictly below the protected radius and below the page's ribbon radius.
It is therefore outside the removed open tube. The actual adjunction seam
equation is proved for **every** longitude and v. A boundary/interior
argument puts the entire parent continuation, as well as the whole child
part, on the actual cancelled S3.

`CapProductAcrossSeams.seamProduct` is a concrete closed embedding

```
Bool × closedBall (0:Complex) 2 × [-r/2,r/2] -> actual Filled.
```

Its source is the ordinary product disk, not an assumed thickening
structure. It is constructed by a compact cover: the radius-one child disk
and the literal radial annulus 1≤|x|≤2. Actual quotient injectivity and the
complete parent/child cross fibers are proved to equal the cover's fibers;
then the continuous map descends. The resulting map is injective on the
whole product, across both seams and across different v leaves.

`seamProduct_mem_compression_iff` proves the important clean intersection:
inside this whole 3D product, membership in the **entire old compression**
is exactly v=0. The proof handles every cap/cap, cap/parent and
parent/parent possibility in the original adjunction, using the old exact
whole-tube/page theorem. This is stronger than middle-slice containment.

`FiniteCapSeamConsumer.finiteSphereProduct_mem_spanningDisk_iff` consumes
that theorem for the existing OLD finite spanning disk. The actual product
is also transported to the SAME original
`FiniteSingleCancellation.Filled sign` by `finiteToSmallFilled.symm`:
`finiteFilledProduct`. Its pointwise `finiteBallCoordinates` equation and
its clean old-disk membership theorem are proved for every product point.
No comparison with the old `cancellationBall` coordinate formula is needed.

`AmbientCapCharts.capChart` takes the OPEN interior |x|<2,
-r/2<v<r/2 of each constructed product. Invariance of domain in dimension
three proves its image open in the actual S3. The product embedding and an
explicit E3↔Complex×Real coordinate homeomorphism give an actual ambient
open partial homeomorphism. `capChart_disk_iff` proves the exact entire-old-
disk plane equation. `capChart_contains_originalCap` identifies every old
cap point through the already proved `finiteCompressionHomeomorph`; the
terminal `originalCap_local_flat` calls these actual results.

## Exact remaining target and gap

The eventual target remains a homeomorphism from the SAME original
`FiniteSingleCancellation.Filled sign` to the standard compact ball/handle
which sends the ENTIRE retained corrected outer-mark range onto the whole
standard attaching solid torus, including its closed normal-disk edge.
Setwise equivalence comes before prescribed pointwise marking. No such
homeomorphism or inverse has been constructed here.

The new charts do **not** cover the entire remaining Hopf-annulus page,
the outside graph away from these seam collars, or its original outer
boundary. A coherent product neighborhood of the entire old disk, including
boundary half-plane charts, remains to be built. Whole retained-torus
comparison and the ambient S3 unknotting map then remain. No global
normal-orientation, zero-framing or pointwise marking conclusion is drawn.
Arbitrary authenticated geometric Casson standardness and four-dimensional
Poincare remain unproved.

`NEXT_CONSTRUCTION.md` records a concrete continuation using the actual
weighted local phase, the matching outside normal phase, moving cut ends,
and a moving outer strip. That continuation is explicitly **unproved**.
In particular it records why the separately chosen old radius-change
homeomorphisms cannot simply be assumed jointly continuous. This is a
constructive gap, not a full-pair obstruction. No negative linear ansatz
has been extended.

## Compilation, axioms, and exact provenance

From this worker directory, reproduce the full check with:

```
python3 round6/verify.py
```

It uses the official project
`toolchains/lean-4.35.0-darwin_aarch64/bin/lean` (commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib pinned to
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
`final_evidence/verification.json` records the exact absolute Lean commands
and output paths. `final_evidence/environment.json` records the complete
ordered LEAN_PATH. It compiles the COMPLETE four new proof sources in
order into NEW `round6/fresh_objects/`, then compiles `AxiomAudit.lean`.
All proof-source diagnostics are empty. All **58 explicit public
declarations**, including the public abbreviations, are queried; only
`propext`, `Classical.choice`, `Quot.sound` occur. No prohibited proof token
occurs in the completed sources. This is an author PASS, not an independent
review.

The old 28 `generator_whole_disk_objects` are reused read-only and match
the old author's frozen source/object evidence. The other actual research
cache modules are the flat old bridge prerequisites (including RadiusChange,
SeifertSurface, Compression/Boundary/Sphere), the three reference cancellation
objects, the two explicit cancellation objects, standard triangular cut,
triangular body/ball, and SliceFoldComparison. **No old cache was freshly
recompiled. No round-one through round-five object is imported.**
`final_evidence/import-resolution.json` identifies every actual resolved
import with its source and object paths; `reused-object-hashes.json` gives
all 6,281 selected read-only object hashes (including canonical, package and
official standard-library caches). The 6,326 tracked header/config hashes
are unchanged before/after. The old whole-disk chain remains provisional
frozen author-PASS reuse while root's independent semantic/fresh review is
pending; this check does not assert that review has passed.

Exact completed source hashes:

```
ActualCapNeighborhood.lean ea1da0feb166691f3f50fa647e60c20d227e908fe5811098b3383f22998c393e
CapProductAcrossSeams.lean 9c4fbca60a095b765396036f08a2e596eb1a93c49dbf5fba911ab30f95f0f4b1
FiniteCapSeamConsumer.lean 322dd05cc22a26191dc492741609664d69b4dee10b8e4edb5e2efbd90f0fb559
AmbientCapCharts.lean 8b6cd684b239e905d3eef2a9af9c9ff6a4064064474f32ff8410d729b74af81a
```

All earlier proof work is unchanged. `prior-freeze.json` captures and checks
the 206 prior round-three/four/five files from the start of round six.
`prior-full-freeze.json` additionally snapshots 281 worker files; all 280
static files are unchanged. Its single exception is `events-round6.jsonl`,
the active coordinator JSONL run log outside the round6 artifact directory.
The runner continues appending `item.completed` events while this task runs;
it is not a frozen prior proof artifact and was not edited by these commands.
The exception is explicit in `prior-static-check.json`.
Round five remains intentionally interrupted, not a mathematical failure.
Its unfinished source and every log are preserved. Round-six failed draft
snapshots and probe diagnostics are also retained in `evidence/`;
`Probe.lean`, `Probe2.lean`, `Probe3.lean` are scratch checks, not claimed
proof deliverables. `FREEZE.json` freezes this completed checkpoint.
No shared source, earlier object, global configuration, commit, publication
or submission was modified or performed; no worker was spawned.
