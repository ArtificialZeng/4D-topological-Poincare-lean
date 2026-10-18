# DeepSeek current intake — bounded read-only snapshot

Captured branch tip: **f6726f9269eec3f3032b8f20a5d2e5b7a7d0a0ca**
(`DS-001: engulfing UNBLOCKED; collar-fixing chart extension compiled`). No
build, CLI session, reasoning transcript, cache/WIP modification, or Git
mutation was performed. `snapshot.json` records exact paths and byte hashes.
This is intake inspection, not independent mathematical/kernel acceptance.

## What the 66/66 overlay actually establishes

All **66 copied DifferentialGeometry sources** match their original read-only
reference bytes. All 66 object paths currently resolve and their SHA256 hashes
were captured unchanged before/after reading: 33 point into the local `objects`
directory, 4 into inherited reference caches, and 29 are regular files in the
merged overlay. The final `merged_build.txt` has **40 `have` + 26 `OK`** records
and `FAILED: 0`. Thus there is real successful import/build work, but it was
not an empty-prefix fresh66 gate. The five additional Mathlib source/object
pairs also exist and are listed in the snapshot.

The author `CollarExtension` receipt reports official Lean4.35, source compile
exit0, empty diagnostics, **one audited owned declaration**, and
`AUTHOR_KERNEL_PASS_PENDING_PEER`. Its recorded source SHA
`da60af888aea9e54b81225d4a2284257bc7faf51fb4bbe92a024d06eeabb4496`
and target-object SHA match the actual files. The actual loader has5971
modules and includes the 66 overlay modules. The receipt explicitly says
**dependency_cache_hash_lock NOT PROVIDED**. No complete per-module original
build commands/raw logs, source/object hash freeze, empty-prefix rebuild, or
all-owned audit for the66+5 reference modules is supplied. Current source/object
pairs can be observed, but that does not certify that every reused `have`
object was produced from the captured source bytes under this environment.
The old `build_report.json` still lists29 failures from an earlier attempt;
it is historical, not a final provenance manifest.

The author receipt's start/end commit is700f783b, before the new source was
committed; the source is absent in that commit. Its actual recorded byte hash
matches the later f6726f92 source. This is an author worktree/hash gate, not
an exact immutable-candidate gate for f6726f92. Previous326-owned normal-tube
receipts concern a separate source and do not certify this overlay.

## New theorem and precise consumer gap

`CollarExtension.lean` is45lines. Its public theorem still **takes**
`NewmanConnectivity` and `relativeNewmanAt` as inputs. Its proof obtains
`⟨H,hfix,-,-⟩` from the protected-polyhedron producer, discarding both
`j '' K.space ⊆ H '' U` and compact moved closure. It returns only H fixingC,
open embedding `H ∘ j`, and equality to j overC.

Those returned conclusions are already satisfied by **H=id**, for everyj
that is an open embedding; no connectivity, codimension or K information is
needed for that identity witness. This is a direct semantic calibration, not
a new Lean gate. If the chosen finite edge is outsideU, that identity witness
does not engulf it. The source's leading comment says it instantiates the
proved `relative_newman_at`, but the theorem actually keeps `hnewman` as an
explicit argument. The latest handoff accurately acknowledges that larger
closure still has a `SimplicialGluing` failure; its prose overstates closure of
the chart-enlargement consumer.

Integration's `coord/tasks/DS-005-CONTRACTIBLE-CELL-ENGULFING.md`, proposed in
5117b9ef4d04cee03f6beb44a1ea2f5a67094f72, has proof SHA null and gates
NOT_RUN. Its preserved target requires original compactB in an existing chartu,
a contractible charted4-manifold, and an actual finite original1-spine in
chartj, and **produces** H fixingB, the actual containment
`j '' K.space ⊆ H '' range u`, and compact moved closure, with no hconn/hnewman
certificate as public input. No DS005 proof/source/receipt is present in the
captured branch. The task document is not present in the DeepSeek worktree.

Minimal correction is to prove that exact DS005 target: derive its enclosing
protected core/connectivity from contractibility and the actual chart, obtain
the relative Newman producer, and retain both containment and compact movement
in the output. Distinguish the two original charts: `u` is the old cell being
enlarged (`H ∘ u`), while `j` carries the new finite spine. Merely returning
`H ∘ j` does not enlarge the old cell image. No new support-inside-arbitrary-O,
chosen-ray zero-section, infinite assembly, or full tube producer follows.

Credit is appropriate for DeepSeek's local reference-cache repair/build and
one author-audited conditional corollary. It does not close DS005 or the
general manifold ray/tube producer, and is not claimed peer/native accepted.
