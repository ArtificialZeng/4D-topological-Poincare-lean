# DS003 independent proof review — PASS

Reviewed the complete immutable 225-line `DisjointCorridors.lean` and the exact
`DS-003-DISJOINT-CORRIDORS` task. No mathematical defect or added hypothesis was
found. This is a Codex internal **nonauthor** review: root proposed the
construction and DeepSeek authored this source; the reviewer authored neither
of its two theorems. This report is not root integration acceptance or a claim
of reciprocal Claude/DeepSeek review of other mathematics.

Source: `/Users/zeng/Lean4D-worktrees/deepseek-3/research/git_deepseek/DS-003-disjoint-corridors/DisjointCorridors.lean`

SHA256: `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`.

## Exact mathematical scope

`exists_locallyFinite_disjoint_open_thickenings` (lines34–200) retains the
original **arbitrary** index type and sets S/W. Its only geometric hypotheses
are a paracompact Hausdorff ambient space, locally finite pairwise disjoint
closed S, and prescribed open neighborhoods W. It actually constructs open U
containing each S, with closure(U i)⊆W i, pairwise disjoint **closures**, and a
locally finite U-family. It does not require a finite/countable index set,
metric structure, nonempty family, or preexisting desired corridors.
Normality follows from the genuine Mathlib paracompact/Hausdorff instance.
The empty index case is explicitly proved at lines198–200.

The proof's potentially delicate steps were checked in full:

- Lines64–102 construct controlled neighborhoods of every ambient point and
  use genuine `precise_refinement` to obtain a locally finite open cover.
- Lines104–146 regroup cover patches by their ORIGINAL centers' S-membership.
  A patch containing p∈S i cannot be centered outside the closed union or in
  another S j. Local finiteness of the regrouping is actually proved by a
  finite union of finite point-incidence sets; it is not assumed. Restricted
  LF justifies the closure-of-union calculation.
- Lines149–166 use LF to make the union of the OTHER closed S j closed, then
  normally shrink S i inside G i∩W i minus that union. LF passes to A and its
  closures.
- Lines168–187 delete other A-closures to get OPEN pairwise disjoint B i still
  containing S i; restricted LF supplies the needed closed union.
- Lines190–197 make a SECOND normal shrinking. Thus final closures lie in
  the disjoint B i, rather than merely the final opens being disjoint.
  Both prescribed-W control and final LF are derived explicitly.

`exists_disjoint_corridors_of_isClosedEmbedding` (lines208–221) directly
instantiates the theorem at the original embedding ranges, using
`IsClosedEmbedding.isClosed_range`. Closed embeddings, LF of their entire
ranges and pairwise disjoint ranges remain explicit, legitimate prerequisites.
It does not infer embedding from properness, or supply an actual proper ray.

A supplementary peer usage reader constructs the genuinely infinite nonempty
family S n={n} in discrete ℕ and invokes the theorem with ALL natural indices.
This is a compiled nonvacuity test, not an author-owned theorem or a geometric
ray/tube construction. The source's generic closed-image consumer should not
be described as a concrete ray instantiation; the supplemental infinite test
provides the contract's alternative nonempty infinite usage check.

## Actual independent kernel/safety verification

Official Lean **4.35.0**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
binary SHA `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
The fresh target prefix was empty, and the complete frozen source was compiled
into `evidence/objects/DisjointCorridors.olean`: exit0, EMPTY diagnostic log.
Its object SHA `1e84a96dbb57420ceb593b26c0963f9e02f55461adf0780755fbd768017d71d3`
reproduces the author object through our separate real compilation.

The native defining-module census includes **all4** target constants:
**2 public theorem declarations +2 generated internal simplifier declarations,
0 private**. Each was inspected for collected axioms and implementation flags;
only the standard `propext`, `Classical.choice`, `Quot.sound` occur. No target
axiom, unsafe, partial or implemented_by entry was allowed. The supplementary
usage theorem separately compiled with standard axioms and strict safety.
It is excluded from the author target's all4 census.

Actual target load: **3390 modules =1 fresh target +3389 old source/main
pairs**. Every old selected physical object AND its actual source matched the
read-only accepted860 bank; **0 current-native NOT_RECONFIRMED pairs**.
Existing compiler-family sidecars present on disk were included in the hash
lock. **23744** primary controls, and **23747** supplemental controls, stayed
unchanged before/after. Exact paths are in `evidence/actual-loader.json` and
`evidence/inherited-source-object-pairs.json`.

No author/development target object was on the search path. The failed
`DisjointCorridors_prev.lean` was only hashed to ensure preservation: it was
neither imported, compiled nor accepted. No old library source was rebuilt
and no whole-old-library declaration audit is claimed. The smaller native
inspection import set explains our3390 headers versus the author's4169;
there is no dropped target-owned declaration.

## Recorded harness event

The primary fresh source/all-owned gate passed on its first run. The optional
infinite-family reader initially misparsed a quoted namespace as a Name when
calling its inspection helper. The usage theorem itself had already compiled
and printed standard axioms. The reader-only typo was corrected and the
whole supplemental reader reran successfully; initial script, reader, log and
hash snapshot remain under `evidence/usage-initial-reader-name-error/`.
No author proof or old source/cache was changed.

## Remaining boundary

This supplies disjoint subordinate corridors for ALREADY disjoint LF closed
images. It proves neither embeddedness nor local flatness of the rays,
trivial normal/product tube charts, full Lashof B/S2, nor Casson standardness.
Those are separate geometric inputs. No proof change is requested.
