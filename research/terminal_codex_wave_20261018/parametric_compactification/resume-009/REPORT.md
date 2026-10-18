# Independent review of the four-source handle reparametrization chain

**PASS for the exact bounded statements in the frozen sources.** I found no
mathematical blocker. I authored none of these four targets. This is a review
result for root's acceptance decision, not root acceptance or canonical
integration. The original Poincare theorem remains incomplete.

The target is exactly the four-file author manifest
`SOURCE_REPARAM_FREEZE.json`, whose SHA256 is
`7d7f17ded205d48974d4858d77ca608e0d2e04f20fa73fb4d51a17bff4aa368c`.
The literal source hashes are recorded in this review's `SOURCE_FREEZE.json`
and `source-sha256.json`. I read all four whole sources, the frozen author
handoff, manifest, environment and completed verification. I also read the
accepted closed-extension consumer and relevant actual prerequisite
definitions. No target body or prior evidence was edited.

## Image constancy is constructed

`HandleImageConstancy.lean:105` has the actual unit closed ball of an arbitrary
finite-dimensional real normed space as source, the same ambient space as
target, a jointly continuous family, injective slices, and boundary values
equal to their time-zero values. It inputs no equality of ranges,
surjectivity or extension.

For a target value outside the time-zero boundary image, every preimage at
any time lies in the **open** unit ball: equality of its norm to one would
contradict boundary fixation. The auxiliary total map preserves the time
coordinate. The accepted Milnor parametric invariance-of-domain theorem is
applied to `I × ball 0 1`, with continuity proved only on that actual open
domain and fibrewise injectivity supplied by the original family. The
arbitrary value of `diskMap` outside the disk has no role in this application.
There is no invariance-of-domain application directly to the closed disk.
The total interior image is open, so its pullback under `t ↦ (t,y)` is the
open time-membership set (`:69–101`).

The same time-membership set is closed: the equation `F(t,x)=y` cuts out a
closed subset of the compact product of the unit interval and closed disk;
projection has compact, hence closed, image in the interval (`:52–67`).
For a target value in the original boundary image, membership at every time
follows directly from the fixed boundary. Otherwise clopenness and
connectedness of the actual interval give equality of complete ranges
(`:111–127`). The norm is the native norm; in the four-dimensional consumer
it is the sup norm.

## The source inverses are actual compact-family inverses

`HandleSourceReparametrization.lean` uses a Hausdorff parameter space, the
actual finite-dimensional closed disk, continuous `F(p,t,x)`, injectivity and
the same fixed-boundary condition. Range equality is a consequence of the
first file (`:23–28`).

The forward source map takes `F(p,t,x)` through the inverse of the actual
time-zero compact-family graph. The backward map takes `F(p,0,x)` through
the inverse of the actual time-dependent compact-family graph (`:63–74`).
Membership in each graph image is proved from the derived range equality,
not supplied as an input. These inverses are the accepted
`CompactEmbeddingFamily.inverse` on their actual image subtypes; they are
not arbitrary choices of extensions to an ambient target. The graph domains
retain the parameter, and no compactness assumption on the whole parameter
space is introduced.

The two literal formulas (`:76–84`) and injectivity prove the inverse laws
of `diskSourceReparametrization` (`:87–97`). Both joint evaluation maps are
continuous. Its public formula is precisely
`F(p,0,r(p,t,x)) = F(p,t,x)`. Time zero, the entire norm-one boundary, and
every stationary parameter give literal identity equalities (`:110–130`).
No source homeomorphism, constant-image certificate, or desired inverse is
an input.

## The complete Source2 boundary is identified

The actual accepted source is `Source2 = SidePair × closedBall 0 4` in the
two-dimensional sup-norm spatial model. `IndexTwoSourceReparametrization`
constructs the coordinate map

`((b0,b1),z) ↦ ![b0,b1,z0/4,z1/4]`.

`source2DiskHomeomorph` has the explicit inverse given by the first two
coordinates and `4 • ![x2,x3]`, with both inverse laws and both continuity
proofs (`:14–82`). Its norm is
`max (max |b0| |b1|) (‖z‖/4)`. The boundary equivalence (`:84–107`) is exactly

`‖coordinate x‖ = 1 ↔ (|b0|=1 ∨ |b1|=1) ∨ ‖z‖=4`.

Thus both attaching-side coordinates and the entire original radius-four
free face are included. The proof does not replace this boundary by only an
attaching side, nor substitute a Euclidean L2 sphere.

The accepted actual `originalIndexTwoDeformation` is conjugated through
these source coordinates and the actual injective ambient coordinates.
Slice injectivity and fixation of the whole disk boundary are proved from
the accepted deformation's corresponding properties (`:115–137`). The
constructed disk source homeomorphism is then conjugated back to the same
`Source2`. Ambient-coordinate injectivity removes the coordinate map and
proves the literal formula

`e (indexTwoSourceReparametrization e t x) = originalIndexTwoDeformation(e,t)(x)`.

Both joint directions, zero time, complete source-boundary fixation and the
inclusion parameter are proved (`:139–200`). The actual open neighborhood
and its inclusion member come from the accepted index-two deformation;
they are not newly postulated output certificates.

## The final consumer and its exact entry assumptions

`IndexTwoHandleAddition.lean:25` retains these explicit inputs:

- A jointly continuous original global family `h`, with injective slices.
- An actual closed embedding `j : Source2 → X`, and the geometric condition
  that points mapping to the frontier of its image lie in the entire
  `sourceBoundary2`.
- A map `μ : Space2 → Y`, a continuous original raw local restriction
  `e : C(P, originalIndexTwoNeighborhood)`, and the exact equation
  `h(p,j x) = μ(e(p)(x))`.
- The whole protected set `D`, with `j x ∈ D → x ∈ sourceBoundary2`.

The theorem constructs `r(p,t)` from the preceding actual producer. It
proves joint forward and inverse continuity and obtains the frontier
fixation required by the accepted `ClosedExtensionFamily` from the explicit
geometric condition. That accepted theorem supplies the actual ambient
homeomorphisms `R(p,t)` (`:48–77`). The global map is defined as the same
original map precomposed with this homeomorphism:

`G((p,t),x) = h(p,R(p,t)(x))`.

Joint continuity is composition. Global injectivity follows from the
original injectivity and `R(p,t).injective` (`:97–98`), without a target
overlap assertion or an attempted gluing of injective pieces. Every point
outside `interior (range j)` is fixed by `R`, which is stronger than merely
fixing points outside the handle image. Every point of `D` is fixed as
well: points in the carrier use the complete source-boundary result, and
points outside it use exterior fixation (`:81–86`). All these statements
give the corresponding old values of `G`.

The literal local equation is `G((p,t),j x)=μ(Ψ₂(e(p),t)(x))`; at time one on
`‖x.2.val‖ ≤ 1`, it is `μ(inclusion2 x)`. It becomes an ambient identity
correction when the application's chart identifies that inclusion with the
desired ambient inclusion. Zero time and every inclusion parameter give
literal identity for `R` and unchanged `h` for `G` (`:87–121`).

One scope distinction is necessary. In arbitrary topological `X,Y`, the
literal theorem exports a continuous global family and injective slices;
it does not assert a general `Topology.IsEmbedding` conclusion from
continuity and injectivity alone. When the original slices of `h` are
topological embeddings, their composition with the actual homeomorphisms
`R` preserves that property. This does not invalidate any stated theorem.

The raw restriction `e`, its exact compatibility equation, and its
membership in the already constructed actual open neighborhood remain
inputs. This batch does not construct them automatically from a
near-inclusion global map. No subsequently growing raw-entry source is in
the recursive source inventory or native loader. This is a genuine
single-handle consumer, not finite fragmentation, the full E–K theorem,
global S2, or the Poincare theorem.

## Independent native evidence

The official executable reports Lean 4.35.0, arm64 Darwin, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `verify.py` compiled each whole
target to a new initially empty, regular-file output prefix. Only the
author environment's exact accepted peer/native prefixes follow it. The
author target prefix was removed, and no target object existed in any
remaining prefix. No reference source needed rebuilding. The actual native
loader confirms every target came from this review's fresh output prefix.

| Whole source | Native owned declarations |
| --- | ---: |
| HandleImageConstancy | 11 |
| HandleSourceReparametrization | 33 |
| IndexTwoSourceReparametrization | 41 |
| IndexTwoHandleAddition | 1 |
| Total | 86 |

All four source logs are empty: zero errors, warnings or other diagnostics.
The native audit iterates every target-owned constant with
`setExporting false`; there is no public-name filter. It covers 50 private
and 64 internal declarations (overlapping categories), with 22
noninternal/nonprivate declarations. `collectAxioms` permits and observes
only `propext`, `Classical.choice` and `Quot.sound`. New axiomatic, unsafe,
partial and `implemented_by` declarations are rejected. The independently
measured owner/name/private/internal/axiom-set census exactly matches the
author's 86-row census.

The recursive source-header inventory exactly equals the actual native
loader: 5,584 modules, consisting of 4 fresh and 5,580 reused modules. Every
reused literal source/native-object pair matches an exact frozen independent
receipt and the author's locked cache. The root-authored
`ClosedExtensionFamily` matches its accepted source hash
`528a6d160f30192631cd62e84a575ba6521a81691ee891515c3d1ba2c20adb54`
and independently compiled object
`a7d6b6a0d1a14a1098cb10d550250a7ffadb9fe302142b9e00b8cb3530d94c1b`.
The raw `CompactEmbeddingFamily` is selected from the accepted
`original-local-independent` prefix; the canonical parametric IoD theorem
retains its canonical identity. The unused promoted CompactEmbeddingFamily
is not additionally imported.

All 57,711 independently locked source/object/artifact/configuration/receipt
hashes are unchanged before and after the gate. Of the author's 57,666
locks, 57,664 are shared with this gate and match exactly. The author's two
runner-only locks are replaced by this review's runner/auxiliary commands,
and this gate additionally locks the peer receipt files, resulting in 47
additional and 2 omitted runner-only paths. The exact set difference is
recorded in `evidence/author-census-and-lock-comparison.json`; no count was
forced to the author's expected value.

Raw loader, compile and declaration logs, source resolution, per-module
owner census, exact reuse receipts and before/after snapshots are preserved
under `evidence/`. There was one completed native attempt and no failed
Lean invocation. This gate reused accepted prerequisites read-only; some
older prerequisites were authored by this reviewer and have separate
independent accepted receipts. Target authorship independence here concerns
the four reviewed sources, none of which I authored.
