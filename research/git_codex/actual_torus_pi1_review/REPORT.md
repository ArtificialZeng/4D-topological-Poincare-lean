# Independent review: actual child-torus inclusion has zero π₁ image and is an embedding

**Verdict: SCOPED PASS for all four original frozen targets.** No material
mathematical, raw-premise, loop-classification or quotient-topology defect was
found. This accepts the actual child face-B torus in the existing corrected
three-stage complement. It does not accept the nullity of the entire torus map,
a global original Kirby-marking/framing comparison, a product neighborhood or
torus surgery. No source was edited and no Lean/supplier rebuild, Git operation
or new model/agent was used.

## Exact original types and the actual torus

[DistinguishedTorusTarget](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/DistinguishedTorusTarget.lean:45)
remains byte-equal to freeze SHA256
`458ce8532a2c65d3d62dc811773b6e384a40eb6809aab6956d7d894debb8899d`.
It is compiled before the new proofs. The four actual targets are:

- both standard coordinate loops of `childTor T v j` freely null at every α,β;
- for EVERY `γ : C(loopCircle, Circle × Circle)`, `childTor.comp γ` freely null;
- for every x and EVERY based `Path x x`, its actual image path homotopic to refl
  at the corresponding image basepoint;
- `IsEmbedding (childTor T v j)` for every T/v/j, without a NoTerminalVertices,
  T2, framing or desired-embedding premise for this last target.

The first three use only the frozen T/NoTerminalVertices/v/j inputs; no nullity,
simple connectivity, loop-classification success or filling certificate is added.
The final gate checks each proof's expression against precisely the corresponding
closed target constant, as well as the original module origins of selected
consumed declarations.

The map is the OLD actual `ThreeStageMeridian.childTor`: its underlying point is
`blockIn T 1 v (localInclusion (T.sign 1 v) j (circlePatch (T.sign 1 v j) u))`,
with literal realized coordinates `(normalRadius*u₁, faceRadius*u₂)`.
The target is literally the subtype `threeStagePrefix T \ lowSpine T` of the
canonical corrected BlockUnion quotient, with its subspace topology. lowSpine
includes ALL depth-0 and depth-1 cores AND all attachment-cylinder images.
Neither this target nor the quotient is replaced by a torus-shaped recognition
type. Six critical old source files are checked unchanged against the accepted
CP2/L4 snapshots. Those prior major reviews are reused, not repeated.

## CP2 meridian transport stays in the whole complement

[meridianTransport](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/CoordinateLoops.lean:104)
starts from the exact second-core meridian filled by the prior CP2 disk. The
source base moves by the explicit straight path from 2i to
`center(j,false)+normalRadius*i`. Convex norm bounds keep every point in the
ACTUAL closed source disk. Its imaginary part is
`(1-τ)*2 + τ*normalRadius > 0` on the ENTIRE closed interval, while every hole
center is real. Thus it avoids EVERY hole center, not just the selected one.
The normal is the original meridian-radius unit circle and remains nonzero.

The existing `pushOff_eq_core_iff` then rules out child-core coincidence.
Importantly, `pushOff_mem` returns membership in the ENTIRE
`threeStagePrefix \ lowSpine`, through the previously proved `child_mem` and
`child_point_not_mem_lowSpine`. The new homotopy is typed into exactly that
subtype at every parameter, so root cores and attachment cylinders are not
silently omitted from the avoidance claim.

[meridianTransport_zero](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/CoordinateLoops.lean:112)
is pointwise the original `secondCoreMeridian`. At the other endpoint,
`pushOff_on_holePiece` identifies the point with the false-sheet coordinates
`(normalRadius*i, meridianRadius*z)`. The subsequent `faceCircle` moves the
second radius through strictly positive values up to faceRadius, at most
portRadius. This second deformation is made in the ACTUAL local cross; it is
not incorrectly kept inside the smaller global NormalDisk after its radius
grows. The first coordinate stays nonzero and both coordinates satisfy CrossR.
`sheetPoint_mem` therefore retains whole-lowSpine-complement membership.

[faceCircle_one](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/CoordinateLoops.lean:188)
is exactly `childTor(iCirc,sphereCircle z)`, with iCirc=i. Composing the actual
CP2 null homotopy and the two genuine endpoint-matched homotopies with the
explicit phase parametrization gives precisely the `(0,1)` line at base (i,1).
No mere unproved winding-number identification replaces those pointwise maps.
The existing `lineLoop_homotopic` translates this free nullity to every α,β
using actual exponential paths of the two circle bases.

## Both face-change loops and the signed z relation

The reused local L4 interfaces concern the SAME child torus. In the unchanged
ChildTorus source, `childTransport_zero` is exactly the ε-th z rotation and
`childTransport_one` exactly the w rotation, both at the same childCross base.
`childTransport_track` is the actual corrected tube longitude. The already
accepted L4 proof kills that basepoint track through the actual depth-2 child,
then proves the `(-ε,1)` line null in the full complement. The vertex transfer
`child_lineLoop_null'` uses `(T.children 1).symm (v,j)`, so the relation is at
this precise v/j, not a different child or an assumed marked torus.

[zLoop_null_of_line](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusAlgebraSplit.lean:177)
uses the BASED splitting `(-ε,1) = (-ε,0) followed by (0,1)`. With the latter
null, path-groupoid cancellation makes `(-ε,0)` null. Precomposition by integer
`-ε` changes it to `(ε²,0)=(1,0)`. `epsZ_mul_self` treats both kink signs; the
proof does not accidentally assume ε=+1 or conflate the two coordinate loops.
Free and based claims are connected through the existing actual
`pathToCircle_nullhomotopic_iff`, rather than by treating a free basepoint track
as constant without justification.

## Every loop: lifts, endpoints, arbitrary integer windings

[exists_circle_lift](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusAlgebraSplit.lean:210)
lifts each coordinate loop on the INTERVAL I to a continuous real-valued f,
using Mathlib's actual covering `ℝ → AddCircle(1)` and liftPath. It does not
assume a continuous global logarithm on the circle. The endpoint quotient
values agree because real 0 and 1 are the same point of loopCircle. Membership
in the integer-multiples subgroup gives an integer winding n, and the proof
explicitly derives `f 1 = f 0 + n` (with its chosen sign from that relation).
It does not force f to be a closed real lift or omit nonzero/negative windings.

[loopPath_homotopic_line](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusAlgebraSplit.lean:251)
affinely interpolates each real lift with `f 0+n*t`. At t=0 both expressions
are exactly f0; at t=1 they are exactly f0+n by the endpoint equation. Thus the
ENTIRE square homotopy closes and fixes the actual image basepoint, including
all four corners. Its end is the line loop with integer slopes (n₁,n₂) at γ(0).
All homotopy points pass through the actual childTor map, hence remain in the
same complement.

[linePath_split](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusAlgebraSplit.lean:71)
uses a straight angle-space square to identify the (p,q) line with the
concatenation of the (p,0) and (0,q) lines. The L-shaped second segment accounts
for its integer 2π offset; both square side paths are actually constant in the
torus. `lineLoop_zsmul` scales both slopes under precomposition by n*θ, so
coordinate nullity covers EVERY p,q in ℤ, including zero and negative values.
The proof does not stop at primitive or ±1 loops.

Finally [free_iff_based](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusAlgebraSplit.lean:329)
uses exact `pathToCircle_map` and `pathToCircle_loopPath` identities. Every based
image path is null relative to its own endpoint, and conversely every free
source-circle loop is included. This genuinely proves the induced π₁ map is
zero at every source basepoint. It does NOT assert that the target fundamental
group is zero or that the two-dimensional map childTor itself is nullhomotopic.

## Actual embedding and canonical quotient topology

[isEmbedding_blockIn](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusEmbedding.lean:34)
is proved for the WHOLE actual block, at every depth. The original canonical
BlockUnion is a quotient of the block sum by its generated corrected edge
relation. The existing InfiniteCorrected.homeomorph, constructed from T alone,
identifies this quotient with the actual cap-limit complement. Its
`homeomorph_block` law carries every original block point to the actual nodeBlock.
`isClosedEmbedding_nodeBlock` is the old whole-block construction, not an input
on a local graph or on the circle alone. Cancelling the homeomorphism and
subtype inclusion proves blockIn is an embedding for this actual topology.
No new final-space homeomorphism or T2 assumption is supplied to the raw target.

The source torus inclusion into ℂ×ℂ is a product of the ordinary unit-circle
inclusions followed by two NONZERO scalar homeomorphisms. It is an embedding.
The inverse `closedPlumbingHomeomorph` and actual closed `localInclusion` retain
that property. Composing with the proved whole-block embedding gives the raw
map into BlockUnion, and cancelling the complement subtype inclusion gives
[childTorEmbedding_holds](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_distinguished_torus_pi1/source/TorusEmbedding.lean:61).
This is direct topology of the existing actual map. There is no compact-to-T2
shortcut with a newly assumed Hausdorff target, and no normal framing premise.

## Executed evidence and provenance limits

The actual final AuditTorusLoops-001 receipt exits zero under official Lean
4.35.0. All seven RECEIPTED builds match their current source/snapshot/log/
object/current-environment hashes and have correct import chronology; their
watchdogs did not kill them and their logs contain zero warnings. There are
no failed receipted builds in this scope. The author reports unreceipted
scratch development and does not offer probes with holes as proof evidence;
this review certifies the seven actual receipts, not an exhaustive development
history. The earlier CP2 review, including its preserved nonfatal warning
history, is reused without implying that the inherited bank was warning-free.

The strict final gate covers exactly the five owned mathematical modules:
Target5 + Algebra27 + Coordinate37 + Main3 + Embedding4 = **ALL76**.
It includes **22 generated/internal and 0 private** declarations, scans with
exporting disabled, rejects owned axiom/unsafe/partial/implementedBy entries,
and checks transitive axioms against propext, Classical.choice, Quot.sound.
It also checks the origins of critical original declarations and exact proof
types for all four frozen targets. Three subsequent named raw consumers are
separately checked for the same axioms/safety. They expose actual BlockUnion
homotopies with membership in the full complement at every parameter, and the
raw embedding into the same quotient. Audit infrastructure is not presented
as part of the 76 count.

BINDINGS.json pins 15 actual first-resolved critical supplier objects. In
particular the AddCircle covering and lifting objects resolve from the existing
multichild_framed/mathlib-objects overlay, and SphereFilling from the existing
dg-overlay. Six standalone supplier source/object receipts match; canonical
source/object hashes for other inherited modules are separately recorded when
available. No missing historical source-to-object certificate is invented.
The six critical CP2/L4 source comparisons and prior review artifacts are
pinned; no whole-bank rebuild/hash census was performed.

The receipts do not record compiler-binary or wrapper hashes or archive the
environment bytes. This review independently pins those CURRENT files and
verifies every recorded environment hash against the same current file,
without inventing execution-time guards absent from the receipts. The
reported proof/report/integration Git labels are recorded as supplied; no Git
inspection was performed.

## Accepted scope

This supplies zero image of π₁ for the actual embedded local child torus in the
corrected three-stage whole-lowSpine complement. The reviewed statements add
no nullity of the entire torus map, global original Kirby-marking comparison,
smooth/oriented global distinguished-torus identification or framing.
An actual product neighborhood, torus surgery/algebraic dual construction,
the full Lemma 4.1 group isomorphism, later reembedding, CH, DET and the full
original theorem remain separate obligations and are not inferred here.
