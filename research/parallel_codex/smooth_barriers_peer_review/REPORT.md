# Independent review: smooth controlled barriers on the actual capped W

**FINAL PASS: official Lean 4.35.0, two fresh complete sources and all six
public declarations.** Root independently read both complete sources, including
all four private definitions/proofs, and the actual controlled-exhaustion
consumer. No correction to the frozen sources is requested.

## Mathematical substance

The inclusion W into P × R is the literal map sending (x,t) to (x,t). Its
proof uses the closed embedding of P × I into P × R and then the subtype
embedding of W. It correctly claims an embedding of W, not properness or
closedness of W in the ambient space.

For compact K inside open O in W, the proof first realizes O as the restriction
of an ambient open set V to the full closed cylinder. Since W is open in that
cylinder, this ambient V can exclude the missing top-end points. A finite sum
of actual smooth bumps has compact support in V and is at least one on K.
The compact-subcover argument covers the entire K and proves nonnegativity of
each summand. No regular-neighborhood or bump existence is inserted as an
additional geometric hypothesis.

For every 0 < r < 1, the image of the actual W superlevel equals the ambient
closed superlevel intersected with the full closed cylinder. The nontrivial
reverse inclusion follows from support containment in V: a point in that
intersection necessarily lifts to O and hence to W. This justifies compactness
via the embedding; it does not use compact preimages of an arbitrary embedding.
The strict-superlevel neighborhood includes K, and the superlevel is contained
in O. Only frontier containment in the level set is claimed, appropriately.

Each fixed-height face inclusion P → P × R is a closed embedding. This gives
compact support of the entire restricted function, including heights zero and
one; smoothness follows by smooth composition. The bottom/top preimage
equations are the actual set equations on P and U, not a substituted end.

The refinement preserves all five clauses of StepControl, including whole
closed-time homotopies and contractions on W and both actual end spaces. It
constructs stages D(n) between E(2n) and E(2n+1). The original control at 2n+1
then applies because D(n) is inside E(2n+1) and D(n+1) contains E(2n+2).
The proof also establishes native compact-exhaustion cofinality and strict
interior nesting, rather than just a sequence of individually compact sets.

The final consumer instantiates all of this on the SAME U and W chosen by the
already independently checked actual-end theorem. Its compatible smooth atlas
on the puncture has an explicit IsManifold assumption on the same topology.
It does not infer existence of that smoothing from the original Poincare
hypotheses. The retained maps and homotopies are actual proper maps, while
end-fixed strong deformation retractions remain unproved.

## Independent compiler evidence

Session 91117 completed with exit 0. Both complete sources were compiled into
an initially empty independent object prefix, with zero diagnostics and zero
warnings. Every one of the six public declarations was queried individually;
only propext, Classical.choice and Quot.sound occur.

The import audit includes Lean's automatic Init dependency as well as explicit
imports: 6,173 actual source headers and 6,171 reused old objects were resolved.
The 23 research dependency objects are selected from prior independent review
prefixes. The two new author objects are excluded, and there is no fallback for
either new module. All 12,391 tracked source, selected-object, configuration and
review-control hashes are unchanged before/after. Existing dependencies were
reused read-only; they were not recursively rebuilt in this check.

Frozen sources:

- CappedSmoothBarriers.lean:
  `05d9455aa184102a930b9c5f988622877459a231fc0d2ba10b4aca1297eb7d40`.
- ControlledSmoothBarriers.lean:
  `daaf3334676579a118dcaf5ceaaa286a7926db0a6d790a8c2a946a505b3c14f1`.

Machine evidence is in evidence/verification.json, inventory.json,
axioms-by-declaration.json, environment.json, old-cache-reuse.json,
hashes-before/after.json and the three logs. verify.py refuses to overwrite
completed independent objects.

## Exact boundary of the result

This is a constructed smooth-superlevel exhaustion with all simultaneous
controls. The level 1/2 is NOT asserted regular. Common regular-value selection
for the ambient function and both faces, equality of frontier with the level,
boundary-compatible regular hypersurface charts, a proper Morse handle
structure, end-fixed proper SDRs, handle exchanges, DET, the deep proper
product theorem and smoothing existence remain unproved. No original
four-dimensional Poincare theorem or submission is certified by this review.

Only this independent review directory was written. The author source and
canonical/reference/package files remain unchanged.
