# Independent acceptance of actual regular end neighborhoods

Accepted on 2026-10-17. Root read the five complete new proof sources and nine
of the ten newly compiled library sources. A separate reviewer read the full
913-line calculus Sard proof, recorded in `SARD_SEMANTIC_REVIEW.md`. A different
reviewer rebuilt all fifteen complete frozen sources and audited their public
declarations in an independent output prefix; see `GATE_REPORT.md` and
`evidence/verification.json`. No author-source changes were needed.

## What is proved

The generic compact-neighborhood consumer takes a compact K inside an open O
in the literal capped cobordism W over an explicitly smooth puncture P. It
constructs an ambient smooth compactly supported f on P × ℝ and r ∈ (0,1),
and the actual compact superlevel D with K ⊆ interior D and D ⊆ O. It proves

* interior D = {w | r < f(w)};
* closure {w | r < f(w)} = D;
* frontier D = {w | f(w) = r}.

The same r is regular for f in the full boundaryless ambient space and for
both full restrictions x ↦ f(x,0) and x ↦ f(x,1). Every bottom and top frontier
point has an actual smooth ambient partial diffeomorphism whose first two
coordinates are f and height, and whose image of the actual frontier is exactly
the appropriate level hyperplane cut by a half-space. Both image equalities
are onto the indicated local model, not just inclusions.

The controlled-exhaustion consumer inserts these D_n between E(2n) and
interior E(2n+1). It proves compactness, interior nesting and cofinality, and
retains all five StepControl conditions for the supplied maps. The actual
original-input wrapper chooses one U,W from the previous proper-end producer
and adds only an explicit compatible smooth atlas on the same puncture
topology. Its homotopies are those of that older producer; it does not itself
claim the later end-fixed strong deformations. Those stronger maps can be fed
to the generic refinement without changing U, as a separate consumer.

## Semantic checks

The common-value construction applies the actual compact-support manifold
Sard theorem three times. The union of the three critical-value sets has
measure zero, so a point in the positive-measure interval (0,1) avoids all
three. Positivity forces every level preimage into the relevant support.
The proof never infers that arbitrary dense sets have a nonempty intersection.
The full Sard dependency is C∞ on an open finite-dimensional real domain,
with arbitrary additive Haar measure on the target. Its source-dimension
induction, Taylor/Hölder flat-jet step, measurable critical images and Fubini
step were separately read; no regular-value certificate is assumed.

At a native boundary point, the frontier proof pulls an alleged local
extremum back to the full face P. Nonzero TANGENTIAL differential excludes
that extremum. At an interior point it transfers the extremum to the full
ambient P × ℝ using an actual open neighborhood. Thus ambient regularity is
not incorrectly substituted for tangential regularity at a face.

Surjectivity of d(f,height) follows by first prescribing the vertical
displacement and then correcting the f component with a horizontal vector.
The nonzero full-face derivative provides that vector. Actual submersion
coordinates and their inverses are used. The kernel coordinate is retained
in the exact reference finrank expression; no unsupported dimension cast is
hidden in the result. Bottom charts are restricted away from height 1. Top
charts are restricted to x ∈ U and positive height, excluding the deleted cap.
The inverse-chart argument verifies the reverse inclusion in both image
equalities.

For the five controls, an input outside D(n+1) is outside E(2n+2), and D(n)
is inside E(2n+1). The original control at index 2n+1 therefore supplies the
required conclusion. Cofinality is the actual CompactExhaustion field.

## Independent build and scope of reuse

All five new sources and ten unchanged library sources were freshly compiled
with official Lean 4.35.0. All fifteen compile logs have exit 0, zero diagnostic
bytes and zero warnings. Source enumeration and compiled-module ownership
enumeration agree on 73 public declarations, with no extra semantic generated
declarations. All 73 were individually queried and use only propext,
Classical.choice and Quot.sound. All 33 private helpers are included in their
whole-source compilations and semantic source review.

The independent run resolves 6,250 actual headers including implicit Init.
It tracks 49,662 selected old cache artifacts and sidecars, with 38,390 local
read-only-target overlay links needed for Lean's namespace resolution.
All 55,956 distinct tracked source, configuration and selected-cache hashes
are unchanged. The B7 author objects are excluded entirely, and both B6 author
objects are replaced by their independently accepted outputs. The 25 reused
research objects' original independent verification records and historical
object hashes are checked separately in
`evidence/reviewed-research-provenance.json`. Existing remaining package and
reference objects are reused with recorded hashes; this is not a clean build
of the entire transitive library. No shared files were modified.

## Remaining obligations

The result supplies actual regular frontier equations and local face charts.
A global ChartedSpace/IsManifold instance on the literal frontier subtype and
its boundary identification have not yet been assembled. A global proper
Morse function and the required handle exchanges/cancellations are also absent.
Compatible smoothing remains an explicit unproved input. This batch does not
prove Casson standardness, DET, the proper product or the original theorem,
and does not constitute website submission or latest-compiler verification.

`full_original_theorem_proved = false`; `submitted = false`.
