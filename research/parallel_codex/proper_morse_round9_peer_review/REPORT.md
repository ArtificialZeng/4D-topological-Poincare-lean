# B9 independent review — FINAL PASS, partial mathematical target

All three B9 author sources and nineteen complete reference dependencies pass
independent semantic review and fresh official Lean 4.35.0 checking. No
mathematical repair is requested. This verifies a genuine compact-interior
relative Morse correction, allowing protected nondegenerate critical points,
with global properness and exact preservation of both entire ends. It does
**not** verify a single function Morse on the whole interior or either whole
end, or an exhaustion-limit/globalization argument.

## Sources and semantic coverage

All 22 complete sources (2,745 lines) were read, including all ten private
helpers. `semantic-read-hashes.json` records the 22 exact versions. The three
new B9 source hashes are:

- `InteriorMorseStability.lean`: `71276db2edd30850f12dfe1ddc302caaf30ad2c009738059476368be919218d5`
- `RelativeMorseCorrection.lean`: `6c008fed5bf28814a8c7028ca41d15929be096290ff04211e8c747a47f8a39ec`
- `CappedMorseCorrection.lean`: `39fd89a9fffcb99719d69c682a455397eee9433f9860bbaf9f11c3f458e095ce`

The final `AUTHOR_PASS_PARTIAL` artifact freeze and all its files were checked
before and after; all match. Only this new peer-review directory was written.
No frozen author, upstream, canonical source, old object, or configuration was
modified.

## New proof construction

**Interior stability.** The Euclidean joint-neighborhood argument correctly
separates a noncritical point (gradient remains nonzero) from a nondegenerate
critical point (the Hessian remains injective). Finite-dimensionality is
retained. The copied private argument agrees with the recorded upstream
`Stability.lean` provenance; the new model nondegeneracy equivalence is proved
from the native definitions. At actual interior manifold points, genuine
interior charts and common smooth extensions transfer the critical-point and
Hessian conditions, including the critical-point Hessian change-of-chart
formula. Compactness then gives one parameter neighborhood. No Boundaryless
instance on the full manifold with corners is inserted.

**Actual bad locus and finite Sard perturbation.** The set of bad Morse points
in the supplied compact interior K is proved compact: the good condition is
open near every point of K and K is closed in the T2 carrier. The protected
hypothesis is only that f is Morse on K outside the open allowed region U;
actual protected nondegenerate critical points are allowed. Thus the bad
compact set C lies in U. Finite supported coordinate functions give spanning
parameter differentials on C. The code constructs an actual open neighborhood
R where that differential remains onto. It does not postulate R or require all
source critical points to lie in a compact set.

On compact K minus R, the original f is already Morse, so the new joint
stability theorem preserves it for small parameters, including its existing
critical points. On K intersect R the actual finite-parameter Sard theorem
supplies a bijective Hessian at critical points. A parameter is chosen in a
positive-measure small ball satisfying both this almost-everywhere conclusion
and the stability/C0 bounds. The resulting native nondegeneracy on all K is
therefore not an assumed certificate. The zero-parameter-dimensional case is
also covered by the actual volume-ball API.

**Compact support and the fixed open buffer.** The perturbation is the actual
finite sum `f + Σ p_i φ_i`. Its difference from f has tsupport inside the
finite union of the compact bump supports, all inside U. The open complement
of that finite union is the produced neighborhood N of U-complement on which
all parameters leave f exactly unchanged. This is genuine open/germ
preservation, not pointwise agreement later promoted to derivative agreement.
The compact critical-point result is local-to-K and does not assume a compact
bound on the entire critical set.

**Global properness.** The arbitrary continuous positive C0 tolerance is
intersected with 1. For a compact target L, the whole preimage under g is a
closed subset of `f⁻¹ closedBall(0,1+r)` for a bound r on L. This uses the
actual global properness of f and global value estimate; it does not infer
properness merely from support or assert the ambient inclusion of W is closed.

**Literal capped application.** The allowed support region is the native
interior of the actual capped W minus compact L. Native
`CappedBoundary.boundary_eq_ends` puts both complete end ranges in its
complement. The same produced open N fixes L and both full ends, giving both
restriction equalities as entire functions. Only K is assumed native interior;
W may have its genuine boundary. The two generated local cap instance
constants were included in the public axiom audit.

The original-hypotheses theorem calls the accepted strong-end producer once,
keeping the identical U/W, a/b, exact retraction equations, end-fixed R/S, whole
closed-time properness, and E with all five StepControl clauses. It applies the
accepted generic smooth proper seed producer to THIS W and the explicitly
chosen compatible puncture smoothing. The seed and both full end restrictions
are smooth and proper. The lower capped correction theorem additionally
outputs compact difference support and finite critical points in K; the final
original-hypotheses statement discards those two witnesses while retaining the
proper correction, open fixed neighborhood, full restriction equalities, and
native Morseness on K. No positivity of the corrected g is asserted.

## All nineteen fresh reference sources

The complete dependency chain was read, not just its final theorem names:

- `RelativePerturbation` and `RelativePerturbationFamily`: genuine finite bump
  cover, localized chart map, injective derivative, spanning dual
  differentials, actual finite sum and its common open fixed buffer.
- `HessianNaturality`, `RelativePerturbationChart`, and
  `RelativePerturbationDifferential`: critical Hessian congruence under
  invertible charts, honest common smooth extensions, derivative parameter
  surjectivity and openness. The right-inverse/open-surjective private helper
  retains finite-dimensional target hypotheses.
- `RegularZeroCoordinates`, `Manifold.RegularZero.Atlas`, `RegularZeroAtlas`,
  and both `RegularZeroTangent` modules: actual regular-zero subtype charts,
  unchanged topology, smooth inclusion, injective derivative, and its range
  exactly the kernel of the original derivative.
- `CriticalImageNull` and `RelativePerturbationZeroLocus`: null critical image
  in equal-dimensional C1 charts, countable chart cover, actual zero-locus
  projection and almost-everywhere regular values. The relevant zero locus is
  a boundaryless finite-dimensional subtype; this does not impose
  Boundaryless on the original carrier.
- `RelativePerturbationHessian`: projection regularity is proved equivalent to
  Hessian bijectivity using the actual kernel/range and parameter-surjectivity
  equations. Thus the parameter Sard conclusion concerns the actual
  perturbation, not an unrelated normal form.
- `RelativePerturbationManifold`, `RelativePerturbationPositive`,
  `RelativePerturbationMorse`, `RelativePerturbationAvoidance`, `CriticalFinite`,
  and `RelativeApproximation`: local chart transport, finite compact cover,
  value bounds, native nondegeneracy, isolated critical points, and compact
  finite critical sets. Some older avoidance lemmas explicitly assume all
  critical points lie in a selected set; the NEW correction theorem does not
  use that stronger premise.

All five actual port diffs were independently recomputed and match the frozen
records exactly (`port-diff-review.json`). One replaces the deprecated Pi
smoothness alias with its current native name; one supplies the dependent
`contDiff_apply` family and explicit scalar domain type. The other three
change ONLY carrier M from `Type` to `Type*`; proof bodies are unchanged. The
model E/H remain the stated real finite-dimensional model types, while the
actual original carrier M is arbitrary-universe. No extra geometric input or
conclusion-bearing field was added by a port. Upstream sources remain intact.

## Independent kernel/provenance evidence

The initially empty peer object directory contains its own namespace overlay.
All 19 reference modules, including the five ports, and all three B9 sources
were compiled in dependency order to NEW objects there. Every one of the 22
complete-source runs exited 0 with empty diagnostics and no warnings. Author
B9 new objects are excluded from every fallback prefix. B8 objects are neither
needed nor used.

The compiled module-ownership census agrees with 125 explicitly named public
source declarations plus exactly three semantic generated public declarations:
the reference `chart.congr_simp` and two local cap atlas instances. All 128
`#print axioms` queries pass with only `propext`, `Classical.choice`, and
`Quot.sound`; no forbidden proof tokens occur. All ten private helpers were
included in complete-source checking and semantic review.

The actual header closure includes implicit Init and 6,239 source files.
Before/after checks match for all these sources, 50,047 selected old cache and
loader/IR/signature artifacts, all 38,770 namespace-overlay link targets, 168
configuration/review controls, all final author artifacts, and 331 immutable
earlier worker artifacts. Thirty old research objects come from accepted
independent-review prefixes, with exact source/output-path provenance and
historical hashes where available. Missing historical object anchors are
identified rather than invented. No old library object was rebuilt or edited;
this is a fresh 22-source check with older pinned dependencies reused, not a
clean rebuild of the entire 6,239-source library.

Final independent driver session `40427` completed exit 0. Evidence is
`evidence/verification.json`, with full runs, manifests, logs, source/object
provenance, compiled inventory and public census. The initial driver guard
expected `AUTHOR_PASS` rather than the actual `AUTHOR_PASS_PARTIAL`; it stopped
before Lean and is preserved in `gate_initial_partial_status_guard.log`.
The full gate was then executed successfully with the correct exact status.

The inherited dependency descriptors initially carried author COMMAND labels.
`finalize_metadata.py` normalizes these derived output labels from the already
recorded actual independent runs, retaining baseline commands separately. It
does not alter a proof, gate input, hash manifest, run record or verdict.
Use the explicit `runs.json`/verification commands as the authoritative record
of all 22 independent compilations.

## Honest remaining scope

Protected nondegenerate critical points are now supported in a genuine
compact relative correction. No locally finite/stationary induction or smooth
limit on the entire W was built. Every capped correction fixes both entire
seed end functions, so it cannot improve any degenerate critical point of
either restriction. The seed's end restrictions are smooth/proper but are not
known Morse. Interior compact exhaustions alone do not establish boundary
smoothness when supports accumulate at either face.

A compatible smooth atlas on the unchanged puncture topology remains explicit
input. Global boundary-aware Morse construction, compatible slab/handle data,
handle cancellation, smoothing existence, Casson/DET, proper product and the
original Poincare conclusion are not proved by this batch. The verdict is
FINAL PASS for the stated partial target, not completion of the requested
global proper Morse function.
