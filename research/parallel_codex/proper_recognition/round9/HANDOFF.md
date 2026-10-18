# B9 partial checkpoint: proper relative Morse correction on actual W

**AUTHOR PASS, partial target.** The requested single function that is Morse
on all of the interior and both entire ends is **not proved**. The new proved
producer removes the protected-noncriticality obstruction in the compact
Morse step: protected NONDEGENERATE CRITICAL POINTS are now allowed and have
an actual open fixed buffer. This producer is applied on the genuine actual
capped W, with one original cap and its same end-fixed proper homotopies and
controlled exhaustion. `full_original_theorem_proved=false`, `submitted=false`.

## Exact new theorem contracts

Namespace `Poincare4D.GlobalProperMorse`.

`InteriorMorseStability.lean`:

- `eventually_morse_finitePerturbation_interior`: for smooth f and a finite
  smooth perturbation family on any finite-dimensional manifold with corners,
  if x is INTERIOR and every critical point of f at x is nondegenerate,
  then this remains true in a JOINT neighborhood of (parameter 0,x).
- `eventually_morse_finitePerturbation_on_compact`: on any compact set of
  interior points, one parameter neighborhood preserves this whole condition.
  No Boundaryless assumption on the manifold is used. The model-coordinate
  argument is Euclidean; the actual manifold can have a genuine boundary.

`RelativeMorseCorrection.lean`:

- `isCompact_bad_morse_locus`: for an interior compact K and smooth f, the
  set `{x | x∈K ∧ ¬(IsCriticalPointAt I f x →
  IsNondegenerateCriticalPointAt I f x)}` is compact.
- `exists_relative_morse_correction`: given smooth f, positive continuous ε,
  compact K of interior points, and open U, assume only that f is MORSE on
  K outside U. Produce a globally smooth g with pointwise dist(g,f)<ε,
  compact tsupport(g-f) contained in U, an OPEN neighborhood N of Uᶜ where
  g=f exactly, and native nondegeneracy of every g critical point in K.
  The native critical-point set in K is finite. Existing critical points in
  K∩Uᶜ may be nondegenerate; they need not be noncritical.
- `exists_proper_relative_morse_correction`: with f globally proper, produce
  such a g that is GLOBALLY `IsProperMap`; the value bound is
  dist(g x,f x)<min(ε x,1) at EVERY x. No hypothesis puts all source critical
  points in one compact set. Morseness is asserted only on the supplied K.

`CappedMorseCorrection.lean`:

- `exists_capped_proper_morse_correction U`: W is the LITERAL CappedCylinder U
  on a chosen smooth P, with `CappedBoundary.cappedChartedSpace U`. Given
  global smooth proper f, compact interior K, compact protected L, and native
  f nondegeneracy only at critical points in K∩L, construct global smooth
  proper g, C⁰-small everywhere, with
  `tsupport(g-f) ⊆ nativeInterior(W) \ L` and compact support. There is one
  open N containing L and BOTH ENTIRE ends on which g=f. In particular
  `g ∘ bottom U = f ∘ bottom U` and `g ∘ top U = f ∘ top U` as whole functions.
  All critical points of g in K are natively nondegenerate and finite.
- `exists_actual_strong_proper_correction_seed h p c hc`: selects
  `exists_actual_strong_controlled_ends h p` ONCE. Retains its same actual
  U,W, retractions a,b, exact retraction equations, both end-fixed HomotopyRel
  witnesses R,S, their native whole-cylinder properness, and the same E with
  all five StepControl clauses. It applies the accepted GENERIC global smooth
  proper-function producer to THIS W, under the explicitly chosen compatible
  atlas c on the unchanged puncture topology. The resulting one seed f is
  nonnegative, globally smooth/proper, and its two full end restrictions are
  smooth/proper. For arbitrary compact interior K and protected compact L
  where f is already Morse on K∩L, it constructs g as above, preserving an open
  neighborhood of L and both ends, with the exact two full restriction
  equalities. This is not a second existential actual-W package.

The actual theorem is universe-polymorphic in the original carrier M. The
native critical and nondegeneracy predicates are used throughout. No desired
Morse function, atlas/frontier certificate, handle decomposition, recognition
or product hypothesis is an input.

## Why the new compact step is stronger

The old `exists_proper_relative_morse_approx_on_isCompact` demands
NONCRITICALITY on the protected part of K. It cannot fix earlier Morse critical
points in an exhaustion induction. Here compactness of the BAD Morse locus
C is proved from local gradient/Hessian stability. The assumption that f is
Morse outside U makes C⊆U. Actual finite supported coordinate differentials
span on C, and span on a proved open neighborhood R of C. On compact K\R,
f is already Morse, including its nondegenerate critical points, so the new
uniform parameter-stability theorem preserves them. On K∩R, the genuine
finite-parameter Sard result gives nondegeneracy for almost every parameter.
A parameter in a sufficiently small positive-measure ball simultaneously
satisfies Sard, stability and the prescribed global value bound.

The perturbation is the actual finite smooth sum from the reference API.
Its support is contained in the finite union of the compact bump supports.
The complement of that union is the actual open N where the function is
unchanged. Thus the fixed buffer is PRODUCED, not a field or extension oracle.
Global properness follows by placing preimages of compact target sets inside
`f ⁻¹' closedBall(0,1+r)` using the uniform bound ≤1, and taking a closed
subset of that compact set. This controls escape through the deleted rim too;
the ambient inclusion W→P×ℝ is never asserted closed or proper.

For the cap, use the allowed support region
`nativeInterior(W) \ L`. Native `boundary_eq_ends` proves that the two full
end ranges lie in its complement. Thus the same open N fixes both full ends
and L. Openness of U supplies the actual smooth top-end atlas; no smooth
standardness of U or Boundaryless instance on W is assumed.

## Exact gap to the requested global producer

No locally finite/stationary induction or global limit function has been
constructed. More decisively, EVERY correction constructed here fixes the
seed's whole end restrictions. The seed is smooth and proper but is not
known Morse on either end. Such end-fixing corrections alone cannot repair
a degenerate critical point of either restriction: they leave that entire
function, hence its native derivatives and Hessian, unchanged.

The next missing producer must therefore perturb the boundary restrictions
of ONE W function, with compatible extensions in the genuine open P×I
geometry, and control the same global function through the globalization.
A compact exhaustion of the interior alone is insufficient to justify
smoothness at the boundary of a stationary limit: its supports can accumulate
at either face. One must prove appropriate C∞ control there, or construct a
collar/normal-form neighborhood on which the required end and interior
behavior is already established and can be kept fixed. Neither is assumed
or proved by this batch. The compact BoundaryMorse theorem does not supply
the noncompact end statement; the finite critical-set global perturbation
theorem does not supply it either. The inspected native Euclidean immersion
producer requires a FINITE bump covering, not just sigma compactness.

This is a positive verified compact producer, not a proof that global
Morseness is impossible. Boundary-aware global Morseness, any additional
handle-compatible normal/tangency form, global Morse/handle data, Casson/DET,
proper product and smoothing existence all remain open.

## Compilation, exact ports and provenance

Official Lean4.35.0. All three complete new proof sources compiled freshly
with zero diagnostic bytes and warnings. Nineteen missing reference modules
were built from COMPLETE sources into round9/objects with their TRUE module
paths. Five are explicitly recorded local source ports under round9/ported:

1. RelativePerturbation: replace a deprecated alias by its current native name.
2. RelativePerturbationDifferential: the current `contDiff_apply` API takes a
   dependent fiber family; give it `fun _ : Fin n => ℝ` and explicitly type
   the scalar coordinate map used in `ContDiff.smul`.
3. RelativePerturbationMorse, CriticalFinite and RelativeApproximation:
   generalize ONLY the carrier M universe from Type to Type*, so the actual
   original arbitrary-universe puncture/W is retained. Proof bodies unchanged.

All nineteen complete library sources were rebuilt in dependency order after
these ports, with empty successful logs. Upstream SHA256, exact unified patches,
reasons, resulting source/object hashes and commands are recorded in
`evidence/port-patches.json`, `fresh-library-provenance.json` and
`source-object-provenance.json`. No upstream source or object was modified.
The Euclidean joint-neighborhood argument reuses the private proof from the
reference Stability source, with its source hash and exact adaptation noted
in `private-argument-provenance.json`. It is freshly checked in the new source;
no copied object is used as evidence for a new theorem.

The gate enumerates all public constants both from source and from compiled
module ownership: 128 queries across the 22 complete sources, including three
semantic generated public declarations (one reference congruence lemma and
two local cap atlas instances). All use only propext, Classical.choice,
Quot.sound. The three author sources have seven explicitly named public
results plus the two generated local instance declarations. Four author
private helpers and six reference private helpers are included in full-source
checks. All forbidden proof tokens are absent.

B8 objects are not needed or used. Accepted independent B6/B7, strong-end
control and proper-smooth-exhaustion objects are reused read-only, with exact
review/source/whole-source-output-path checks and hashes where available.
No provisional author research object is used. The actual header closure,
selected old objects and all loader/IR/signature sidecars, configurations,
ports, scripts and accepted evidence are frozen before/after; all unchanged.
All 331 immutable earlier worker artifacts still match their prior hashes.
Existing remaining package/reference objects are reused, not freshly rebuilt.
This is an author gate; independent B9 review is for the coordinator.

Reproduce with the frozen environment and selected old caches:

```
python3 round9/rebuild_fresh.py
python3 round9/verify.py
```

The first rebuilds only these nineteen NEW local dependency outputs. The second
compiles the three entire author sources, checks the nineteen successful build
records, inventories compiled public ownership and queries every public axiom
set. Development failed attempts and deprecated-name diagnostics remain in the
dependency history; only the final matching successful empty-log records are
counted. Per-module log files contain the final successful run. No gate input
was changed during the final gate.

Final gate PASS: 6239 real headers including implicit Init; 50047 selected old cache artifacts; 38770 read-only-target overlay links; 30 independently accepted prior research-cache objects. All before/after hashes match.

All compilers have finished. `full_original_theorem_proved=false`; `submitted=false`.
