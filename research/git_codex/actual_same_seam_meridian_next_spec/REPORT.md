# Original SAME-seam meridian: exact missing geometry

**Verdict:** original marked-cut nullity IN `saSet T v` remains MISSING. The signed child-line relation is proved and must not be redone. No nontriviality or impossibility theorem is claimed. The old whole-complement contraction is valid but is not a map into this selected footprint.

## Actual current statements

| Interface | Status | Exact source |
|---|---|---|
| Original marked cut lies in SAME saSet | PASS | `ActualCassonMarkedNullityNextSpec.originalCutStartsInSeam_holds`, InteriorLine |
| Original signed slope `(-eps*k,k)` null in SAME saSet | PASS | `interiorChildLineNullity_holds`, InteriorLine |
| Pure w slope `(0,1)` null in SAME saSet | MISSING | New exact `sameSeamWMeridianNullityTarget` |
| Pure marked cut `(1,0)` null in SAME saSet | MISSING | Existing `ActualSeamAtlasNullityDispatch.originalMarkedCutNullityGoal` |
| Pure w null in full original ThreeStageLowSpineComplement | PASS | `DistinguishedTorus.wLoop_null_base` + TorusNeighborhood inward collar transfer |
| Concrete SAME-saSet meridian detector | UNKNOWN | New `sameSeamMeridianDetectorTarget`; not proved |

`SameSeamMeridianTarget-002` officially typechecks both exact unknown obligations with zero warnings/std3. The proved scalar identity only verifies compatibility of the detector's proposed exponents with the already-killed child slope. It is not a detector existence proof.

## Why current relation does not finish the cut

The signed relation kills `(-eps,1)`. It identifies the z and w classes up to sign; it does not kill either class. The exact candidate detector on the local torus is `(alpha,beta) -> alpha^eps*beta`, whose exponent on the killed line is zero and whose w-circle exponent is one. If a genuine continuous extension to saSet is constructed, it would obstruct SAME-saSet w and marked-cut nullity. Such an extension across all actual quotient charts is UNPROVED; source inspection alone is not a non-nullity argument.

The existing `wLoop_null_base` uses `lemma41_meridian_filling`; that proof passes through `LongitudeNull.longitudeAt`, literally `blockIn T 0 (parentOf T v) (...)`. The current footprint `saSet=lasSet union jSet` contains depth-one interiors, depth-two child interiors and their original seams; it has no proved route covering those depth-zero interiors. Its absence from a chart list is not itself a mathematical obstruction.

## Correct bounded next geometric producer

Use **`ExplicitIncomingAtlasTarget.lean`**, not an arbitrary chosen filling trace. Its exact `explicitIncomingFootprint` is the union of:

1. the existing `saSet T v`;
2. actual non-boundary points of the depth-zero parent block, restricted by the ORIGINAL complement subtype;
3. the ORIGINAL depth-zero-to-v incoming corrected seam, for all closed source angles and normal norm strictly below `normalRadius`, again restricted by the original complement.

`explicitIncomingAtlasTarget` asks for a produced OPEN W covering those literal pieces, a genuine native halfspace smooth structure on W with interior points, smooth inclusion of the existing saSet atlas, and original full marked chart laws for every kink (same `innerOpenPoint`, same annulus and all angular marks). No desired atlas, null-homotopy, simple-connectivity or successful filling is an input.

This is one finite parent block plus its original incoming seam and already-smooth child-side footprint, not smoothing the whole infinite complement. Reuse generic `blockFamily` for the parent interior. Port the existing outside-arc/local-arc/junction crossing machinery from depth 1-to-2 to the ORIGINAL depth 0-to-1 edge, with unchanged attaching formulas/correction and low-spine-complement restrictions. The low spine is already proved closed. New transitions must agree with the existing child-side charts; the target explicitly asks for a smooth old-atlas inclusion.

The actual constructive atlas and its overlap checks are NEW mathematics/Lean work, not a packaging theorem. Its feasibility is supported by identical existing seam geometry, but it is not proved here.

## Retained opaque-choice diagnostic, NOT a dispatch contract

`FillingFootprintAtlasTarget.lean` compiled an initial stronger diagnostic using `originalWTrace := Classical.choose (innerPi1Zero_holds ...)`. This is a legitimate existing continuous map into the full complement, but the theorem is opaque: its type does NOT retain the finite geometric range bounds. Covering its chosen image cannot be justified merely by naming the old proof. **Do not dispatch that target or count it as a reduction to finite pieces.** It is retained with receipts/history to make the discarded specification visible.

The actual old CP2 proof ends in `exists_continuous_closedBall_of_nullhomotopic`, after path-homotopy/commutator operations. That existential likewise has no exported finite range certificate. The next range-controlled contraction must instead be reconstructed from the named `longitudeAt`, `angleFamily`/`torusLoopPoint`, tube-meridian transport, child contraction and radial maps, proving their literal ranges in the enlarged footprint.

## Remaining native-cap interface after the new atlas

The old child torus is at radii `(1/8,3/16)`; the current marked interior torus is at `(7/64,3/16)`. The former sits on the local cross boundary. We therefore do NOT assert that every point of an opaque old filling is native-interior. Even after producing the explicit enlarged atlas, the actual range-controlled filling/interior-pushing step must be proved relative to the original inner marked loop. `NativeImmersedCap.immersedCapTarget` requires nullity IN its interior working set, not merely the larger topological complement.

A source-faithful route is: enlarge the actual atlas on literal incoming pieces; retain/rebuild the finite-piece contraction with range control; push any genuine physical-boundary trace into native interior relative to the unchanged marked annular germ; combine w-nullity with the ALREADY proved child line using existing torus algebra; then consume the existing native cap theorem. Do not silently widen the frozen same-saSet nullity statement or claim its truth from a larger W.

No completion percentages or existing architecture were changed, no model was called, no foreign mathematical file was edited, and no global Casson/DET/Poincare impossibility or completion is asserted.
