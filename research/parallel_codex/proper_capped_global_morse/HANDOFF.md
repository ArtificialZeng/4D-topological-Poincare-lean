# Actual global Morse data on the same capped cobordism

Two mathematical sources are frozen in `source-freeze.json`. Both have had
successful whole-source development compiles with Lean 4.35.0. The complete
fresh author gate and independent gate are separate evidence records; this
handoff does not claim either gate before its record exists.

## Mathematical output

`CappedGlobalMorse.exists_global_morse_with_prescribed_ends` constructs a
single actual smooth proper function on the literal capped cylinder W.
It takes a smooth proper seed and two smooth end functions uniformly within
one of its complete end restrictions. It returns a function uniformly within
three of the original seed, globally Morse, exactly equal to both prescribed
end functions upon restriction, and natively noncritical on an actual open
neighborhood of the whole boundary. Every compact set contains finitely many
critical points. On open neighborhoods of the two entire ends it has the
actual formulas fBottom(base)+height and fTop(base)+(1-height).

The proof combines three actual producers: the independently accepted cutoff
seed, native vertical noncriticality for that seed's genuine germs, and the
independently accepted stationary relative globalization. It constructs the
boundary neighborhood and compact interior critical locus. No boundaryless
instance is supplied for W, and no collar or limiting sequence is presumed.

`CappedGlobalMorse.exists_actual_global_morse_cobordism` starts from the original
h, p and an explicitly compatible puncture smooth atlas c/hc. It invokes the
accepted actual end-Morse producer once, preserving its ONE U, literal W,
a/b, both proper strong deformation retractions R/S, and the exhaustion K
with all five simultaneous StepControl clauses. The resulting global g has
both complete end restrictions smooth, proper and Morse. Since the original
seed is nonnegative, g>-3. Thus every sublevel is the inverse image of a
compact interval under the proper map, so is compact.

## Verification contract

The full compiled ownership census must include both public theorems AND the
two generated file-level local chart/manifold instances: four public queries,
not merely two. The author verifier compiles both sources from an empty
object directory and audits all four. Its final environment must use the
accepted independent VerticalMorse object, never its development object.
Prior research dependencies are matched to their independent whole-source
verification records and source hashes. Actual selected source and object
sidecar hashes are checked before and after; pinned old libraries are reused,
not advertised as a new clean build of the entire library.

## Remaining obligations

Compatible smoothing c/hc is still an explicit unproved existence input for
the original topological puncture. No handle decomposition, handle exchange,
topological Whitney cancellation, proper product, arbitrary Casson standardness,
DET or the original Poincare endpoint is claimed. In particular, the controlled
exhaustion K and the compact Morse sublevels both exist on the same W, but a
single sequence of common-regular Morse sublevels satisfying those controls
has not yet been constructed by these two modules.
