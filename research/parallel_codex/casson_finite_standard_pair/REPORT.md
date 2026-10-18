# Actual finite filling: entire attaching pair and exact parameters

Author gate PASS with official Lean 4.35.0: all four complete frozen sources
freshly rebuilt without diagnostics, all 19 compiled public declarations
checked, only `propext`, `Classical.choice`, `Quot.sound` used. Actual header
closure contains 6,833 sources including implicit Init; all 57,768 tracked
source/configuration/loader hashes agree before and after. Evidence is in
`evidence/verification.json`, `source-freeze.json`, and the complete build logs.
This is author verification, not an independent review.

`exists_actual_finite_standard_pair sign` constructs a homeomorphism of the
SAME `FiniteSingleCancellation.Filled sign` to the unit bidisk and carries
the entire original corrected retained attaching range onto the standard
attaching range. The input is only `sign : Fin 1 → Bool`.

`exists_actual_finite_marked_pair sign` strengthens it to the bidisk with
the original outer and normal radii. For every original solid-torus parameter
`p`, including its normal rim, the homeomorphism sends
`correctedInclusion sign p` to `(p.1,p.2)`, with the first component included
in its closed disk. There is no prescribed framing, ambient homeomorphism,
standardness or normal-surjectivity certificate supplied as an input.

The construction consumes the actual same-sphere whole-torus normalization,
extends it over the ball, and composes with the genuine original filling
coordinates and the explicit marked standard ball. The latter has inverse
normal coordinate `w/height(w)`; StandardNormalComparison proves that this
is a homeomorphism on the complete closed disks. Its surjectivity comes from
the whole standard attaching-face image, not an assumed inverse profile.
Composing its inverse and the original radius scalings gives the exact
pointwise original marking.

The gate excludes all own development objects and loads a complete overlay.
The torus dependency has its own author fresh9/all41 PASS and is undergoing
independent review. That accepted-author closure, pinned references, and the
already independently accepted StandardMarkedBall are reused explicitly;
they are not all freshly rebuilt by this four-source gate.

Scope remains one kink, either sign, and the actual **CorrectedNext** finite
filling. The older raw attachment model, arbitrary finite kink families,
arbitrary geometric Casson handles, DET, compatible smoothing, proper
h-cobordism product and original four-dimensional theorem remain distinct
unproved obligations. No submission or full-theorem completion is claimed.
