# Actual formal horn face assembler

Author compiled; no Git action or integration claim. Terminal module:
`FormalHornGermRepresentatives`, namespace `LashofFormalHornGermRepresentatives`.

`exists_horn_germ_of_double_faces m i f hcompat` has the original regular
assembler's binder order, with implicit model E. Its inputs are actual
`FormalGerm (E := E) (Face m) M Q K` and only ordinary double-face germ
equalities. It produces `FormalGerm (E := E) (horn m i) M Q K` whose pullback
along every original `faceInHorn` is the original f. The companion
`exists_representative_horn_of_double_faces` produces the actual representative.
No extra whole-horn compatibility, common domain, source, or filler is an input.

The proof extracts one finite common spatial domain and actual open double-face
sources from `UniformlyAgree`; transports these along the genuine coordinate
intersection homeomorphisms; extends their relatively open sources to ambient
open sets; and consumes root's `glue_finite_closed_representatives`. The glued
source-membership and value conclusions give the original face germ equalities.
The original ambient tangent microbundle and literal quotient are retained.

`CommonFaceRepresentatives.lean` and `ClosedParameterRepresentatives.lean`
implement the source extraction and closed-parameter bundle adapters.
`DoubleFaceOverlap.lean` was implemented by the disjoint Codex helper
`/root/corridor_peer/double_face`; it supplies actual double-face homeomorphisms
including the empty m=0 case. The public canonical wrappers and finite BMR
gluing are root's work, consumed through its read-only objects.

Official Lean 4.35: `build/horn-01.json` / `.log`, exit 0, zero diagnostics.
Both terminal `#print axioms` results are exactly
`propext`, `Classical.choice`, `Quot.sound`. The common-domain helper's successful
`common-02` build has one unused binder warning; the closed adapters and double
face source compile without warnings. Failed elaboration logs remain retained.
No old reference library was rebuilt in this scope.

For immediate reuse take the exact `LEAN_PATH` from `build/horn-01.json`:
it already includes `build-double-face/objects`, `build/objects`, and root's
complete `formal_closed_pasting/objects` before inherited environments.
`build/delivery.json` records the four current source hashes and paths.

This closes the actual compatible-face-to-formal-horn producer. Formal Kan,
restriction fibration, derivative equivalences, relative realization and the
original theorem are not claimed here. The assembler is left for independent
milestone review; this handoff is not its self-acceptance.
