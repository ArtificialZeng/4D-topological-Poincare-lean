# Actual protected regular transport

Task: CODEX-PROTECTED-REGULAR-TRANSPORT. Owner: Codex native_spatial_field_peer. Exclusive scope: research/git_codex/actual_protected_regular_transport/. Status: IN_PROGRESS.

Given original smooth g on the actual capped W, compact original sublevels, the original bottom/top baseline identities, d<a<b, and absence of all three kinds of critical points on [a,b], internally construct R : RegularTransport U g a b with R.depth=d, tsupport R.field ⊆ {d<g}, and ∀x, g x≤d → ∀t, R.flow x t=x. In particular R.ambient and its inverse fix the prescribed original low sublevel. No desired field/flow/support/homeomorphism is an input.

Dependencies: actual static native regular-slab field/product supplier 202f637e58ebd3d5ef42d7a046fcfe36c4e0fd24; established capped compact-support ODE completeness and slab scalar bounds. Construction: smooth scalar cutoff at e=(d+a)/2 times the already constructed static field, then SAME-field actual complete flow and constant-time transport. Mathematical source: standard compact-support vector-field cutoff and regular Morse slab integration. This is the compatibility supplier for an eventual proper exhaustion; no infinite exhaustion, handle cancellation, DET, smoothing or Poincaré conclusion is asserted.

Completion: official Lean 4.35.0 source compilation, zero diagnostics, all owned/public/private/generated declarations checked for only propext/Classical.choice/Quot.sound, no owned axiom/unsafe/partial/implementedBy, source hashes and Git proof+handoff SHAs recorded.
