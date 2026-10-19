# CX-FORMAL-MODEL-INDEPENDENCE

Exclusive author: Codex / actual_boundary_rlp. Scope: this directory only.

## Exact obligation

For two topological additive model groups E and E', with original spaces M,Q
carrying both corresponding ChartedSpace instances, construct an actual iso
`formal (E := E) M Q X ≅ formal (E := E') M Q X`.
The topologies on M,Q, the closed/distinguished carrier X, the physical tangent
pairs M×M and Q×Q, the representative domain, base map, map source and values
are retained. Neither a comparison nor a realization is supplied as a premise.
Prove spatial restriction and all continuous parameter actions commute, then
prove the original differential commutes with this iso. The independently
chosen near-diagonal differential sources must be intersected if necessary.

Source: Lashof Aarhus notes, pp.292–300 coordinate invariance of the germ
complexes; consumer: actual comparison, printed p.306, followed by original
manifold relative handle B. Existing source-chart API fixes E and Q and does
not discharge this model-change obligation. Target-space transport belongs
to another author; no changes to that scope or to existing source transports.

Validation: official Lean 4.35.0, scoped exact-source receipts and terminal
axiom queries; allowed axioms propext, Classical.choice, Quot.sound. Typed
contracts alone are not mathematical progress or a closed comparison.
