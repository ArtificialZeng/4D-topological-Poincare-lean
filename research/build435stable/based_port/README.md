# Official Lean 4.35.0: Based Van Kampen port

Only `stable435/differential-geometry/DifferentialGeometry/Topology/VanKampen/Based.lean` was edited for this task. Preserved reference and rc3 copies were not changed.

The stable Mathlib fundamental group is now `End` of the fundamental groupoid object. Delooping explicitly packages arrows with `End.of` and extracts them using `asHom`. Equality is reduced with `End.ext`. Equal-basepoint naturality eliminates the marked basepoint equality and uses the actual `mapOfEq_apply` formula. The cover square uses actual path-class map/cast identities, retaining the same four inclusion maps.

All 38 public declaration signatures match the preserved reference verbatim up to whitespace. No hypotheses were added and no conclusion was weakened. No `sorry`, new axiom, or implicit coercion workaround was introduced.

Actual official-stable `lake build DifferentialGeometry.Topology.VanKampen.Based` succeeded (1735 jobs). The build emits three compatibility suggestions for this legacy file importing module-system Mathlib modules, and corresponding dependency replays; it has no proof or style warnings from the port. Fresh direct-source Lean checking produced an empty log. All 38 public axiom queries passed with only `propext`, `Classical.choice`, and `Quot.sound` (five are axiom-free).

`verification.json` records exact source hash, toolchain, results, and query list. `stable-port.diff` gives the full implementation-only change. This is a reference dependency migration, not a claim that the full Poincare formalization is complete or that the complete isolated project has passed its stable integration gate.
