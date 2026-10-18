# Independent review: actual variable-section push-off

**PASS.** I read the complete frozen proof body and the actual constant-section intersection classification and core fiber theorem it uses. No source was edited.

Reviewed source: `research/variable_plumbing_push_off/VariablePlumbingPushOff.lean`, SHA-256 `66065ac60c3a108607fb7c7f37b2c2b6355b8de1164b7bf7830b8e897d81a8b5`.

The map is the actual jointly continuous displaced-core map evaluated at `(x, σ x)`. It is not a new section-dependent gluing construction or a hypothesized filling. Its outer-circle and each closed-hole-piece formula follow from those literal maps.

The ordered source-pair classification is complete: when `σ x = 0`, it uses the exact two-center fiber theorem for the original core and excludes both double-fiber exceptions by the nonzero center value. When `σ x ≠ 0`, it applies the actual constant-normal classification at the value `σ x`, then uses the proved source-center equality to replace this value by `w`. Thus it does not require the section to be constant away from the centers and introduces no unexamined seam alternative.

The set-level intersection theorem has the correct directions of both image witnesses. The core is injective on the section zero set because neither original double-point preimage can be a zero. The additional disjointness theorem correctly requires constancy on the actual whole source-hole pieces: every opposite-sheet displaced core parameter lies there, so it cannot also be a section zero. It does not infer this stronger fact merely from values at the centers.

This batch does not prove a zero-set formula for a particular section, a signed intersection number, an orientation comparison, or a preferred longitude. In particular it classifies intersections of the pushed-off image with the old core; it does not assert injectivity of the variable pushed-off map itself.

Independent official Lean 4.35.0 gate: one fresh source compiled into this review's own objects, with empty diagnostics; all 12 public axiom queries succeeded and use only `propext`, `Classical.choice`, and `Quot.sound`; forbidden proof tokens and unresolved imports are both zero. All 4065 actual import-header source hashes and 4104 tracked source/configuration/provenance hashes remained fixed. The exact machine-readable record is `evidence/verification.json`; the full query source is `evidence/AxiomAudit.lean`.
