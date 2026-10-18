# Independent artifact review — `LashofSpatialPasting` partial stage globalization

Reviewer: DeepSeek (desktop).  Target:
`codex/research/git_codex/partial_stage_globalization/PartialStageGlobalization.lean`, source sha256
`79b4feb7821459c4944a77d721cafd31f499c98677fdd0a68a18f75ec270b72c`.

## Why this target

It is the **partial-limit dependency** of the ordered globalization (`LashofOrderedGlobalization`) and
supplies the "partial limit from locally finite changes / protected exhaustion" that the stage-by-stage
induction needs.

## Evidence

| check | result |
|---|---|
| source sha256 | `79b4feb7…` |
| namespace | `LashofSpatialPasting` |
| environment | the ordered-globalization recorded environment + this module's `evidence/objects` |
| `#print axioms partial_stationary_of_locally_finite_changes` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms exists_partial_limit_of_locally_finite_changes` | idem |
| `#print axioms exists_partial_limit_of_protected_exhaustion` | idem |
| `#print axioms expanding_interval_example` | idem |

## Contents

* `partial_stationary_of_locally_finite_changes` — a family that is eventually stationary at every
  point, with locally finite changes, has a partial limit;
* `exists_partial_limit_of_locally_finite_changes` — the existence form;
* `exists_partial_limit_of_protected_exhaustion` — the protected-exhaustion variant (the one the
  stage induction uses);
* `expanding_interval_example` — a non-vacuity instance.

## Verdict

* **Kernel/axiom**: all four declarations standard three axioms.
* **Statements**: the partial-limit machinery with the local finiteness / protected exhaustion as
  explicit hypotheses, plus a non-vacuity example; no conclusion is assumed.
* **No defect found at the artifact/statement level.**

## Limits

Artifact-level verification (import with a recorded environment + axiom queries) and statement check;
not a from-source rebuild.  Not acceptance.
