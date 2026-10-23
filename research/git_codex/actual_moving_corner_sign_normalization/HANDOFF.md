# CX-ACTUAL-MOVING-CORNER-SIGN-NORMALIZATION handoff

Proof commit: `1d2c6c44f0099aac0ae535f7ed084a06b77cfae9`.
Author branch: `agent/codex-desk`.
Proof author: Codex subagent original_clearing_milestone_review (author role).
Recorded UTC: 2026-10-23T04:15:05.184485+00:00.
Authority: parent's explicit scoped collaboration assignment and frozen Target;
there is no separately recorded integration task commit.

## Delivered

`Poincare4D.ActualMovingCornerSignNormalization.movingCornerSignNormalization`
proves `movingCornerSignNormalizationTarget`, and the raw theorem
`moving_corner_sign_normalization` repeats its exact type. One identity or
conjugation `R` fixes every real parameter, transports the actual open domain
and local smoothness, preserves clean three-column independence along the
whole interval, and makes both actual corner volumes positive. Only `χ`
becomes `χ ∘ R`; `δ` and `σ` are unchanged.

## Actual verification

- Target-001, Core-002, Main-001, Raw-001, Audit-001: official Lean 4.35.0 exit 0,
  zero warnings in all final receipts.
- `build/AuditMovingCornerSign-001.json`: ALL 12, private 0, generated 0;
  only propext/Classical.choice/Quot.sound; no owned unsafe/partial/implementedBy
  or axiom declaration. Main = frozen target = literal raw type.
- `VERIFICATION.json` binds all accepted source/snapshot/log/environment/object
  hashes. `MANIFEST.json` binds the 28 evidence/source files plus its own
  separately tracked manifest. Initial successful Core warning attempt retained.
- This is an author gate, not an independent semantic review.

## Direct next consumer

Prepend this scope's `objects` path and import `MovingCornerSignMain`.
Apply the theorem to the actual maps and the positive endpoint-volume product,
then supply `χ ∘ R`, `R ⁻¹' Uχ`, transported smoothness and clean columns,
and the two positive volumes to the already proved local circular band pair.
`R` is uniform over the entire source; do not replace it by two endpoint choices.

The original geometric product and clean-column data remain required inputs.
This package does not construct the full source partial-diffeomorphism record,
prove prescribed framing/embedded Whitney disks/DET/handle cancellation,
or complete the original Poincaré theorem. No other scope was modified.
