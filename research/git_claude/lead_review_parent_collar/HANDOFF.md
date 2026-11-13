# HANDOFF — LEAD-CL-REVIEW-PCOLL (reviewer: Claude Opus 5.5, 2026-11-13) — FINAL

Overall verdict: **BLOCKER** (see REVIEW.md, verdict table first).
- Q1 PASS_WITH_SCOPE: plug compiles into the `SeamCollar` constructor (`RevPCPlug-001`); needs A0
  `parentMark = childMark`; `κ = ε` coupling makes `ParentCollar` non-monotone in `ε`.
- Q2 PASS: corrected = old formulas on the whole core cylinder for every profile (`RevPCCore-001`).
- Q3 PASS: admissible profile with `L = 1/4`, `κ = ε` exists (`RevPCProfile-001`, `exists_profile`).
- Q4 BLOCKER: for the positive sign the frozen cone `jPolarR` is non-injective (its Jacobian changes sign)
  where `D ≪ D̃`, which includes points of `parentSide`. So `pcollA3JunctionTarget` is false and
  `ParentCollar` with `sign k = false` is uninhabitable (ARGUED; COMPILED model `modelR_not_inj`; NUMERIC
  colliding pair in `dev/num/pair_out.txt`).
Accepted theorems E / inj / corner homeo are unaffected.
Builds: RevPCPlug-001, RevPCProfile-001, RevPCCore-001, RevPCAudit-002 (axioms: propext, Classical.choice,
Quot.sound). Nothing written outside this directory; no git state changes.
Next: author redesigns the cone (REVIEW.md "Required changes" 1–2), re-freezes statements, re-review.

## REVISION-2 RE-REVIEW (2026-11-13) — FINAL
Overall verdict: **PASS_WITH_SCOPE** (REVIEW_R2.md). The BLOCKER of REVIEW.md is resolved.
- Q1 PASS_WITH_SCOPE: independent float transcription (`dev/num/r2.py`), same parameters as review 1:
  0 parent-side collisions in rev 2 (both signs, both junctions) against 224/203 in rev 1 (positive sign); constant
  det sign in admissible boxes. Undocumented constraints: `κ/η₀ < 1/8` (positive sign, cutoff region; sign change
  at 0.2) and negative-sign `η₀ < ~0.0092` (corner crossing at X = 0.0184; sign change at η₀ = 1/32). The author's
  "robust to κ/η₀ 0.5" claim is wrong.
- Q2 PASS: `RevPCPlugR2-001` (`seamCollar_of_plugR2`, `ParentCollarR2.restrict`), `RevPCAuditR2-002`.
  Gluing `parentMark = childMark` still a hypothesis (cited lemma not on LEAN_PATH).
- Q3 PASS_WITH_SCOPE: J0–J4 architecture right. J1/J2 miss the O(1) change of the radial Im x coefficient
  (1 → D/D̃, discontinuous at the rim, so the soft estimates cannot be reused as is). Sizes 1300–2200 rather than
  1050–1600.
Failed official build: RevPCAuditR2-001 (field-notation slip), fixed in -002.
