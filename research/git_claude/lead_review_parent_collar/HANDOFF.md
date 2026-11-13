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
