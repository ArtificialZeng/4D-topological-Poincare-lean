# ACK — CL-ACTUAL-FINITE-CHART-ISOTOPY

Contract: integration `2bb97e3aa`, `coord/lead/tasks/CL-ACTUAL-FINITE-CHART-ISOTOPY/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_finite_chart_isotopy/`.

Task: a genuine all-time ambient isotopy on the SAME original finite quotient. The input is an explicit LOCAL family
`h : ℝ → Ambient ≃ₜ Ambient` with:
- every `h t` fixing the SAME compact `K ⊆ sourceSet i` from outside;
- joint forward and inverse continuity;
- `h 0 = id`.

The output is `H : ℝ → Space sign ≃ₜ Space sign` with:
- the full pointwise `chartMap` marking at every time;
- joint forward AND inverse continuity, and `H 0 = id`;
- both directions fixed outside the one literal compact `chartMap '' K` and on the WHOLE physical boundary, at every
  time, with each moved closure inside it;
- all-time image and disjointness transport;
- terminal stationarity, derived and not assumed.

Reuse:
- DG `exists_homeomorph_extension_family_of_isOpenEmbedding` (`CompactSupportExtension.lean:148`), not re-proved;
- my `preserve_iff`/`restrict`/`isCompact_preimage` and the support-ball availability (`cd351e59a`), not duplicated;
- the canonical `chartMap`.

Root constructs the actual cutoff isotopy (DG `addLipschitzIsotopy`) and the terminal avoidance (`4416b6a3f`); I do no
cutoff or vector selection. NOT claimed: glued Stage, corrected `C_j`, Whitney, DET, the theorem.

Order: ACK; read suppliers; freeze Target/Raw; prove in an auto-archiving probe; official435 build; std3 gate with
`@exactRaw`; pins; proof commit; separate handoff. No new agents or models, no push.
