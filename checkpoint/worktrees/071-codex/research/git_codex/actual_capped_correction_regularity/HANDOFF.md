# Actual capped correction regularity — proof handoff

Proof commit: `4c5e40b6fbcdaeca375fde03d353537c4f13d0d8` on `agent/codex`.
Owner: Codex subagent `/root/progress_deepseek`, completing inherited Codex drafts.
Exclusive scope: this directory only. No original source, architecture, percentage,
DeepSeek/Claude worktree, whole-three-stratum patch or bounded model pair was edited.

Actual result: ten public local theorems in `BottomCorrectionRegularity.lean` and
`TopCorrectionRegularity.lean`. Each original open core has the literal corrected
profile equality and moving-sublevel formula; one open neighborhood works at all
real times; native-Icc `mfderiv` agrees with the already proved profile derivative;
`0<δ`, `40*δ<R₁²-R₀²`, `s∈[0,1]` imply noncriticality on the core. These are the
existing numerical profile conditions, with no assumed corrected-function
regularity, boundaryless manifold, or replacement atlas.

Validation: official Lean4.35, latest `BottomCorrectionRegularity-011.json`,
`TopCorrectionRegularity-002.json`, `Audit-003.json` all exit0/zero warnings and
source-hash matched. The audit traverses all 11 owned declarations (10 public
plus generated `TangentSpace.eq_1`) and rejects nonstandard axioms,
axiomatic/unsafe/partial/implemented-by declarations. Every dependency uses only
`propext`, `Classical.choice`, `Quot.sound`. See `VERIFICATION.json` and exact logs.
Old WIP and all failed attempts are retained; the failure repair is confined to
real-codomain tangent-space elaboration inside the two derivative proofs.

Next real consumer: root's finite whole-three-stratum correction on the same
original `W`. To transfer this noncriticality to the sum, prove every other
correction vanishes on an actual neighborhood of the chosen core. No product,
Whitney cancellation, DET or original Poincare completion is claimed.
