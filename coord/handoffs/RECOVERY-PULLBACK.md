# RECOVERY-PULLBACK — Claude author handoff

Proof commit: `4ab1d7eed7e157b008d4bf826742e43f7a72bd95` (parent `fad51c91caa7e8816499caec89e4f34512e0c52d`).
Contract: `coord/tasks/RECOVERY-PULLBACK.md`, sha256 `4ec15d82559ec1a03ab5af9e143efb8b6b836dda263eae03e50fd095874616c0`, implemented unchanged.

Source: `research/cli_recovery/parameter_pullback/CanonicalParameterPullback.lean`, namespace
`LashofCanonicalParameterPullback`, importing only the canonical
`Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract`. It does not import or modify
the provisional flat Contract/RegularFamilyOperations.

- `pullback f r` has `eval := f.along r` (`pullback_eval_eq_along` is `rfl`); regularity comes from
  `isLocalHomeomorph_total_pullback`, a statement about the original total map. No injectivity,
  openness or manifold assumption on `r` or the spaces.
- `pullback_eval` (simp, `rfl`) and `agreeNear_pullback` match the exact contract statements. The latter
  reuses the same witness `W`, so the common open germ is unchanged.
- Nonvacuity: `pullback_id_eval` (identity parameter map), `pullback_identity_eval` (identity family).
- Attribution: the two total-map lemmas are ported from Codex
  `research/parallel_codex/regular_family_time_pasting/ParameterBaseChange.lean`, renamed and restated
  for the canonical contract.

Author gate: `python3 tools/lean_check.py --task RECOVERY-PULLBACK <source>` gave
`AUTHOR_KERNEL_PASS_PENDING_PEER`, all_owned 9, empty diagnostics. Every declaration uses only
propext/Classical.choice/Quot.sound. Evidence: `coord/milestones/RECOVERY-PULLBACK/20261018T045202Z/`.
Ordered sources: the proof module, then the generated `AllOwned.lean`.

Status L1. Still needed: Codex semantic review, independent candidate and assembled-tree kernel gates,
and integration. This is not Lashof B, smoothing, DET, Casson standardness or Poincare.
