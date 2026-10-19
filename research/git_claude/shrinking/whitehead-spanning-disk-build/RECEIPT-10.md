# Compile and axiom receipt 10 — WhiteheadSpanningDiskReLevel.lean (sub-induction input A)

- Source: `research/git_claude/shrinking/WhiteheadSpanningDiskReLevel.lean`, 190 lines,
  sha256 `6f2ae15a425f6c0a5f40820a37428584a18e79f67e16364f9fc5525589a4235e`. Single import
  `WhiteheadSpanningDiskBoxHeight` (`9fb2875a`, unchanged).
- Compiler and environment as in receipt 01 (official Lean 4.35.0, pinned stable435 caches, only this module compiled).
  Final result: exit 0, empty output (no error, no warning).
- Repairs before success: the bump is `1` everywhere for an empty piece, so the re-leveling lemma assumes nonempty
  pieces (components) and `0 ≤ M`. A first draft used a placeholder for the no-pieces case; it was replaced by the
  hypothesis `0 ≤ M` before any commit, and the committed source contains no `sorry`. Two beta-redex goals were given a
  `show`. This Mathlib's `TendstoUniformly.continuous` takes a `∃ᶠ` hypothesis (`.frequently`). A deprecated name
  was renamed.
- Axioms (`AxCheckWSDRL.lean.txt`, output `axioms-run-10.txt`): all 11 theorems depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in the source.
- Revision: supersedes the first version committed with `80fd491a` (173 lines, 10 theorems, same results); adds
  `injOn_limit_of_pieces` (explicit nested-limit injectivity, requested by the CL-WHITEHEAD-SUBINDUCTION approval).
