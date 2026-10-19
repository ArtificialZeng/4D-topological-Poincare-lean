# Compile and axiom receipt 06 — WhiteheadSpanningDiskCollarTrunc.lean (CL-WHITEHEAD-COLLAR-TRUNCATION)

- Source: `research/git_claude/shrinking/WhiteheadSpanningDiskCollarTrunc.lean`, 1004 lines,
  sha256 `d596dc69c0dc624d0c8e8abc4004d3213ca0a0c4e7465dcea3041f79aebd1617`; single import `WhiteheadSpanningDiskTubeCollar`
  (sha256 `42b646bf…eb8b7`, unchanged since receipt 05).
- Compiler and environment exactly as in receipt 01 (official Lean 4.35.0, pinned stable435 caches, only the new
  module compiled). Final result: exit 0, empty output. Built in compiled stages; drafts containing `sorry`
  placeholders were never compiled into the final file or committed. Repairs were local proof steps only (strict
  bounds in two degenerate cap cases; `mul_div_cancel₀` for `wtε`/`√` cancellations; deprecated `Set.mem_diff` →
  `Set.mem_sdiff`; a `linear_combination` coefficient sign; unused `0 ≤ R` hypotheses removed from eight lemmas).
- Axioms (`AxCheckWSDCT.lean.txt`, output `axioms-run-06.txt`): all 66 theorems of the file depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in the source.
