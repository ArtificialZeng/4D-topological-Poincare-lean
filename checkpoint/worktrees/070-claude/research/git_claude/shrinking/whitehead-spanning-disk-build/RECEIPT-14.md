# Compile and axiom receipt 14 — WhiteheadRotationPair.lean (CL-ROTATED-PAIR-RELEVEL checkpoint 1)

- Source: `research/git_claude/shrinking/WhiteheadRotationPair.lean`, 172 lines, sha256 `6bc213fd914e98c479feba793715c4fa96c59e05711949074c13210f36c52cf3`. Single import
  `WhiteheadSpanningDiskRotatedStages` (`e6900cf9`, the fixed producer, unchanged).
- Compiler and environment as in receipt 01 (official Lean 4.35.0, pinned stable435 caches, only this module compiled).
  Final result: exit 0, empty output (no error, no warning), first attempt.
- Axioms (`AxCheckWRP.lean.txt`, output `axioms-run-14.txt`): all theorems and `rotIsotopyHomeo` depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in the source.
- The cutoff `rotCut = clamp01 (2 - 2r)` is continuous and piecewise linear; nothing here is claimed smooth.
