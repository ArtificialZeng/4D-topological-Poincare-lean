# Compile and axiom receipt 04 — WhiteheadSpanningDiskTubeHatch.lean (CL-WHITEHEAD-TUBE-PREIMAGE, milestone 1)

- Source: `research/git_claude/shrinking/WhiteheadSpanningDiskTubeHatch.lean`, 320 lines,
  sha256 `55a960e0a7906fedeb52b2b73c59b0925f9444f13cbdd668b348a748733ec87d`; single import `WhiteheadSpanningDiskTube`
  (sha256 `283bba04…f67fc`, unchanged since receipt 03).
- Compiler and environment exactly as in receipt 01 (official Lean 4.35.0, pinned stable435 caches, only the new
  module compiled). Result: exit 0, empty output. The first compile also exited 0, with linter notes on two
  `ext <;> simp <;> ring` lines whose `ring` was unreachable; `ring` was removed (no statement changed).
- Axioms (`AxCheckWSDTH.lean.txt`, output `axioms-run-04.txt`): all 23 terminal declarations depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom` in the source.
