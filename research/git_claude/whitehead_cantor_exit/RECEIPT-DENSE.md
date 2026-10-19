# Compile and axiom receipt — WhiteheadCantorExitDense.lean (sub-induction input B)

- Source: `research/git_claude/whitehead_cantor_exit/WhiteheadCantorExitDense.lean`, 67 lines,
  sha256 `1134c50ade2ac6e8325e9d2022956c9c540c5433e6b54bc69f03fd76cf7d8f41`. Single import `WhiteheadCantorExit`
  (`72bbe652`, unchanged).
- Built with the packet helper `coord/dispatch/claude-whitehead-cantor-exit/compile.py` (official Lean 4.35.0): exit 0,
  empty compiler output (`evidence/compile-dense.txt`, JSON record in `evidence/`).
- Axioms: `audit/AxCheckWhiteheadCantorExitDense.lean`, same helper, output `evidence/axioms-dense.txt`. All 4
  theorems depend on exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom`.
