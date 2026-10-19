# Compile and axiom receipt — WhiteheadCantorExitDense.lean (sub-induction input B)

- Source: `research/git_claude/whitehead_cantor_exit/WhiteheadCantorExitDense.lean`, 107 lines,
  sha256 `772d8796677aea11196b8bd84115f393d8b0018b600e1bd1d83e398e454124d1`. Single import `WhiteheadCantorExit`
  (`72bbe652`, unchanged).
- Built with the packet helper `coord/dispatch/claude-whitehead-cantor-exit/compile.py` (official Lean 4.35.0): exit 0,
  empty compiler output (`evidence/compile-dense.txt`, JSON record in `evidence/`).
- Axioms: `audit/AxCheckWhiteheadCantorExitDense.lean`, same helper, output `evidence/axioms-dense.txt`. All 8
  theorems depend on exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom`.
- Revision: adds `finite_words_length_eq/lt`, `isClosed_iUnion_closedGap_lt`, `exists_ball_avoiding_gaps` (an exit level
  has a ball meeting no closed gap of depth `< m`; the box-avoidance step of the sub-induction). `Mathlib.Data.Set.Finite.List`
  is not in the object banks, so word finiteness is proved directly.
