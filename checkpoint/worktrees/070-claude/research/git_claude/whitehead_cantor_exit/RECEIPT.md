# Compile and axiom receipt — WhiteheadCantorExit.lean (CL-WHITEHEAD-CANTOR-EXIT)

- Source: `research/git_claude/whitehead_cantor_exit/WhiteheadCantorExit.lean`, 267 lines,
  sha256 `6eaa8a89d6ccbd74707873ce4aa15c2a24ee0422b46d59fc37c441e75039683b`. Imports exactly `CantorGapIntervals`
  (DS045 `bca4b268`, object read-only) and `WhiteheadSpanningDiskBoxHeight` (`9fb2875a`, object read-only).
- Built with the packet helper `coord/dispatch/claude-whitehead-cantor-exit/compile.py` and its `environment.json`
  (official Lean 4.35.0, `-DautoImplicit=false -DmaxHeartbeats=8000000`; output only into this scope's `objects/`).
  Final record `evidence/1792411063678903000-WhiteheadCantorExit.json`: exit 0, empty compiler output (no error, no
  warning). `evidence/compile-final.txt` keeps the printed record. One earlier failed run (exit 1) is kept as
  `evidence/1792411037477957000-WhiteheadCantorExit.json`. Its repairs: a gap-width rewrite replaced by
  `(1/3)^k·3^k = 1`; an unused hypothesis `c ∈ {1, 2}` dropped, since the parity argument works for every natural `c`.
- Axioms: `audit/AxCheckWhiteheadCantorExit.lean`, built by the same helper (record
  `evidence/1792411087554527000-AxCheckWhiteheadCantorExit.json`, output `evidence/axioms-final.txt`). All 22
  theorems depend on exactly `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; no `sorry`, `admit` or `axiom`
  in the source.
- Root's three contract propositions are restated verbatim (namespace renamed to
  `Poincare4D.BingShrinking.Whitehead.CantorExit`) and proved:
  `symmetricExitGoal_holds : SymmetricExitGoal`, `originalBoxGoal_holds : OriginalBoxGoal`,
  `exists_cantor_box_avoiding_disk : InstantiatedDiskGoal`.
