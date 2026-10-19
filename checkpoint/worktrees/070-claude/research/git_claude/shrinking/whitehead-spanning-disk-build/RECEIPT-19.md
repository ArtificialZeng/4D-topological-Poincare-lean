# Compile and axiom receipt 19 — WhiteheadGapFamily.lean (all-gap tagged height family)

- Source: `research/git_claude/shrinking/WhiteheadGapFamily.lean`, 213 lines, sha256
  `20143a1c5973c4c9fce42f0d9d3f4a98968095905e222b2e816629d40d10935c`. It has 7 theorems and the definitions `hatchLimitSet` and `SubinductionDisk`.
- Import: frozen `WhiteheadTaggedRelevel` (`5c819b3b`). It uses DS045's `wordMap_eq`, `wordShift_le`,
  `wordShift_nonneg`, endpoint recursions and `zero_lt_leftEndpoint`, all read-only. No earlier file was edited.
- Compiler: official Lean 4.35.0 with `-DautoImplicit=false -DmaxHeartbeats=8000000`, via
  `leancheck-combined-path.sh`. Result: exit 0, empty output.
  - Repairs before success: a numeral equation needed an explicit `ℝ` ascription; one double `one_div_pow`
    rewrite; one redundant `ring`.
- Control: a copy with the final disjointness step replaced fails with an error and exit 1.
- Axioms (`AxCheckWGF.lean.txt`, output `axioms-run-19.txt`): 9 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`,
  `admit` or `axiom`.
- Main theorem `exists_gap_family (I : List Bool → Type*) [∀ v, Finite (I v)] ε κ` (positive, with
  `ε v + κ v < (1/3)^(|v|+1)`). It gives `W v` and `θ v` for every gap, with:
  - every per-gap conclusion of `exists_tagged_subinduction`;
  - height windows within `ε v + κ v` of the closed gap `v`;
  - for each depth `d`, joint injectivity of `(⟨v, t⟩, p) ↦ θ v t p` on the tagged limit set over all gaps of
    depth `d`.
