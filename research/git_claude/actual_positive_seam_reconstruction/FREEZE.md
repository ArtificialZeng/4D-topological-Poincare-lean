# Freeze — CL-ACTUAL-POSITIVE-SEAM-RECONSTRUCTION

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

There are NO new definitions. `radialMark` is imported from my committed `ParametricPortSeamTarget` (`87a3d7ada`), and
the `n`/`sign`/`count`/`W`/`R`/`hscope`/`hr`/`hRW` shapes are copied from it verbatim.

`positiveSeamReconstructionTarget` is ONE conjunction of the contract's four clauses, every parameter quantified:
1. Parent. `t ≠ 0 → globalRay … (b,t) = explicitAttachMap sign count k a →
   ∃ c ∈ torusBoundary (count k), b.val.val = explicitAttachMap sign count k c ∧ a = radialMark t c`.
2. Child, block ray. `t ≠ 0 → blockRay sign (b,t) = correctedMark sign a →
   ∃ u ∈ torusBoundary c, b.val = correctedMark sign u ∧ a = radialMark t u`.
3. Child, global ray. The same as 2 with `b : Cut sign`, `globalRay` and `b.val.val`, for every admissible
   `W`/`R`/`hscope`/`hr`/`hRW`.
4. Clock uniqueness. `u ∈ torusBoundary c → v ∈ torusBoundary c → s ≠ 0 → t ≠ 0 →
   radialMark s u = radialMark t v → s = t ∧ u = v`.

Hypotheses are only the actual point equalities and `t ≠ 0`. No new premise and no success input. The raw consumer is
`exactRaw`.
