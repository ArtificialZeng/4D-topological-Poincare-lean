# Compile and axiom receipt 28 — WhiteheadLimitQuotient.lean, CP2 (CL-PROTOTYPE-LIMIT-QUOTIENT)

- Source: `research/git_claude/shrinking/WhiteheadLimitQuotient.lean`, 116 lines, sha256 `6dfa24a58b354660fc2443506218f929f9a89c23a1b5907b74f8edf9aa6ee96b`.
- It extends CP1 (`d0f34895`, receipt 27); CP1's declarations are unchanged. The contract is still imported
  unchanged (sha256 `c86605ae…`).
- Compiler: official Lean 4.35.0, `leancheck-limit-quotient-path.sh`. Result: exit 0, empty output.
  - Repairs before success: `collapseMap_eq_iff` takes the set explicitly, and two projection equalities need the
    `have … ; exact` form.
- Control: a copy whose final slice-(3) step is replaced fails with an error and exit 1.
- Axioms (`AxCheckWLQ.lean.txt`, output `axioms-run-28.txt`): every entry is exactly
  `[propext, Classical.choice, Quot.sound]`. That includes both terminals, `limit_trace_checkpoint` and
  `quotient_injectivity_checkpoint`. There is no `sorry`, `admit` or `axiom`.
- `quotient_injectivity_checkpoint : QuotientInjectivityCheckpoint`:
  - `continuous_levelCollapse`;
  - `levelCollapse_eq_iff` (the exact fibre law, from `collapseMap_eq_iff` and CP1);
  - the SAME family `exists_outer_family_wh (fun _ => Unit)` with `θ v = oldθ v ()`, keeping its tagged output,
    its membership in `A − J` and its distinct-gap disjointness;
  - `InjOn levelCollapse (originalDisks θ)`: a trivial fibre gives the same point; a nontrivial fibre is one
    `whSlice`, so slice-(4) gives the same gap and slice-(3) the same point. No injectivity premise is assumed.
