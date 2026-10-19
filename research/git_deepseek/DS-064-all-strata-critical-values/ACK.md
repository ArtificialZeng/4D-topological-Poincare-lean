# DS-064 ACK

Task: integration `10c4c724`, `coord/dispatch/deepseek-all-strata-critical-values/`, contract commit
`c63674c3`.  Owner: existing DeepSeek Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch
`agent/deepseek`.  Exclusive output: `research/git_deepseek/DS-064-all-strata-critical-values/` plus
`coord/handoffs/DS-064-*.md`.

Obligation, implemented consecutively without review wait:
1. `exact_membership_checkpoint` — the literal original
   `ProperJointHandles.JointFamily U g f₀ f₁ u v N`: expand the union of the three finite image sets and
   retain actual point witnesses, showing `c ∈ allCriticalValues F` iff the value is realised by an
   actual critical point of the interior/bottom/top stratum whose value lies in `Icc u v`.
2. `common_band_checkpoint` — under the six endpoint-only `RegularEndpoints` hypotheses, for every
   `c ∈ allCriticalValues F` produce `ε > 0` with `Icc (c-ε) (c+ε) ⊆ Ioo u v` and with the whole band
   containing no other critical value in any of the three strata, deriving the three pointwise
   equal-value consequences from checkpoint 1.  Multiple points and multiple strata sharing `c` remain
   allowed; no nonempty/bounded/compact-F/T2 assumption is added.

Officially compiled with Lean 4.35 and both terminals audited to the standard three axioms, then proof
commit and handoff.  DS063 belongs to the `deepseek-4` worktree and is not duplicated; DS065 is a later,
separately committed packet.
