# ACK — CL-NATIVE-FINITE-TWIST (root dispatch `f9f3a63b1056bd5dd6a4856034a70cde1441cea9`)

Claude ACKs `coord/dispatch/claude-native-finite-twist/PROMPT.md`. Work stays in the same session and worktree, in
the new exclusive scope `research/git_claude/native_finite_twist/`.

**Fixed inputs.**
- My `b37b1d9cbae13e3b696431ba19cd7dee3c5c8e06`: `NativeEqualIndexSard`, `NativeEqualIndexPosition`,
  `NativeEqualIndexEnds`, unchanged.
- Codex native `ff37ddebe2440f0f11897ca7529f34c79ab7acb8`.
- Reference `EqualIndexPosition.lean:473-551`, ported and not imported.

## Plan

- **CP0.** The actual finite bad set. For the original `D`, `F`, `p`, `hp`, `Q`, `hQ` and `hkQ` (`k_q = 1`), with
  `1 ≤ k_p` and `ρ > 0`, there is ONE `z` with `‖z‖ < ρ` that avoids every ORIGINAL
  `F.sardMap p hq ε c η hp '' F.sardDom …` for `q ∈ Q`.
  - The proof uses the two-value inclusion and `Set.finite_iUnion`.
  - Empty `Q` is allowed.
- **CP1.** `exists_native_twist_stage`, with the EXACT reference hypotheses plus the native `hg`, `htan` and `hint`.
  - The corridor `hlev` covers ONLY `[g p + 32ε, c]`, and `c ≤ g q - ε` is non-strict.
  - The proof is the reference direct proof with `rightSphere_twisted_subset` and the old `F.landing` / `F.sardMap`.
    It does not use the stronger `disjoint_spheres_twisted` signature.
  - Output: the actual `E` and `FE`, end tangency, `E.chart = D.chart`, `E.rm p ^ 2 = 32ε`, the other `rm`
    unchanged, both `V` laws, every left sphere over `Q` unchanged relative to `F`, and disjoint spheres at the
    common `c`.
- **CP2.** `FE.flow t x = F.flow t x` on both physical ends, for all real `t`. It follows from the support law,
  `hint` and `flow_eq_on_ends_of_V_eq`.
- **Freeze.** Official 4.35.0 in the same native runtime, with only an own-objects prefix. One strict ALL-owned
  std3/safety gate, receipts, commit and SHA-linked handoff.

## Boundaries

- No finite-stage induction.
- No `arm_avoids_of_tube`: that is DeepSeek's DS173.
- No common-ε, corners or cap family: those are Codex's.
- Not claimed: all-pairs, positive-time arm avoidance, cancellation, a proper product, or Poincaré.
- No push and no account, model or permission change.
