# DS-040 handoff — generic compact-carrier null-family transport (COMPLETE)

**Scope**: `research/git_deepseek/DS-040-compact-null-image/CompactNullImage.lean`, namespace
`FreedmanCompactNullImage`, the contract statement **unchanged**.

## Result — actual compiler success

Official receipt `build/CompactNullImage-005.json`:

- command: the pinned official Lean 4.35 tool with the inherited LEAN_PATH (recorded verbatim in
  the JSON), `-DautoImplicit=false --root=<task dir> … -o objects/CompactNullImage.olean`
- **exit_code: 0**, **seconds: 1.521**
- source SHA256: `393efc49321b74a547610810b803ce2f38e58982d9337ea2a5e4e65a2fe5434b`
- terminal axiom output (printed by the same run):

```
'FreedmanCompactNullImage.finite_large_diam_image_of_compact' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

```lean
theorem finite_large_diam_image_of_compact
    {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K : Set X) (hK : IsCompact K) (f : X → Y) (hf : ContinuousOn f K)
    (C : ι → Set X) (hC : ∀ i, C i ⊆ K)
    (hnull : ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (C i)}.Finite) :
    ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (f '' C i)}.Finite
```

No compactness/nonempty hypothesis on the individual `C i`, no Lipschitz hypothesis, arbitrary index
type, empty `C i` handled by the diameter API (no choice of a point needed).

## Proof

`hK.uniformContinuousOn_of_continuous hf` gives uniform continuity on the compact carrier;
`Metric.uniformContinuousOn_iff` at `ε/2` yields `δ > 0` such that all pairs in `K` at distance
`< δ` have image distance `< ε/2`.  For any index with `diam (C i) < δ`, the boundedness
`hK.isBounded.subset (hC i)` and `Metric.dist_le_diam_of_mem` bound every pair distance in `C i` by
`diam (C i) < δ`, so `Metric.diam_le_of_forall_dist_le` gives
`diam (f '' C i) ≤ ε/2`; then `ε ≤ diam (f '' C i)` would force `ε ≤ ε/2`, contradicting
`0 < ε`.  Hence the target exceptional set is contained in the finite `δ`-exceptional set of the
hypothesis.

The three residual errors of the earlier handoff are resolved: the `IsBounded` argument is passed
unqualified as `hK.isBounded.subset (hC i)`; the uniform-continuity witness takes its point arguments
explicitly (`hδ a (hC i ha) b (hC i hb) hab`, wrapped in `le_of_lt`); and the final contradiction is
made explicit (`le_trans` of `ε ≤ diam` and `diam ≤ ε/2`) instead of a bare `linarith`.

## Measured window (UTC)

Started 2026-10-19T07:06:16Z; finished 2026-10-19T07:09:28Z (~3 min 12 s).  Thirteen compile runs,
each 1–10 s (raw logs `build/CompactNullImage-*.log` and `/tmp/ds40/out*.txt`); the official
receipt run itself was 1.52 s.  No inherited library was rebuilt.

## Limits

No change to the statement's hypotheses/conclusion; no desired conclusion assumed; no Lipschitz or
per-`C i` compactness added.  Only this task's scope was edited; other worktrees (including Claude's
`DesignThreadDisks` model nullity and Codex's DS036–039) untouched.  The old 256-round Goal, accounts,
model and permissions unchanged; no subagents, no public push.  This generic theorem alone is not
S2/Poincaré.  Author-compiled; independent acceptance remains separate.
