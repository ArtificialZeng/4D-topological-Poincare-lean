# DS040 — generic compact-carrier null-family transport

Owner DeepSeek DESKTOP, actual existing worktree /Users/zeng/Lean4D-worktrees/deepseek on agent/deepseek. Do NOT touch deepseek-4 or repeat DS036–039; those categorical consumers transferred to Codex and RLP is now compiled. Claude owns actual DesignThreadDisks/model nullity; do NOT read/reprove/edit its source. This task is the reusable generic PSEUDOMETRIC theorem, useful as foundational upstream infrastructure; it alone is not new proof of S2/Poincare.

ONLY edit research/git_deepseek/DS-040-compact-null-image/ plus your DS040 ACK/handoff. Exact header is already in CompactNullImage.lean, smoke002 typechecks all hypotheses and leaves only proof goal:
```lean
theorem finite_large_diam_image_of_compact
    {X Y ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (K : Set X) (hK : IsCompact K) (f : X → Y) (hf : ContinuousOn f K)
    (C : ι → Set X) (hC : ∀ i, C i ⊆ K)
    (hnull : ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (C i)}.Finite) :
    ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (f '' C i)}.Finite
```
No compactness/nonempty hypothesis on each C i, no Lipschitz hypothesis, arbitrary index type. Do not change original definitions or add desired conclusions as hypotheses.

Mathlib-only imports alreadyprepared: MetricSpace.Bounded and UniformSpace.HeineCantor. Source root /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/.lake/packages/mathlib/Mathlib. Exact APIs:
- HeineCantor.lean:50 `IsCompact.uniformContinuousOn_of_continuous hK hf`.
- MetricSpace/Pseudo/Defs.lean:760 `Metric.uniformContinuousOn_iff`: epsilon/delta on original K.
- MetricSpace/Bounded.lean:494 `Metric.dist_le_diam_of_mem`; compactcarrier isBounded, then subset(hC i).
- Bounded.lean:449 `Metric.diam_le_of_forall_dist_le` with nonnegative bound and all pair distances.
Proof route: uniform continuity for epsilon/2 gives delta; if source diameter<delta, every pair of imagepoints distance<epsilon/2, so image diameter≤epsilon/2<epsilon. Thus target exceptional indices subset original delta-exceptional finite set. Handle emptyCi with diameterAPI, no choice ofpointneeded.

First edit proof, then actual compiler immediately:
```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-040-compact-null-image/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-040-compact-null-image/CompactNullImage.lean CompactNullImage
```
Use numbered actual logs, terminal std3 audit. Do not rebuild inherited libs. At most2 targeted API reads between edits/compiles; after3failed meaningful proofattempts handoffexactdiagnostic. Do not spend40stepsreadingwithoutediting.

On success create actualproofcommit then handoffSHA. Stage only thisscopeandDS040handoff; preserve all oldWIP. No rootapply needed for this authorizedscope/Bash/Lean/Git. No subagents, otherworkers, accounts, paidAPI, permissionmodechange or publicpush. After success consult next explicit sharedtask; no unassigned proofs just to maintain activity. Formal independentacceptance separate fromauthorcompiled.
