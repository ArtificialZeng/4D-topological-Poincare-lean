# DS029 — actual formal time reversal, bounded disjoint follow-up

Owner: existing DeepSeek, `agent/deepseek`; worktree `/Users/zeng/Lean4D-worktrees/deepseek`.
The DS028 three-attempt closure turn has formally handed off at `b1cff45b`; its actual adapter at `46f0744f` is retained and credited. Codex corridor_peer now owns actual concatenation in **its own** `research/git_codex/formal_path_concat/`. Do not duplicate its two-piece gluing or edit that worktree.

## Exact new deliverable

Write only `research/git_deepseek/DS-029-formal-reversal/` and your corresponding handoff/receipt. Reuse fixed DS028 `TimeMaps.lean`, namespace `DS028`, at `46f0744f8a1a03c52819242153d33bcef90e758c`. Do not alter TimeMaps or any existing inputs. The new module name is `FormalPathReversal` (avoid generic colliding names).

For the original `LashofFormalSpatialGerms.FormalGerm (P × unitInterval) M Q X`, define `reverse H := reparam H DS028.timeReverse`. Prove:

1. `DS028.timeReverse.comp DS028.timeReverse = ContinuousMap.id _`.
2. `DS028.timeReverse.comp (DS028.atTime 0) = DS028.atTime 1` and the opposite endpoint law.
3. `reverse (reverse H) = H`.
4. `reparam (reverse H) (DS028.atTime 0) = reparam H (DS028.atTime 1)`, and the opposite endpoint.
5. `LashofFormalSpatialGerms.restrict hXK (reverse H) = reverse (LashofFormalSpatialGerms.restrict hXK H)`.
6. Parameter naturality for `q : C(P', P)`, using the actual map `(p,t) ↦ (q p,t)`: reversing and this parameter pullback commute.

No CompactSpace P, no closedness X, no representative choices or additional path axioms. Consumer: actual formal relative paths at a common endpoint, preserving the same spatial trace under time reversal. This is elementary supporting work, not a new S2 or whole-theorem milestone.

## Read only first

- this packet;
- the fixed `DS-028-formal-path-concat/TimeMaps.lean`;
- Codex `research/git_codex/formal_spatial_germs/FormalReparam.lean` (reparam_id, reparam_comp, restrict_reparam).

Use the existing official 4.35 environment; new objects under the new task only. No library re-audit. One ordinary bounded response turn, at most four new compile attempts, then commit source/evidence and a second handoff naming the proof SHA or exact remaining type error. Preserve configured Goal limit and existing background jobs; collect same-task writers first. No new duplicate worker or model/account/permission change.
