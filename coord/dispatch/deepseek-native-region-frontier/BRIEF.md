# DS078 — actual native closed-region interior and frontier

Owner DeepSeek, existing Desktop worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`. DS077 `7fc76e2a586b1c3d0fb4feecfe1ef96a990efe9d` is complete and reusable, not waiting for ordinary review. New exclusive scope `research/git_deepseek/DS-078-native-region-frontier/`, module `NativeRegionFrontier.lean`; no edits to previous proofs or Codex files.

Consumer: finite closed-region pasting of the actual local pair homeomorphisms into the same W. Codex owns generic closed-set pair pasting and local pair maps. We need to know the genuine frontier of the original physical chart region is on the energy seam, so the already-proved outer-fixed formula really fixes it. This is not a product/flow/DET theorem.

## Exact targets (same original F,A and only T2Space P)

Import `NativePhysicalEndCharts` (Codex proof `88eaeab3869935ddcf3166116580014b0e80960c`, actual file `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_bounded_end_pair/NativePhysicalEndCharts.lean`). Use the same variable header and names from its namespace `Poincare4D.ActualBoundedEndPair`.

```lean
nativeBottomPoint_mem_interior_range (A) (p) (z : endRegion 4 (A.qB p).R₂)
  (hz : morseNorm 4 z.val.1 ^ 2 + 2*z.val.2 < (A.qB p).R₂^2) :
  nativeBottomPoint A p z ∈ interior (range (nativeBottomPoint A p))

nativeTopPoint_mem_interior_range (A) (p) (z : endRegion 4 (A.qT p).R₂)
  (hz : morseNorm 4 z.val.1 ^ 2 + 2*z.val.2 < (A.qT p).R₂^2) :
  nativeTopPoint A p z ∈ interior (range (nativeTopPoint A p))

nativeBottom_frontier_energy (A) (p) (z : endRegion 4 (A.qB p).R₂)
  (hz : nativeBottomPoint A p z ∈ frontier (range (nativeBottomPoint A p))) :
  morseNorm 4 z.val.1 ^ 2 + 2*z.val.2 = (A.qB p).R₂^2

nativeTop_frontier_energy -- the same statement with qT/nativeTopPoint
```

Prove CP1 bottom/top interior, then CP2 both frontier equalities and `IsClosed (range(nativeBottom/TopPoint A p))` if useful. Continue immediately after each author compile; no routine review wait.

## Concrete route and pitfalls

The original region is **energy-shaped**, NOT a rectangular cylinder:
`endRegion 4 R = {z : MorseModel 4 × ℝ | 0 ≤ z.2 ∧ morseNorm 4 z.1 ^ 2 + 2*z.2 ≤ R^2}`.
At t=0 it has relative interior in native W; do NOT assume the entire closed-region map is open or invoke invariance of domain. Native W already has boundary topology. Use the actual Morse chart χ (open target, continuous inverse on target), original physical height `w.val.2 : unitInterval`, and open strict energy inequality. The preimage of chart.target and strict energy gives an OPEN neighborhood in W contained in the actual range. χ.right_inv supplies the original basepoint; height ≥0 is automatic. Top: use the original χ into U, with its open embedding into P, and normal coordinate `1-height`.

Reuse `bottomRegion_source/topRegion_source`, `bottomRegion_bounds/topRegion_bounds`, `continuous_nativeBottom/TopPoint`, `isEmbedding_nativeBottom/TopPoint`. The last are compact-domain→T2 embeddings; the same compact argument gives closed range. Frontier points are not interior, so combine CP1 with original energy ≤ to obtain equality. Retain indices k=0,4; do not add a positive-height premise.

## Reading/build bounds

Small allowlist: named NativePhysicalEndCharts, ActualJointEndPairs for endRegion if needed; only compiler-referenced Mathlib open partial homeomorphism/topology APIs. No whole repository census. Start from Codex scope `environment.json` and prepend your own objects; its `compile.py` uses the key `tool` or inspect as needed (do not assume `lean`). Actual compiler path is official Lean4.35.0 in the historical project toolchains. No dependency cache rebuilding.

Write ACK with current HEAD and target, compile the actual new file, print axioms for all four terminal theorems, freeze successful receipt/source hash and proof commit, handoff commit. No sorry/admit/new math axioms; preserve failed drafts/logs. No account/model/permission/goal-limit changes, new overlapping CLI worker or public push. If stalled on one concrete neighborhood type, give exact error and attempted statement rather than status-only reports. Original Poincare theorem remains incomplete.
