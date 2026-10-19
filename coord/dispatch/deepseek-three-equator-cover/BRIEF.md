# DS-050 — original three-equator second-coordinate closed cover

Owner: existing DeepSeek Desktop on `agent/deepseek`. Status: prepared contract;
root registers/dispatches it. No new worker or worktree is required.
Exclusive proof scope:
`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-050-three-equator-cover/`.
Use module `ThreeEquatorCover.lean`, namespace `DS050ThreeEquatorCover`.
Formal handoff may be added as `coord/handoffs/DS-050*` on the DeepSeek branch.

## Exact original objects and prerequisites

Import **`ThreeEquatorTargets`** and **`HigherHalfCover`**. Do not redeclare,
transport, rename the underlying sets, or change their ambient topology.
The actual original definitions are at:

- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_higher_equator_comparison/ThreeEquatorTargets.lean`
  (definition commit `b3f85bfa281d9ef248bfdab90b994bf3bf2abb90`).
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/higher_handle_descent/Targets.lean`
  defines the original `LashofHigherHandleTargets.threeEquator`.
- `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-049-higher-half-cover/HigherHalfCover.lean`
  at proof `51a613e7534bf453df6b5fcec3459bb4bf9e8ce3` already proves
  `DS049HigherHalfCover.isClosed_threeEquator` and
  `DS049HigherHalfCover.isCompact_threeEquator`; **reuse them**.

With `open Set LashofHigherHandleTargets LashofOriginalHigherEquatorComparison`,
the existing definitions are literally:

```lean
-- All three are Set LashofThreeHandleGeometry.Space.
threeSecondNegative = {x | x ∈ threeEquator ∧ x.1 1 ≤ 0}
threeSecondPositive = {x | x ∈ threeEquator ∧ 0 ≤ x.1 1}
threeSubEquator = {x | x ∈ threeEquator ∧ x.1 1 = 0}
```

The first coordinate `x.1 0` is already zero on `threeEquator`. This task
splits that **same** equator at coordinate `1 : Fin 3`; it does not repeat
DS049's split of the entire attaching set at coordinate zero.

## Required terminals (twelve)

Use exactly these names and propositions within `DS050ThreeEquatorCover`:

| Name | Exact Lean proposition |
|---|---|
| `isClosed_threeSecondNegative` | `IsClosed threeSecondNegative` |
| `isClosed_threeSecondPositive` | `IsClosed threeSecondPositive` |
| `isClosed_threeSubEquator` | `IsClosed threeSubEquator` |
| `isCompact_threeSecondNegative` | `IsCompact threeSecondNegative` |
| `isCompact_threeSecondPositive` | `IsCompact threeSecondPositive` |
| `isCompact_threeSubEquator` | `IsCompact threeSubEquator` |
| `threeSecondNegative_union` | `threeSecondNegative ∪ threeSecondPositive = threeEquator` |
| `threeSecondNegative_inter` | `threeSecondNegative ∩ threeSecondPositive = threeSubEquator` |
| `threeSubEquator_subset_negative` | `threeSubEquator ⊆ threeSecondNegative` |
| `threeSubEquator_subset_positive` | `threeSubEquator ⊆ threeSecondPositive` |
| `threeSecondNegative_subset_equator` | `threeSecondNegative ⊆ threeEquator` |
| `threeSecondPositive_subset_equator` | `threeSecondPositive ⊆ threeEquator` |

This is elementary coordinate geometry of the original three-handle attaching
model, used in the recursive closed-hemisphere descent for the Lashof handle
comparison. Closedness uses the existing continuous coordinate projection
`(PiLp.continuous_apply 2 _ (1 : Fin 3)).comp continuous_fst`; compactness uses
the already compact original equator. These APIs and all target types have
been import/type-smoked without proving any task terminal.

## Actual consumer and scope boundary

Codex `boundary_consumer_packet` owns the actual three-equator differential
comparison assembly. Its proofs on the two original second halves and their
subequator need this precise closed-cover geometry. This task supplies the
sets' closedness, compactness, and literal union/intersection equations.

Do **not** implement any gluing/category/chart/differential comparison,
restriction fibration, homotopy equivalence, or pullback-descent theorem.
Those packets already exist or are owned by Codex. In particular do not edit
Codex's `original_higher_equator_comparison` or redo DS049. A bounded read of
`ThreeSecondHalvesDifferential.lean` and `ThreeSubEquatorDifferential.lean`
found no existing copy of these twelve named-cover terminals; it did find
the separate differential and slice results, which remain outside this scope.

## Ready build command

Copy this packet's `environment.json` and `compile.py` into your new scope,
then write `ThreeEquatorCover.lean`. Run:

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-050-three-equator-cover/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-050-three-equator-cover/ThreeEquatorCover.lean ThreeEquatorCover
```

The environment reuses DS049's tested official Lean 4.35 setup and prepends
the existing `ThreeEquatorTargets` object bank. Only your new `objects/` and
`evidence/` are writable build outputs; inherited dependency banks are
read-only. Do not recompile producer modules or search the whole repository.
The packet's `TypeSmoke.lean` and `type-smoke-receipt.json` record the executed
import/target-type smoke test, not proofs of these targets.

## Delivery and continuation

Compile the actual new theorem source, query `#print axioms` for all twelve
terminals, and commit source plus compact evidence on `agent/deepseek`.
Then make a handoff commit recording the proof SHA, exact theorem names,
compiler/axiom results and remaining consumer obligations. Notify root of the
proof SHA for immediate development consumption; do not wait for routine
repeated review and do not create status-only commits. No public push, new
model process, permissions change, or existing-source mutation is in scope.

This proves a concrete geometry input. It does not prove S2, smoothing, DET,
or the original four-dimensional topological Poincare theorem.
