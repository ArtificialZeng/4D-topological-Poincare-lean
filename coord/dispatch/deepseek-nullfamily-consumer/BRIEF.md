# DS-041 — Compact-carrier null-family consumer

Status: DISPATCHED to the existing DeepSeek Desktop; sole author reservation DS-041-DESKTOP.
Owner: DeepSeek Desktop, agent/deepseek, /Users/zeng/Lean4D-worktrees/deepseek.

## Scope and exact new contribution

Write only research/git_deepseek/DS-041-nullfamily-consumer/{CompactNullFamilyConsumer.lean,environment.json,compile.py,build/**,objects/**} and your task ACK/handoff. Do not modify Claude files, DS040, or other author work. No all-repository audit. No new subagents for this bounded interface.

DS040 has proved finite large-diameter image families on a common compact carrier. Claude has already proved the actual design family and its image are null (f4ed17e7): do not repeat those proofs. The missing reusable API converts DS040 to the existing two-point NullFamily definition and closes the existing LargeFiberValues consumer under ContinuousOn on the carrier. No full-space UniformContinuous assumption should remain in the new terminal.

## Imports and exact targets

Use `import CompactNullImage` and `import Theorem81Assembly`.
Use the EXISTING namespace `Poincare4D.BingShrinking`, definitions `NullFamily`, and `Poincare4D.LargeFiberValues`; do not redefine them.

```lean
variable {X Y Z ι : Type*} [MetricSpace X] [MetricSpace Y]

theorem nullFamily_iff_finite_large_diam_of_compact
    {d : ι → Set X} {K : Set X} (hK : IsCompact K)
    (hdK : ∀ i, d i ⊆ K) :
    NullFamily d ↔ ∀ ε : ℝ, 0 < ε → {i | ε ≤ Metric.diam (d i)}.Finite

theorem NullFamily.image_of_continuousOn_compact
    {d : ι → Set X} (hd : NullFamily d) {K : Set X}
    (hK : IsCompact K) (hdK : ∀ i, d i ⊆ K)
    {f : X → Y} (hf : ContinuousOn f K) :
    NullFamily (fun i => f '' d i)

theorem largeFiberValues_finite_of_nullFamily_of_continuousOn_compact
    {d : ι → Set X} (hd : NullFamily d) {K : Set X}
    (hK : IsCompact K) (hdK : ∀ i, d i ⊆ K)
    {f : X → Y} (hf : ContinuousOn f K) {π : Y → Z}
    (hfib : ∀ i, ∃ y, π ⁻¹' {y} = f '' d i)
    (hnt : ∀ y, (π ⁻¹' {y}).Nontrivial → ∃ i, π ⁻¹' {y} = f '' d i)
    {δ : ℝ} (hδ : 0 < δ) :
    (Poincare4D.LargeFiberValues π δ).Finite
```

Adjust unused variable blocks to avoid linter warnings, but preserve the contracts. Z needs no topology/metric. Index type need not be countable. Empty and singleton members remain allowed.

## Proof boundary and useful API

1. Existing NullFamily is finite members with TWO POINTS at distance ≥ ε; DS040 is finite members with DIAMETER ≥ ε. These threshold sets are not literally equal: a supremum need not be attained. Use ε/2 slack for the direction from diameter to actual witnesses, and boundedness from compact carrier in the other direction.
2. The image theorem must consume `FreedmanCompactNullImage.finite_large_diam_image_of_compact`, rather than recopy its compact-uniform-continuity proof. The image carrier `f '' K` is compact by `hK.image_of_continuousOn hf`.
3. Apply existing `largeFiberValues_finite_of_nullFamily` to the image family with the identity as the intervening map (`uniformContinuous_id`), retaining the original hfib/hnt. Do not assume the desired LargeFiberValues finiteness.

This produces a consumer for arbitrary compactly supported null families in noncompact ambient spaces; it does not construct α₂ or prove Freedman Theorem 8.1.

## Provenance and source correspondence

- DS040 producer: commit 6fb1aca2, actual source path and SHA-256 in dependencies.json.
- Existing definition/consumer: Claude source commit 7efa3630f2dc41b7e4d7b9e4cfa82cf14c7e649a, research/git_claude/shrinking/Theorem81Assembly.lean:46–80.
- Freedman 1982 printed p.427, §8 Step 2, project research/sources/freedman1982.txt:2924–2934. The formal result proves the COMPACT-CARRIER case; it makes no claim that properness alone preserves global nullity in arbitrary noncompact metric spaces.
- Not duplicate: f4ed17e7 proves `DesignTree.threadDisk_image_null` for one actual family by direct argument; this task exposes generic API and consumes DS040.

## Working environment — already import-tested

Copy only this packet's environment.json and compile.py into your new scope. No dependency rebuild or toolchain download. The inherited banks are READ ONLY; own objects/build are in the new DS041 scope. Both imports and producer/consumer axioms passed official Lean 4.35.0; see import-check-02.json/log. Import check 01 had one wrong namespace in a #check, corrected in 02; no dependency failure.

After writing the proof, run:

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-041-nullfamily-consumer/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-041-nullfamily-consumer/CompactNullFamilyConsumer.lean CompactNullFamilyConsumer
```

Put #print axioms for all three terminals in the same author file or one small audit file using the same environment. Only propext/Classical.choice/Quot.sound are accepted; no sorry/admit/sorryAx/custom unproved axioms.

## Completion and bounded execution

ACK and implement immediately after root dispatch. First actual source or compile within ten minutes. At most twelve targeted compiles before a precise blocked report; ordinary errors are for author to repair. Do not spend the budget re-reading the project. When compiled, commit only scope and handoff including full SHA, terminal names, exact compile receipt, axiom output and remaining scope. Do not pause for routine independent review before a separately preauthorized successor; do not invent a new overlapping task yourself. No public push, account changes, or GUI authorization requests are required for these files/build/Git operations.

## Queue discipline

DS040 author result6fb1aca2 is received. This task starts immediately, without rechecking old task closures. No repeated no-change status commits, no old-library rebuild, no new overlapping DS011 trumpet work. Preserve any existing DS011 draft and its history. If all assigned work is completed, write one handoff and await a genuinely new dispatch; no token-burning status loop. Root prepares the successor.
