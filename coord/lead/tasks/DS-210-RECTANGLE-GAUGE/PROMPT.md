Execute now in your exclusive scope, retaining the frozen target and existing guards. This is the one registered nonconflicting task; root performs host commit after your real handoff.

# DS-210-RECTANGLE-GAUGE

Owner: existing DeepSeek Engine slot deepseek-4 / branch agent/deepseek-4. Exclusive writable scope `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-210-rectangle-gauge/`. This packet prepares the task; it DOES NOT register, claim or launch a model. Root handles the actual bounded dispatch through the existing Engine. No Git, foreign writes, new models/UI, account/provider changes, dependency rebuild or project-wide API census.

## Exact small target

`RectangleGaugeTarget.lean` ACTUALLY compiled with official Lean 4.35.0, receipt `build/RectangleGaugeTarget-001.json`, before any Core. The frozen statement is exactly:

```lean
∀ (τ : ℝ), 0 < τ → τ < 1 →
  (∀ z : Circle, 0 < gauge τ z) ∧
  Continuous (radius τ) ∧
  (∀ (z : Circle) (s : ℝ), 0 ≤ s →
    center τ + (s : ℂ) * (z : ℂ) ∈ rectangle ↔ s * gauge τ z ≤ 1)
```

Namespace `Poincare4D.RectangleRadialExcision`. The unchanged definitions come from the READ-ONLY imported DS209 `RectangleRadialTarget.lean`; do not copy, simplify, replace or shadow them. Here rectangle is `[0,1] × [0,2]`, center is `τ+i/4`, gauge is `max (max (x/(1-τ)) (-x/τ)) (max ((4/7)*y) (-4*y))` for `z=x+iy`, and radius is its reciprocal. No successful homeomorphism, frontier map, positivity, continuity or membership certificate is an input.

Write only `RectangleGaugeCore.lean`, honest `REPORT.md` and `HANDOFF.json`. Core must import RectangleGaugeTarget and prove:

```lean
theorem rectangleGaugeTarget_holds : rectangleGaugeTarget := by
  ...
```

You may put genuine scalar helper lemmas in the same Core. Do NOT add scratch Lean files. The exact fully expanded `RectangleGaugeConsumers.lean` is ALREADY supplied/frozen, as are audit/build/finalize/environment/target/pins/preparation files. Do not edit them. No sorry, admit, new axioms, unsafe, partial, implementedBy or added assumptions.

## Finite elementary proof route — no broad API search

The target build itself checked the exact imported APIs `max_le_iff`, `le_max_left`, `le_max_right`, `div_le_iff₀`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `Continuous.max`, `Continuous.inv₀`, `continuous_subtype_val`, `Complex.continuous_re`, `Complex.continuous_im`, `Circle.coe_ne_zero`; their actual signatures are printed in Target001.log. You need only these, elementary real arithmetic and basic continuity operations.

1. Set x = `(z:ℂ).re`, y = `(z:ℂ).im`, and note `0 < 1-τ`. Each of the four displayed ratios is ≤ gauge, using the two nested max bounds. If gauge ≤ 0, `div_le_iff₀` with positive τ and 1−τ gives x≤0 and −x≤0. The numerical 4/7 and −4 bounds similarly force y=0. `Complex.ext` then gives `(z:ℂ)=0`, contradicting `Circle.coe_ne_zero z`. This proves positivity for all unit directions, including axis directions. Do not assume x or y nonzero separately.

2. Real/imaginary parts of the subtype inclusion are continuous by composition with `continuous_subtype_val`. Divide only by the fixed real constants τ and 1−τ (or rewrite division as multiplication by a constant reciprocal); use basic `.neg`, `.mul` and the two nested `.max` operations. Apply `Continuous.inv₀` with the just-proved everywhere positive gauge. No total-map smoothing or manifold topology is involved.

3. Expand the complex point once: Re is `τ+s*x`, Im is `1/4+s*y`. Rectangle membership is exactly the four inequalities

   `-s*x ≤ τ`, `s*x ≤ 1-τ`, `-s*y ≤ 1/4`, `s*y ≤ 7/4`.

   Handle s=0 separately using 0<τ<1 and the explicit center. For s>0, rewrite `s*gauge≤1` as `gauge≤1/s` with `le_div_iff₀ hs` and commutativity. Expand the two nested maxima using `max_le_iff`. For the horizontal ratios, `div_le_iff₀` with positive τ or 1−τ, followed by `le_div_iff₀ hs`, clears only POSITIVE denominators. For the vertical constants, the same positive-s inequality and numerical real arithmetic give the last two displayed inequalities. Use `ring_nf`/`linarith`/`nlinarith` on these scalar equalities/inequalities as needed. No max-continuity/homeomorphism theorem search, generic convex-body theorem, or C1/Whitney source investigation is needed.

The top distance is 2−1/4 = 7/4, so 4/7 is essential. The bottom distance is 1/4, so −4 is essential. Include s=0; do not weaken it to positive s.

## Compile and exact gate

Use only the already coherent object environment, own objects first, unchanged DS209 object directory next. No dependent source or bank is recompiled.

1. `python3 <scope>/build.py RectangleGaugeCore`
2. `python3 <scope>/build.py RectangleGaugeConsumers`
3. `python3 <scope>/build.py AuditRectangleGauge`
4. Write REPORT.md/HANDOFF.json; then `python3 <scope>/finalize.py`.

The frozen gate checks BOTH main and literal expanded theorem types against the unchanged target; every owned declaration, including private/generated, must have only propext/Classical.choice/Quot.sound transitively and pass axiom/unsafe/partial/implementedBy exclusions. The gate must add zero declarations. Finalize checks source/object/log/snapshot/environment/wrapper hashes, named supplier bytes, frozen files, all expected source modules and the exact markers. It writes FINAL_VERIFICATION.json and READY_FOR_COMMIT.json only after actual success.

Each Lean call has 240 seconds, 5 GiB sampled RSS and finite heartbeats. Use one bounded Engine invocation, as configured by root; do not retry an unchanged killed build. Preserve all failed attempts. The complete dynamic host packet must be ≤64 files; if that limit approaches, stop with an honest partial report, do not delete failures. Objects remain local. The frozen tracked .gitignore is excluded only from dynamic READY because the existing host suffix allowlist rejects that filename.

## True downstream consumer and limits

Root will consume these THREE clauses in the separate DS209 radial-frontier/homeomorphism and positive radial-homotopy continuation. DS209's previous complete task stopped at an ordinary step limit without a new mathematical source/compile; its WIP/logs remain untouched. That is neither proof nor an authentication failure. Do not attempt its full homeomorphism, homotopy, winding equality, C1 whole-patch quotient, native insertion, global Whitney integer correction, Casson standardness or DET here. A successful DS210 proves only the three displayed scalar statements.
