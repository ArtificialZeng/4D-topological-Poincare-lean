# DS075 — literal original interior model on the actual smooth chart core

Owner DeepSeek, existing `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`. DS074 `3f53a4e3` is complete and immediately reusable; do not redo it. Exclusive NEW directory `research/git_deepseek/DS-075-original-interior-model/`, module `InteriorModelOnCore.lean`. Keep DS074 unchanged. Root owns `actual_three_stratum_joint_patch`; another Codex engineer owns native bottom/top regularity. No overlapping source edits.

Consumer: the original five-dimensional W finite simultaneous rounding. Its interior local correction must match the actual model on an OPEN neighborhood, so the global patch may transport the model noncriticality at a moving level. This task does not assert that noncriticality or full HC/DET/product.

Use the same generic `m k hk c η H X I f D q` context as DS074 (`m+1` dimension, Type0 as in the reference). For `y : MorseModel (m+1)` with `hy : morseNorm (m+1) y < q.R₂`, prove from the original chart data:

```lean
theorem original_family_on_core (s : ℝ) :
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s (D.χ y) =
    modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y

theorem original_correction_on_core (s : ℝ) :
  ActualInteriorMorseCorrection.interiorCorrection (D:=D) (q:=q) (D.χ y,s) =
    modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y -
      (morseNormalForm hk c y-c+q.ε*(1-2*s))
```

No model-equality premise is allowed. Use `morseRoundedFunction_eq_model_of_mem_openBall` with R₁′=q.R₂, q inequalities, the literal `D.normalForm_on`, and `D.χ.left_inv`. Locate their exact existing argument names instead of weakening the result. At no point assume another global regularity or uniqueness of the critical point; actual same-value fibers can have several critical points. Empty/extreme indices must work.

Second checkpoint: define the genuine OPEN spatial core
`V := D.χ '' {z | morseNorm (m+1) z < q.R₂}`. Prove V open, every original correctionBall is contained in V, and at every x∈V one spatial neighborhood works for ALL real s for the literal chart formula using `D.χ.symm x`. In particular expose:

```lean
∀ᶠ z in 𝓝 x, ∀ s : ℝ,
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s z =
    modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s (D.χ.symm z)
```

Do not redo the generic finite sum locality lemma. This is the actual interior chart-model producer, with the full unbounded parameter and original map, not an assumed equality.

Only read your DS074 source/environment, canonical `ManifoldHandle.lean` named function/model lemmas and compiler-required APIs. Existing source is at `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ManifoldHandle.lean`, around 17500–17840. Reuse DS074's environment, prepend your new objects and DS074 objects. Official435 actual new-source compile, queried std3, exact proof commit then handoff. A successful first checkpoint immediately authorizes the second without ordinary review wait. No new account/model/permissions/public push. ACK and actual compilation, not READY-only.
