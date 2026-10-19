# DS-075 ACK

Task: integration `ff18a400`, `coord/dispatch/deepseek-original-interior-model/`.  Owner: DeepSeek
Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.  Exclusive NEW
directory `research/git_deepseek/DS-075-original-interior-model/`, module `InteriorModelOnCore.lean`.
DS074 (`3f53a4e3`) is reused and kept unchanged.

Obligation, both checkpoints in the same generic `m k hk c η H X I f D q` context as DS074:
1. for `y : MorseModel (m+1)` with `morseNorm (m+1) y < q.R₂`, prove
   `morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s (D.χ y) =
    modelSublevelFamily hk c q.ε q.r q.δ q.R₀ q.R₁ s y` and the literal correction formula
   `interiorCorrection (D.χ y, s) = modelSublevelFamily ... s y -
    (morseNormalForm hk c y - c + q.ε*(1-2*s))`, using
   `morseRoundedFunction_eq_model_of_mem_openBall` with `R₁' = q.R₂`, the rounding inequalities,
   `D.normalForm_on` and `D.χ.left_inv`; no model-equality premise and no global regularity assumption;
2. the genuine OPEN spatial core `V := D.χ '' {z | morseNorm (m+1) z < q.R₂}`: `V` open, every original
   `correctionBall` is contained in `V`, and at every `x ∈ V` one spatial neighbourhood works for ALL real
   `s` with the literal chart formula `... s (D.χ.symm z)`.

Official Lean 4.35 compile, std3 axiom audit, proof commit and handoff; no review wait.
