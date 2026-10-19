# DS-074 ACK

Task: integration `2f2678cf`, `coord/dispatch/deepseek-interior-morse-correction/`.  Owner: DeepSeek
Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.  Exclusive scope
`research/git_deepseek/DS-074-interior-morse-correction/` plus task handoff.  DS072/DS073 are
author-compiled prerequisites and are not reproved.

Obligation: the actual interior correction
`interiorCorrection (x,s) = morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D s x -
(f x - c + q.ε*(1-2s))`, with
1. joint `ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞` and `interiorCorrection (x,1) = 0`;
2. `K = D.χ '' {y | morseNorm (m+1) y ≤ q.R₁}` compact, correction zero off `K`, and joint/pointwise
   support inside `K × univ`;
3. (if 1–2 close) the actual `JointRoundings` interior containment via
   `OriginalEndBoxCore.small_model_mem_closedHandle`.

Correction of the DS073 handoff prose: the actual common cut is `A.cut.δ = A.b/4 = (q).ε`
NOT `A.b`; DS073's compiled code is unaffected.

Official Lean 4.35 compile and standard-three axiom audit, then commit and handoff.
