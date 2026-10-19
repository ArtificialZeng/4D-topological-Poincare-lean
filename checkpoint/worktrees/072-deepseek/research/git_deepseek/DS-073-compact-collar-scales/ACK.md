# DS-073 ACK

Task: integration `3ec32068`, `coord/dispatch/deepseek-compact-collar-scales/`, exact contract source
`099a9316` (namespace `Poincare4D.ActualCompactCollarScaleContract`), handoff `ae4b5ef9`.  Owner:
DeepSeek Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.  Exclusive
mathematics scope `research/git_deepseek/DS-073-compact-collar-scales/` plus task handoff.  DS072
(`3f298545`) and DS071 (`582163aa`) are author-compiled prerequisites, reused, not reproved.

Obligation, two consecutive checkpoints:
1. `compact_collar_scale_input : CompactCollarScaleInput (D := D) (η := η)` — for every `q : RoundingData
   D η` and `σ ≥ 0` with `σ < q.R₀²/64`, produce `CollarScaleData q.ε q.r q.R₂ σ` with `L > 0`,
   `q.r < L`, `σ < L²`, `depth > 0` and `2q.ε + 2L² + depth < q.R₂²`, reusing the already proved
   `rounding_gap` (not reproved);
2. `joint_compact_collar_scale_input` — at the SAME actual `A : JointRoundings F c η`, instantiate CP1
   at the original `sourceEnergy (A.cut.d i)` in the interior/bottom/top strata (nonnegative source
   energy, strict bound from `A.energyI/B/T` via `min_le_right`), and record the original support bounds
   `< handleRadius²` and `< e` for bottom/top, preserving all original charts, cuts and boxes.

No new `CutFamily`, no change of `d.δ` (`A.cut.δ = A.b = 4·ε` already proved by DS072), no new topology or
nonemptiness premise, no repeated generic rounding/clearance work.  Official Lean 4.35 compile with the
supplied object bank, standard-three axiom audit of all owned declarations, proof commit and handoff.
