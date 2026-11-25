#!/bin/zsh
# The lead's gates for both submissions of task E, one after the other (one Lean process at a time).
SP=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad
V='∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)'
echo "===== E-N"
$SP/gate_E.sh /Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_r18_h2_b1_n AcceptR18H2B1ReducedN $SP/prelude_E.lean "a d"
echo "===== E-C"
$SP/gate_E.sh /Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_h2_b1_c AcceptR18H2B1ReducedC $SP/prelude_E.lean "a d" \
  --expect Poincare4D.H2N.yplus_pi1Data_iff_chamber "${V} (i : ℕ), Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔ Pi1Data (yChamber O i)" \
  --expect Poincare4D.H2N.qplus_pi1Data_iff_chamber "${V} (i : ℕ), Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔ Pi1Data (qChamber O i)"
