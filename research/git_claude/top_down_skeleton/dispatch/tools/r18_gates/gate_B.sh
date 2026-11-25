#!/bin/zsh
# usage: gate_B.sh <worker scope> <GateName>   -- the lead's gate for task B of round 18 (same arguments for both models)
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
SP=/private/tmp/claude-502/-Users-zeng-Lean4D-worktrees-claude/8d7177f7-d0b0-45ee-ac5f-f61ce3a9d2e1/scratchpad
V='∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (i : ℕ), '
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=2700 python3 tools/mkgate.py "$1" "$2" "$1/environment/environment.json" \
  --prelude-file $SP/prelude_B.lean \
  --expect Poincare4D.H2N.yChamber_collarData_exists "${V}Nonempty (ComponentCollarData (yChamber O i))" \
  --expect Poincare4D.H2N.qChamber_collarData_exists "${V}Nonempty (ComponentCollarData (qChamber O i))" \
  --drop-binders Poincare4D.H2N.a3_on_jointR2:Poincare4D.H2N.a3_on_jointR2_of_chambers:hY,hQ 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not|EXPECT" | cut -c1-1500
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
