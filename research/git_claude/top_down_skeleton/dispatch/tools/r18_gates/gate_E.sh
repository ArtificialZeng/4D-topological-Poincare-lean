#!/bin/zsh
# usage: gate_E.sh <worker scope> <GateName> <prelude file> <clauses: any of T1 a b c d, space separated, in one argument> [extra mkgate options...]
# The lead's gate for task E of round 18 (H2 row B1 on the layout R2). Same checks for both models: each clause the run
# claims must be a constant of the worker's modules with EXACTLY the type of the brief (elaborated in the context of the
# statements); every constant of the worker's modules safe and on the three standard axioms (shared closure walk).
cd /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch
scope=$1; gate=$2; prelude=$3; clauses=$4; shift 4
V='∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U} (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)'
T='∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I'
ex=()
for c in ${=clauses}; do
  case $c in
    T1) ex+=(--expect Poincare4D.H2N.b1_on_jointR2 "${V}, ${T}") ;;
    a)  ex+=(--expect Poincare4D.H2N.faceMaps_on_jointR2 "${V} (i : ℕ), Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))") ;;
    b)  ex+=(--expect Poincare4D.H2N.yplus_pi1Data_on_jointR2 "${V} (i : ℕ), Pi1Data ((jointLayoutR2 O B X).Yplus i)") ;;
    c)  ex+=(--expect Poincare4D.H2N.qplus_pi1Data_on_jointR2 "${V} (i : ℕ), Pi1Data ((jointLayoutR2 O B X).Qplus i)") ;;
    d)  ex+=(--expect Poincare4D.H2N.b1_on_jointR2_of "${V} (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))) (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i)) (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)), ${T}") ;;
  esac
done
date -u +"start %FT%TZ"
LEAD_GATE_MAX_SECONDS=5400 python3 tools/mkgate.py "$scope" "$gate" "$scope/environment/environment.json" \
  --prelude-file "$prelude" "${ex[@]}" "$@" 2>&1 \
  | grep -E "ACCEPT|_OK|_PASS|exit_code|error|FAILED|_FAIL|Nonstandard|UNKNOWN|Unsafe|Missing|WORKER_MODULES|WATCHDOG|does not|EXPECT|RECHECK" | cut -c1-1500
echo "rc=${pipestatus[1]}"; date -u +"end %FT%TZ"
