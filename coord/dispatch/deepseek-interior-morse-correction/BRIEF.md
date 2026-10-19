# DS074 — original interior Morse correction, actual finite-patch consumer

Owner DeepSeek, existing worktree /Users/zeng/Lean4D-worktrees/deepseek, branch agent/deepseek. Exclusive new mathematics scope `research/git_deepseek/DS-074-interior-morse-correction/` plus its task handoff. No edit to another active source or frozen reference. DS073 bfd06e64 complete; proceed without ordinary review wait.

## Exact target

For generic `m k : ℕ`, `hk:k≤m+1`, `c η:ℝ`, model `I`, function `f:X→ℝ`, actual `D:MorseChart (m+1) k hk c I f` and `q:RoundingData D η`, define

```lean
def interiorCorrection (z : X×ℝ) : ℝ :=
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D z.2 z.1 -
    (f z.1-c+q.ε*(1-2*z.2))
```

Check the fully qualified existing definitions, preserving the literal formula. CP1: with the ordinary T2/charted assumptions and `hf:ContMDiff I 𝓘(ℝ,ℝ) ∞ f`, prove the joint function `ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞`; prove every `interiorCorrection (x,1)=0`. **Reuse** existing `contMDiff_morseSublevelIsotopyFamily` from ManifoldHandle.lean:17612, using q.R₂ as its R₁′ and existing q inequalities. No boundaryless assumption is needed by that theorem; do not introduce one for the actual capped W.

CP2: define original spatial K = `D.χ '' {y | morseNorm (m+1) y ≤ q.R₁}`. Prove K compact, correction zero off K for every real parameter, and joint tsupport ⊆ K×univ / each-s compact support. Reuse the existing outside formula of morseRoundedFunction (f+ε) and its compact chart-ball argument. Prove on the original small chart ball (e.g. morseNorm y < q.R₂) the literal correction equals `modelSublevelFamily ... s y - (morseNormalForm hk c y-c+q.ε*(1-2*s))`. No target comparison, normal-form certificate or compact-support conclusion may be added as an input.

CP3 if CP1/2 close: specialize to SAME actual `A:JointRoundings F c η` interior indices (empty stratum allowed); show each K lies inside the original closedHandle range using `A.sameI`, `A.boundI` and root's `OriginalEndBoxCore.small_model_mem_closedHandle`. This gives disjointness from the original bottom/top boxes and other original interior handles by existing F separation/avoids, without rebuilding global separation. If CP3 requires an exact native-model transfer, state the one formula/lemma needed, retain CP1/2, and hand off rather than introducing a global-smooth or comparison input.

## Existing source allowlist and build

- C=`/Users/zeng/Lean4D-worktrees/codex`.
- Import environment from C/research/git_codex/actual_compact_collar_scale_contract/environment.json; prepending your own objects. CP3 also root OriginalEndBoxCore in C/research/git_codex/actual_end_rounding_finite_patch/objects. Its compile.py is a tiny runner pattern. Do not recompile old dependencies.
- Canonical reference at historical root stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ManifoldHandle.lean. Inspect only the named def/lemma spans and compiler-required APIs; no full-file/full-project census.
- ActualJointRoundingContract: C/research/git_codex/actual_joint_rounding_contract/ActualJointRoundingContract.lean, source18be2aa1. DS0723f298545 already supplies A; DS073bfd06e64 supplies collar scales and is not reproved.
- Root actual box lemma C/research/git_codex/actual_end_rounding_finite_patch/OriginalEndBoxCore.lean. Bottom/top corrections are owned by Codex boundary agent in separate actual_capped_local_correction; do not redo them.

Consumer: root's finite same-critical-level three-stratum joint smoothing on the ORIGINAL capped cobordism. Classical local Morse handle-attachment rounding as formalized in the named reference, used in Freedman §10 handle decomposition. This task does not prove handle cancellation, the proper product or the original Poincare theorem.

Official Lean4.35 source compilation and all-owned/transitive standard-three axiom audit, exact source/build receipt, commit and Git handoff. Preserve failed attempts. No model/account/permissions changes. CP1→CP2→CP3 may continue immediately upon their own actual build. No desired theorem as axiom, no sorry/admit/unsafe/partial. Correct the DS073 ACK prose if mentioned: actual common cut is b/4, not b; its compiled code was unaffected.
