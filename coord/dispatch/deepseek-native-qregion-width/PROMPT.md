# DS-200-NATIVE-QREGION-WIDTH

Exact bounded numeric task, not a retry of DS199 topology. Own only this directory.

Prove `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionWidthTargets.nativeQRegionWidthTarget_proof : nativeQRegionWidthTarget`. Target contains exactly two literal outputs: nuMax squared formula and strict uB^2+2nuMax^2<3epsilon, for SAME raw C/K and existing G.

Read own target and definitions `GoodCancelConsts.nuMax`, `num`, `NativeGood.hdeltaq` from existing target. No broad library or topology API search. First main write and actual compile within first five tool calls.

Proof: nuMax is sqrt(num^2+tau^2*uB^2+2delta^2); its radicand is nonnegative by squares. Existing Real.sq_sqrt supplies formula. Substitute into G.hdeltaq, then nlinarith/ring obtains strict bound. No new geometric premise, changed constants, desired numeric assumption, sorry/admit/new axiom. Do not reprove compactness, chart continuity, q coefficient/rates or exit. Codex already compiled geometry_of_numeric and is the real consumer.

Build `python3 environment/build.py NativeQRegionWidth` early; preserve errors. On actual main success, `python3 environment/run_audit.py`; write REPORT.md honestly, then `python3 environment/finalize.py`. Root host handles Git/lease; do not mutate shared Engine, author target or audit gate, frozen inputs, model/account/billing/limits, or launch another writer. Existing per-run protections unchanged; original theorem NOT_COMPLETE, human NOT_REVIEWED.

Actual isolated worktree: /Users/zeng/Lean4D-worktrees/deepseek-4
Actual scope: /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-200-native-qregion-width
Actual setup commit: 40cc7aa0cd917828927181c02dacc669eb12baf8
