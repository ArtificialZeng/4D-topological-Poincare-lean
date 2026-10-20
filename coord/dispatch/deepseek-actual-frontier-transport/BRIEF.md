# DS120: transport the proved finite frontier to the literal ambient frontier

DS119 actually proved all4 in /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-119-original-retained-frontier-finite/source/OriginalRetainedFrontierFinite.lean, committed b0113d7cc0b3a271f4c8082f2591d75f1d5edfd8. Do not redo it. Root exact filled piece/frontier is compiled6b4f449d87d18d303cc5ee73858bdd59eb0751b2 and bounded peer PASS.

Exclusive new scope research/git_deepseek/DS-120-actual-frontier-transport/ in deepseek-4. One module OriginalActualFrontierFinite.lean + Audit. Namespace Poincare4D.OriginalActualFrontierFinite. Same original P/U/R/n native telescope as DS119; no additional chart, clopen, homeomorphism, compactness or finiteness input. Import OriginalRetainedFrontierFinite and ActualFilledRegularTailIdentity.

F := {q : ActualRegularMiddleLevelBoundary.FullLevel U R.function (R.inputs.level n) // q.val in ActualClosedTailCompactRegion.retainedSet R n}. Z := frontier (retainedSet R n), literal ambient Set in same W. Exact targets:
1. `original_frontier_homeomorph (R)(n) : F homeomorphic Z` with point formula `(original_frontier_homeomorph R n q).val=q.val.val`. The carrier on right is subtype of actual AMBIENT frontier, not another declared model.
2. `original_actual_frontier_compact : CompactSpace Z`.
3. `original_actual_frontier_locallyConnected : LocallyConnectedSpace Z`.
4. `original_actual_frontier_finite_components : Finite (ConnectedComponents Z)`.
No generic finite-components reproof: install target compact and LC and infer_instance. Source-backed consumer is the finite actual frontier for bounded original handle exchanges; this is not pi0 injection/product/DET.

Exact root identity `Poincare4D.ActualFilledRegularTailIdentity.original_retained_frontier_eq_level_inter R n` : frontier(S) = S intersect {x | R.function x=R.inputs.level n}. Use it directly. Homeomorphism toFun sends q to q.val.val, membership via root identity and (q.property,q.val.property). invFun sends z:Z to <<z.val, level equality>, retained membership>, using the two conjuncts of the SAME identity. Both inverse equalities are Subtype.ext/rfl. Continuous maps are literal subtype projection/induced topology, no topological certificate:
`continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _`
`continuous_invFun := by apply Continuous.subtype_mk; exact continuous_subtype_val.subtype_mk _`
If a local alias confuses fun_prop, use these explicit subtype compositions, not repeated congr/rfl retries.

Root has ACTUALLY checked exact Mathlib signatures under DS119 environment:
Homeomorph.compactSpace [CompactSpace X] (h:X homeomorphic Y) : CompactSpace Y.
Homeomorph.locallyConnectedSpace [LocallyConnectedSpace Y] (h:X homeomorphic Y) : LocallyConnectedSpace X.
Thus install DS119 compact F and use e.compactSpace; install DS119 LC F and use e.symm.locallyConnectedSpace. Finally install target both and `infer_instance : Finite (ConnectedComponents Z)`. There is no need for ConnectedComponents.map API (those guessed names do not exist here).

ENV: inherit DS119 environment/environment.json, prepend ONLY own objects and these THREE already-compiled codex object directories:
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_filled_regular_tail_identity/objects
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_strict_sublevel_density_takeover/objects
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/retained_instant_push_density/objects
Retain existing tested complete DG overlay and original R order. Own driver can copy DS118 build.py (expects flat source/environment) or existing DS119 driver (expects source/ and environment/); choose one CONSISTENT layout. First tool create .gitignore (objects/ and !build/ !build/*.log !build/*.json), environment/driver, actual draft and compile. No repository/API inventory, source search beyond the two named suppliers, dependency rebuild, atlas reproof or local-bank modification.

Author proofs can be used immediately at fixed SHA; formal acceptance separate. After final actual successful math immediately first ALL-owned std3/safety Audit and then common full-path READY_FOR_COMMIT.json. Reserve final six steps for metadata; source_files dict includes all recursive own Lean (incl source/ if used), files list strings of exact full repo-relative paths, build is actual successful PRIMARY math source-bound receipt, next_step. Do not claim warnings absent if any. No Git/index/Engine/other-author source or account/security/payment/model change. If ending after math+audit, preserve those receipts; host can administratively recover but do not count research goal complete.
