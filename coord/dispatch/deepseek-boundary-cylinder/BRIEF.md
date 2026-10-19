# DS038 — compile first; actual boundary cylinder

This is ONE new downstream obligation, not a continuation of DS036/037. They are already proved by Codex at96aaebe6 /5a5c4b6c. Worktree /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4, base60125633612535d6454323461aa7877f860f9d15. ONLY write research/git_deepseek/DS-038-boundary-cylinder/. A full source template already exists there. Do not change definitions/statements/hypotheses/import assumptions; repair five `skip` proof blocks. You may name binders or add local helper lemmas in this file. Never use sorry/admit/custom axioms.

## FIRST ACTION — run the actual compiler

Your FIRST tool call must execute this exact command, without prior file searches or reads:

python3 /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-038-boundary-cylinder/compile.py /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-038-boundary-cylinder/BoundaryCylinder.lean BoundaryCylinder

The template deliberately has five unsolved proof blocks, so exit1 first is expected. Then read only the template and act on diagnostics. Reach a source edit and second compile before any broad API searching. At most two targeted source reads between compile attempts; never read generic Subfunctor/Functor/ContinuousMap implementations absent an actual compiler error. The prior DS037 exhausted30 steps on reading without a single compile. Avoid that behavior.

## Precise result and fixed consumer

Construct, for the original Germ H on Boundary m × unitInterval and arbitrary original M,Q,K, the actual simplicial cylinder whose value at (θ,τ) is reparam H ((boundaryParameter θ).prodMk (simplexTime τ)). Prove all-map naturality, both literal endpoint identities, and commutation with original spatial restriction. No extra fibration, image membership, naturality, regularity or replacement-family hypothesis. boundaryMap uses the literal original F. This converts the actual geometric homotopy producer e52efb04 to input for the completed relative-cylinder theorem96aaebe6. It alone is NOT strict boundary RLP/S2/smoothing/Poincare.

## APIs supplied (read these excerpts before searching)

- LashofBoundaryParameters.boundaryParameter_natural a θ:
  boundaryParameter (boundary.map a.op θ) = (boundaryParameter θ).comp (parameterMap a).
- LashofRegularGerms.reparam_comp g r s:
  reparam (reparam g r) s = reparam g (r.comp s).
- LashofPointSimplicialContraction.simplexTime_natural a τ:
  simplexTime (Δ1.map a.op τ) = (simplexTime τ).comp (parameterMap a).
- simplexTime_ι₀/ι₁ turn the original endpoint inclusion's second component into ContinuousMap.const _ 0/1.
- LashofLocalStandardFaces.restrict_reparam hXK g r:
  restrict hXK (reparam g r) = reparam (restrict hXK g) r.
- atTime t is the actual continuous x ↦ (x,t).

Suggested proofs: naturality `ext θ` or `ext z` with `change` at original germs; rewrite boundaryParameter_natural and simplexTime_natural and reparam_comp. Product maps agree by ContinuousMap.ext then Prod.ext/rfl. For endpoints use NatTrans.ext then ConcreteCategory.ext_apply/intro θ; rewrite reparam_comp backwards, use `congrArg (reparam H)` and pointwise equality of continuous parameter maps. restriction is the existing restrict_reparam identity. Standard `ext` is normally enough; don't inspect the general NatTrans hierarchy.

Only if a concrete error needs it, read:
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/boundary_parameter_bridge/BoundaryParameters.lean
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/formal_point_comparison/simplicial_contraction/SimplexIntervalTime.lean
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_family_germs/RegularFamilyGerms.lean lines55–78
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/handle_neighborhood_lifting/LocalStandardFaceLifting.lean lines1–22
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_disk_boundary/RegularDiskBoundaryCompression.lean lines1–30

Environment is already prepared with official Lean435 and actual read-only compiled dependencies. DO NOT rebuild dependencies. Source/command/hash/numbered logs are recorded by compile.py. Final five #print axioms must be standard-three only; successful source contains no unresolved skip. Remove the working-template warning only on success.

Bound500s/24model steps/36000output tokens/8compile calls. No subagents, GUI, goal, permissions, accounts or model changes. Host commits your exact scope after exit; do not broaden Git permissions. Write HANDOFF.md and READY_FOR_COMMIT.json listing source/receipts (not objects) on success OR preserve exact diagnostic on failure. No automatic retry. Spend the budget proving the displayed goals, not surveying libraries. Attribution: template/contracts/inherited producers by Codex; actual new proof blocks by DeepSeek if completed.

## Coordinator correction after actual repair
The originally supplied reparam_comp orientation was reversed. The formula above is corrected from the actual source. Generic ext also over-unfolded quotient data: use ConcreteCategory.ext_apply; for natural transformations use NatTrans.ext then funext degree. Completed producer4589f493 supersedes this task; DO NOT redo it. Preserve DeepSeek draft777965f1 credit and diagnostics.
