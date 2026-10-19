# DS037 — boundary simplex parameters, one small geometric producer

Fresh isolated task, independent of the old long Desktop session. Do not read that history. Codex completed DS036 at96aaebe6; NEVER redo its horn/cylinder proof. Your worktree is /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4, current base60a682aa3a8d5673a0bd23ef1395be27a99a91bf. Write ONLY research/git_deepseek/DS-037-boundary-parameters/, main BoundaryParameters.lean, namespace DS037. No other task/worker in this scope.

Exact task: map each simplex of the ABSTRACT simplicial boundary to the existing GEOMETRIC boundary using its original affine coordinate map, then prove naturality. This supplies the next actual producer for a regular-germ boundary cylinder. Only three/four small declarations, not the whole cylinder or Poincare.

Use imports RegularGermSSet, RegularBoundaryPasting, Mathlib.AlgebraicTopology.SimplicialSet.Boundary. Open CategoryTheory Opposite and scoped Simplicial. Existing definitions:
- LashofRegularGermSSet.Parameter n = coordinateSet ℝ (Fin (n.len+1)); parameterMap f is existing continuous coordinateMap f.toOrderHom.
- LashofRegularBoundaryPasting.Boundary m = {z : Simplex m | ∃ j, z.val j=0}; Simplex m is the coordinate(m+1)-simplex. boundaryInclusion m is existing continuous inclusion.

First prove, with ANY m:ℕ, n:SimplexCategory, θ:(SSet.boundary.{u} (m+1)).obj (op n), x:Parameter n:

    parameterMap (SSet.stdSimplex.objEquiv θ.val) x ∈
      LashofRegularBoundaryPasting.Boundary m

No assumed membership/zero coordinate. θ.property gives a missing vertex j. Use Mathlib `SSet.mem_boundary_iff_notMem_range`, then coordinateMap/`FunOnFinite.linearMap_apply_apply`: the j-th barycentric output sums over an empty fibre and is zero. Existing finite coordinate arithmetic, no full topology theorem needed. If Universe u becomes incidental, retain arbitrary u where possible; do not weaken original space assumptions (only standard simplex data involved).

Define the ACTUAL `boundaryParameter θ : C(Parameter n, Boundary m)` by subtype_mk of that map and proved membership; use parameterMap.continuous. Prove:
1. `(boundaryInclusion m).comp (boundaryParameter θ) = parameterMap (SSet.stdSimplex.objEquiv θ.val)` (literal projection; likely rfl).
2. For a:n'⟶n, `boundaryParameter ((SSet.boundary (m+1)).toSSet.map a.op θ) = (boundaryParameter θ).comp (parameterMap a)` using subtype ext and parameterMap_comp. No abstract naturality axiom or chosen replacement maps.

Read only:
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/germ_simplicial/RegularGermSSet.lean
/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_disk_boundary/RegularBoundaryPasting.lean (initial Boundary/inclusion definitions)
Pinned Mathlib /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/.lake/packages/mathlib/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean near mem_boundary_iff_notMem_range; exact coordinateMap/linearMap source if needed. No repo census, histories, audits or unrelated helper copies. The former DS036 call spent most budget reading; this call should reach the first actual Lean proof attempt promptly.

The complete task's compilation command is:
python3 /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-037-boundary-parameters/compile.py /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-037-boundary-parameters/BoundaryParameters.lean BoundaryParameters
Own environment.json already pins official435 and read-only verified dependency objects. Do not rebuild dependency banks. Add #print axioms for membership, actual definition, and both equations. Zero sorry/admit/custom axiom for success. Persist exact diagnostics and final source hash via compile.py. No imported sorry probe. No need independent review before subsequent development.

Bounds600seconds,30 model steps,40000 output tokens,12 new Lean compiles. No subagents, GUI, account/model/payment changes, goal changes or retries. Git common metadata may be outside sandbox: do not broaden permissions; host will commit after exit. Write HANDOFF.md with actual remaining goal if any, and READY_FOR_COMMIT.json listing intended text/source/receipt files excluding objects/cache. Do not describe a plan or sorry skeleton as a proved result. No full S2/cylinder/smoothing/Poincare claim.
