# DS093 guided continuation 001 — reuse the already proved parabolic arc

The first run ended at its 40-tool step limit after 277.7 seconds, exit 130.
There was no provider/auth/quota fault. It left a task scaffold, not a Lean
proof. Preserve it. One old recursive binary/cache search was stopped by
exact PID; the mathematical worker was left intact. Do not repeat that search
or the failed polygonal/simple-path API investigation.

Root has now actually compiled the missing planar API in proof commit
`f3659bb4af398413e2f8069a374fea04ccf7b2a2` on `agent/codex`:

* Source: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/whitney_arc_api_hints/ComplexFiniteArc.lean`
* Precompiled object bank to PREPEND to the existing task `LEAN_PATH`:
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/whitney_arc_api_hints/objects`
* Import: `ComplexFiniteArc`.
* Actual official Lean 4.35.0 success receipts and all twelve declaration
  axiom outputs: same directory `verification.json` and `Audit.compile.log`.
* This explicitly reuses the parabolic arc and bad-parameter proof from
  `research/core_reembedding/FiniteObstacleExitArc.lean`; it is not a new
  geometric discovery. A minimal standalone dependency avoids recompiling
  that source's unrelated disk-normalization chain.

Exact already proved APIs:

```lean
WhitneyArcHints.exists_injective_path_avoiding_finite
  (B : Set ℂ) (hB : B.Finite) {p q : ℂ}
  (hp : p ∉ B) (hq : q ∉ B) (hpq : p ≠ q) :
  ∃ γ : Path p q, Function.Injective γ ∧ ∀ t, γ t ∉ B

WhitneyArcHints.infinite_unitSphere3
  (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
  Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
```

The remaining DS093 task is just the actual stereographic transport; the
original exact sphere theorem is unchanged. No `Path.trans` or manual circle
infinitude is needed.

1. Use the given endpoint `x` with `infinite_unitSphere3` to obtain Infinite
   for `CellBoundary 3`. Choose `pole` outside `F ∪ {x,y}` using finite-set
   `exists_notMem`.
2. Install `Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1)` by simp.
   Let `e := stereographic' 2 pole`. Its source is `{pole}ᶜ`, target `univ`.
3. `e.symm.isOpenEmbedding (by simp [e])` proves that `e.symm` is globally
   continuous and injective on the entire Euclidean plane. Use
   `Complex.orthonormalBasisOneI.repr.toHomeomorph` to identify that plane
   with ℂ. `e.left_inv` and `e.right_inv` give the endpoint and inverse laws.
4. Project the actual finite set F into ℂ. Its image is finite; projected x
   and y are distinct and outside it, by `e.injOn` on its source.
5. Invoke the already compiled complex finite-avoiding injective path.
6. Pull the whole path back by the globally continuous injective inverse.
   Build its endpoints using the actual inverse laws, and prove avoidance
   by projecting a supposed forbidden hit back to the complex path.

Definition path (do not search whole dependency banks):
`stable435/differential-geometry/DifferentialGeometry/Topology/Attachment/Defs.lean:11`.
Stereographic APIs are in Mathlib
`Geometry/Manifold/Instances/Sphere.lean:336–347`;
`OpenPartialHomeomorph.isOpenEmbedding` and
`toHomeomorphSourceTarget` are in
`Topology/OpenPartialHomeomorph/Basic.lean:171–201`.

Write the actual theorem and compiler probe immediately. Restrict searches
to these named `.lean` sources or an exact new compiler error. No whole-tree
inventory, broad cache grep, dependency rebuild or second writer. Produce
the original truthful build/audit manifest. DS094 remains a separate successor
and may start only after DS093's guarded host commit.
