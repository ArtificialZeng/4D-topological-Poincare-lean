# DS-002 REPORT — bounded first attempt

Task: `DS-002-PROPER-RAY-GEOMETRY`. Worktree
`/Users/zeng/Lean4D-worktrees/deepseek-2`, branch `agent/deepseek-2`.
Official Lean 4.35.0 (from `coord/LOCAL_ENVIRONMENT.json`).

## Actual source and result

Source: `research/git_deepseek/DS-002-proper-ray-geometry/ProperRayGeometry.lean`
SHA-256: `3404e541d8b999562eeafe038616805837d6e0868de72c963b5c19159f220005`.

Proved (all real proofs, no `sorry`/`admit`/unsafe/partial/custom axioms):

| Declaration | Statement |
|---|---|
| `Freedman4D.exists_joinedIn_convex_compl_finset` | In a real topological vector space of rank `> 1`, for open convex `U`, finite `F`, and `a b ∈ U \ F`, there is a path inside `U` joining `a` to `b` and avoiding `F`. |
| `Freedman4D.exists_path_mem_convex_avoiding_finset` | Same, bundled as `∃ γ : Path a b, (∀ t, γ t ∈ U) ∧ ∀ t, γ t ∉ F`. |
| `Freedman4D.exists_path_mem_ball_avoiding_finset` | Concrete `E4 = EuclideanSpace ℝ (Fin 4)` chart-ball form: `a b` in `Metric.ball c ρ` are joined by a path inside the ball avoiding a finite `F`. |

The proof is a localization of Mathlib's countable-complement path-connectedness
argument (`Set.Countable.isPathConnected_compl_of_one_lt_rank`): choose the
midpoint `c = 2⁻¹ • (a+b)` and a direction `y` independent of `x = 2⁻¹ • (b-a)`;
all but countably many parameters `t` give two straight segments
`[a, c+t•y]` and `[b, c+t•y]` disjoint from the finite forbidden set.  The new
ingredient here is that `t` is also chosen in a small interval so that the
intermediate point stays in the open convex chart set; both segments then stay
in that set by convexity.  This is exactly the chart-local fixed-endpoint
polygonal avoidance step consumed by the proper-ray construction: a ball inside
an original chart contains the finite obstacles, and the inverse chart carries
the path back to the manifold.

## Exact verification evidence

`python3 tools/lean_check.py --task DS-002-PROPER-RAY-GEOMETRY research/git_deepseek/DS-002-proper-ray-geometry/ProperRayGeometry.lean`

- Status: `AUTHOR_KERNEL_PASS_PENDING_PEER`
- Exit code: 0 (author gate).
- Evidence directory:
  `coord/milestones/DS-002-PROPER-RAY-GEOMETRY/20261018T115647Z/`
  (`verification.json`, `ProperRayGeometry.txt`, `AllOwned.lean`, `axioms.txt`,
  `actual-loader.json`).
- Owned declarations audited: 9 (3 public theorems plus generated private
  `_simp` lemmas).  Every one depends only on
  `propext`, `Classical.choice`, `Quot.sound`; no axioms, no `sorryAx`, no
  `unsafe`, no `partial`, no `implemented_by`.
- Compiled from this worktree into isolated `.lake/collaboration` objects using
  the pinned canonical caches read-only.
- Remaining diagnostics: two deprecation warnings for `Set.mem_setOf_eq`
  (proposed replacement `Set.mem_ofPred_eq`) and one unused-variable warning for
  the ball-radius positivity hypothesis (the convexity lemma does not need it).
  None affects soundness; the radius hypothesis is retained deliberately so the
  statement matches the geometric use (nonempty ball).
- Compilation is author-kernel evidence only, not semantic/integration
  acceptance.

## Exact unresolved statement (the full DS-002 obligation, NOT proved here)

This attempt does not close, and does not claim, the full task.  The honest
remaining statement on the ORIGINAL Hausdorff, second-countable, connected,
noncompact topological 4-manifold `M` (original topology and atlas) with
injective locally finite `p : ℕ → M` is:

```lean
∃ r : ℕ → C(Set.Ici (0 : ℝ), M),
  (∀ i, r i ⟨0, le_rfl⟩ = p i) ∧
  (∀ i, IsProperMap (r i)) ∧
  (∀ i, IsClosedEmbedding (r i)) ∧
  (∀ i j, i ≠ j → Disjoint (Set.range (r i)) (Set.range (r j))) ∧
  LocallyFinite (fun i => Set.range (r i)) ∧
  (∀ i, LocallyFlatRay (r i))
```

where `LocallyFlatRay` is the chart-straightening condition of `TARGET.md`
(ambient chart on a neighbourhood of every ray point; image locally the
positive half-line `{y + s • v | s ≥ 0}`; at `t = 0` the image is an endpoint).
Precisely missing, with no extra premise added:

1. **Injectivity / embeddedness of the chosen rays.**  The frozen CX109
   predecessor (`LocallyFiniteProperRays.lean`, proof commit `276bb534`,
   review `ef4d1716`) gives only proper *continuous* rays with locally finite
   whole-image family.  It supplies no `Function.Injective (r i)`, no
   `IsClosedEmbedding (r i)` and no pairwise disjointness.  Replacing its paths
   by the chart-local avoided paths above requires the next omitted statement:
   *given a finite family of already embedded ray pieces in a chart ball and two
   boundary points, there is an injective polygonal path with the same
   endpoints avoiding both the finite obstacle set and its own past, with a
   prescribed tangent half-line at the endpoint.*  The present theorem gives
   avoidance but not injectivity or endpoint tangency.
2. **Local flatness / normal tubes.**  No ambient chart straightening the ray
   image to the half-line model is constructed here, and no normal tube or
   collar is constructed.  In particular pairwise disjointness of whole images
   is not obtained by pasting because the required local flatness/tube data is
   absent.
3. **Global assembly preserving prescribed starts and local finiteness.**  The
   chart-local step is proved, but the choice/stage recursion, the injective
   pasting, and the final proper embedding of each ray are not formalized.

No global smooth/PL atlas, embedded ray, tube chart or desired geometry was
added as a hypothesis.  Frozen caches, other worktrees, DS-001 and shared Lean
files were not modified.  No Git index/history mutation was performed from this
worker; the root coordinator owns the attributed commit and SHA-bound handoff.
