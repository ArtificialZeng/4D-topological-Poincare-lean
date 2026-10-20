# DS-093/094 — Embedded Whitney-boundary arcs from actual finite intersections

These two bounded DeepSeek tasks fill the first geometric step after the
already compiled finite-transversality producer. They construct only the
embedded boundary arcs of a Whitney circle. They do not construct a Whitney
disk, extend a framing, perform a Whitney move, cancel handles, or prove DET.

## DS-093: an embedded arc in the actual S² source

Owner: DeepSeek, slot `deepseek-4`, branch `agent/deepseek-4`.
Exclusive scope: `research/git_deepseek/DS-093-whitney-boundary-arcs/`.
No source outside this directory may be changed.

In `CellBoundary 3` (the sphere used by the actual Morse sphere maps), prove:

```lean
namespace Poincare4D.WhitneyBoundaryArcs

theorem exists_injective_path_avoiding_finset
    (F : Finset (CellBoundary 3)) (x y : CellBoundary 3)
    (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F) :
    ∃ γ : Path x y, Function.Injective γ ∧
      ∀ t, γ t ∉ (F : Set (CellBoundary 3))
```

The endpoint exclusions are explicit. The output is an embedded path whose
whole image avoids the finite forbidden set. Do not replace injectivity with
`IsPathConnected`, a mere continuous path, or a pre-supplied arc. No smoothing
or ambient extension is part of this task.

Mathematical source: the elementary surface-topology fact that a 2-sphere
minus finitely many points admits an embedded arc between any two remaining
points; this is the source-domain step used in forming Whitney-circle
boundaries from a finite transverse intersection set. A useful proof route is
stereographic projection from a point outside the finite data, followed by a
polygonal arc in the plane avoiding finitely many points. The exact Lean proof
must be supplied; this route is guidance, not an assumption.

## DS-094: the actual two-sphere Whitney-boundary consumer

Owner: DeepSeek, same slot/worktree, only after DS-093 has author-compiled and
the exact dependency pins are recorded. Exclusive scope:
`research/git_deepseek/DS-094-actual-whitney-boundary-consumer/`.

Consume DS-093 and DeepSeek DS-092 (`dc97edbe98c82878e4eb90918ad1611ce33effb6`).
For the same actual `normalSlice O T a` and each original map `f i`, use
DS-092's one common small normal value, actual transversality and finite
parameter-meeting set. From actual injectivity of both sphere maps and any two
distinct actual meeting pairs, construct two injective paths in their source
`CellBoundary 3`s, avoiding every other meeting preimage, such that the two
ambient path images meet exactly at the two corresponding endpoints.

The intended theorem is `exists_actual_parallel_whitney_boundary_arcs`. Its
original-data hypotheses are the same `X`, 4D half-space manifold, `T2Space`,
`O`, `T`, finite family `f`, smoothness and continuous normal frames used by
`exists_small_common_finite_transverse_parallel_slice`, plus actual
`IsClosedEmbedding (f i)` for each original map. Given `hr : 0 < r` and
`hε : 0 < ε`, choose one `a : NormalBall r` with `‖a.val‖ < ε`. Return the
actual transversality and finite-meeting facts from DS-092 and the following
for every `i` and distinct actual intersection pairs `p q`:

```lean
∃ γ : Path p.1 q.1, Function.Injective γ ∧
  ∃ δ : Path p.2 q.2, Function.Injective δ ∧
    (∀ s t, normalSlice O T a (γ s) = f i (δ t) ↔
      ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)))
```

The full theorem must identify the actual intersection set from DS-092, so it
cannot take a caller-supplied finite intersection list, desired paths, or a
Whitney-circle certificate. The source-avoidance clauses may be explicit in
the result if needed to prove the endpoint-only equivalence.

This is the real consumer of DS-093: it turns DS-092's actual finite
transverse intersection data for the same original sphere pair into the
embedded two-arc boundary needed by a later Whitney-disk construction. It does
not select oppositely signed pairs (intersection signs are not yet represented
here), and it proves no disk, framing extension, local flatness, Whitney move,
2/3-handle cancellation, or final theorem.

## Verification and handoff

Use Lean 4.35.0 and the precompiled objects in the read-only
`DS-092-finite-parallel-transversality/environment.json` `LEAN_PATH`; do not
rebuild the project or scan the repository. For each task, compile its exact
main module and an all-owned `#print axioms`/safety audit. Require no `sorry`,
`admit`, `sorryAx`, unsafe/partial escape, or new mathematical axiom; standard
classical/propext/quotient axioms are the only allowed background. Record
source hashes, exact build command, exit code, log hashes and dependency pins
in `READY_FOR_COMMIT.json`. The host queue performs the scoped Git commit.

After DS-093 is author-compiled, proceed to DS-094 immediately; routine review
is not a blocker. After DS-094, return the exact next missing Whitney-disk
obligation rather than declaring the Whitney trick or theorem complete.
