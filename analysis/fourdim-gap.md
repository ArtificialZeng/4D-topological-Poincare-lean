# Four-dimensional gap audit

Audited repository: `differential-geometry`, commit
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`.
This is a source-level mathematical audit, not a completed kernel audit of the
repository's complete dependency closure. No repository files were modified.

## Exact requested theorem

The official problem page
<https://lean-lang.org/eval/problems/poincare_4d_topological/>
asks for the standard Mathlib statement

```lean
theorem poincare_4d_topological
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

The page identifies this as Freedman's topological theorem and explicitly says
that the Casson-handle/Freedman infrastructure is absent from Mathlib. This is
different from the open smooth four-dimensional Poincaré conjecture.

## Existing high-dimensional theorem

`DifferentialGeometry/Topology/HighDimensional/PoincareHighDim.lean:10`
declares `DifferentialGeometry.Topology.poincare_high_dim_topological`. Its
conclusion is an actual standard `Homeomorph` (`≃ₜ`), not a custom predicate or a
structure whose fields merely contain the desired conclusion. Its assumptions,
however, include `h5 : 5 ≤ n`; specialization to `n = 4` cannot satisfy this
assumption.

The restriction is essential to this implementation, not just an overly strong
public signature. In
`DifferentialGeometry/Topology/Engulfing/ConnellFromNewman.lean:46–51`, the proof
needs every face of a complementary barycentric complex to have cardinality at
most `n - 3 + 1`. The available theorem
`vertexRestriction_dual_face_card_le` in
`DifferentialGeometry/Topology/SimplicialComplex/Weights/DualSkeleton.lean:94`
only gives the upper bound `n - (n - 3)`. For `n ≥ 3` the latter is 3. The proof
therefore needs `3 ≤ n - 2`, which is exactly the high-dimensional restriction
`5 ≤ n`. At `n = 4`, this attempted final inequality is `3 ≤ 2`.

Equivalently, the implementation engulfs subcomplexes of dimension at most
`n - 3`. In dimension four this allows one-dimensional complexes; the
complementary complex can be two-dimensional. Existing codimension-three
engulfing cannot engulf that complementary two-dimensional complex. Merely
weakening `5 ≤ n`, changing `n - 3`, or calling the same Newman theorem does not
fill this gap.

The unrestricted-looking theorem `Engulfing.relative_newman_at` also does not
remove this obstruction: the underlying `NewmanProblem` carries the explicit
codimension hypothesis `p + 3 ≤ n`, while the cell-engulfing consumer requires
the same inequality.

## Cobordism route

`DifferentialGeometry/Topology/Cobordism/HCobordism.lean:14–22` proves
`hcobordism_strip` with the explicit assumption `6 ≤ n`, where `n` is the
dimension of the ambient cobordism. Its middle-handle elimination also receives
that same assumption at line 62. It does not prove a five-dimensional
topological h-cobordism theorem applicable to four-dimensional boundaries.

`DifferentialGeometry/Topology/Cobordism/Filling/AcyclicFilling.lean:16` needs
dimension at least six. Its rounded-product consumer
`DifferentialGeometry/Topology/Cobordism/Filling/RoundedFilling.lean:16` still
needs original dimension at least five because it applies that result in
dimension `n + 1`. Thus the explicit five-dimensional theorem
`smooth_poincare_five` in
`DifferentialGeometry/Topology/HighDimensional/RoundedProduct.lean` does not
descend to the requested four-dimensional theorem.

Furthermore, these smooth cobordism branches take a smooth-manifold instance;
the benchmark only supplies a topological charted-space instance. A missing
smooth structure cannot be silently inferred in dimension four.

## Reusable endpoints and missing input

The following are genuine candidate reusable ingredients, subject to a separate
kernel/dependency audit:

* `compactSpace_of_homotopyEquiv_sphere`, in
  `Topology/Homology/Spheres/HomotopySphereCompactness.lean:9`, derives compactness
  from the manifold/homotopy-sphere assumptions in arbitrary dimension.
* `metrizableSpace_of_compact_charted`, in
  `Topology/Manifold/CompatibleMetric.lean:10`, provides a compatible metrizable
  structure once compactness is available.
* `nonempty_homeomorph_sphere_of_two_open_cells`, in
  `Topology/Sphere/TwoOpenCells.lean:11`, has the correct standard same-dimension
  homeomorphism conclusion and only requires `1 ≤ n`; hence its endpoint applies
  in dimension four if the two open cells and their covering property have
  already been constructed.
* `twisted_sphere_homeomorph`, in
  `Topology/HighDimensional/TwistedSphere.lean`, also concludes a standard
  homeomorphism from two embedded closed balls with the necessary boundary
  intersection and covering data. It does not construct those balls from a
  homotopy equivalence.

No module formalizing Freedman's theorem, Casson handles, kinky handles, handle
towers, or the four-dimensional disk-embedding theorem was found in the Lean
sources. Filename and content searches for Freedman/Casson/four-dimensional and
related terminology did not uncover an alternate four-dimensional route.
Occasional uses of the phrase "disk embedding" concern other geometric
constructions and are not Freedman's disk-embedding theorem.

The substantive missing input is a four-dimensional construction proving, from
the benchmark hypotheses, enough topology to produce a standard sphere: for
example a suitable Euclidean puncture, a two-open-cell covering, or a Casson
handle/disk-embedding/surgery route with all required hypotheses verified.
Supplying any such assertion as a new axiom, as a typeclass field, or as an
extra theorem assumption would yield only a conditional result, not the
benchmark solution.

## Independent audit of the conditional puncture file

`partial/PuncturedSphere.lean` proves only the following mathematical fact:

> If `M` is compact Hausdorff and `M \ {p}` is homeomorphic to Euclidean
> four-space, then `M` is homeomorphic to the standard four-sphere.

Its proof has the expected valid structure. It embeds Euclidean four-space in
`M` via the inverse puncture homeomorphism, verifies that its range is exactly
the complement of `p`, identifies `M` with its one-point compactification, and
then uses Mathlib's standard homeomorphism from that compactification to the
sphere. All these hypotheses are explicit. No charted-space, homotopy
equivalence, smoothness, or Freedman theorem is covertly assumed. Compactness
and the puncture homeomorphism are strong **additional inputs**, not outputs
constructed from the benchmark hypothesis.

The statement is mathematically correct as a conditional endpoint. In
particular, it does not exploit the unjustified implication that homotopy
equivalence preserves compactness for arbitrary spaces; compactness is directly
assumed. The noncompactness of Euclidean four-space rules out the isolated-added-
point pathology in the one-point compactification identification.

The file's leading comment accurately says it does not prove
`poincare_4d_topological`. It must not be submitted or advertised as a complete
solution. Its claimed version/build check is to be supported by the independent
frozen-benchmark kernel run; this source-level audit does not itself attest to
that run.

## Verdict

The inspected repository contains useful high-dimensional and compactification
ingredients, but no direct, dimension-valid derivation of the four-dimensional
benchmark statement. The requested complete Lean solution and a valid full
submission are **not achieved** by specializing the present five-dimensional
code or by the conditional puncture lemma.
