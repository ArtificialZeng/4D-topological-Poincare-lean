# High-dimensional Poincaré source audit

Repository: `qinz1yang/differential-geometry`, local commit
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`.

This is a bounded, read-only source audit. It does **not** certify that the
repository builds or that every mathematical dependency has been independently
refereed. The checkout pins `leanprover/lean4:v4.35.0-rc3` and mathlib
`v4.35.0-rc3` (`lean-toolchain:1`, `lakefile.toml:17–20`). The checkout has no
`.lake` build/dependency directory. No matching Lean kernel build was performed
in this audit. An available older toolchain/cache is not a substitute for that
build.

All paths below are relative to the repository directory
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/differential-geometry`.

## 1. Exact public statement

`DifferentialGeometry/Topology/HighDimensional/PoincareHighDim.lean:10–17`:

```lean
theorem poincare_high_dim_topological {n : ℕ} (h5 : 5 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
```

The intended mathematical statement is the topological generalized Poincaré
theorem for `n ≥ 5`: a Hausdorff topological `n`-manifold without boundary,
homotopy equivalent to the standard unit `n`-sphere in `ℝ^(n+1)`, is homeomorphic
to that sphere. The visible public interface does not assume the desired
homeomorphism, PL structure, smooth structure, or Newman theorem as an extra
argument. It assumes `5 ≤ n` explicitly. `ChartedSpace` is the actual Mathlib
charted-space concept; the sphere and equivalences are standard Lean/Mathlib
objects, rather than a local predicate named “Poincaré.”

Compactness is derived, not an omitted theorem argument:

- `PoincareHighDim.lean:15` invokes
  `compactSpace_of_homotopyEquiv_sphere`.
- `Topology/Homology/Spheres/HomotopySphereCompactness.lean:9–14` splits the
  zero-dimensional and positive-dimensional cases.
- `Topology/Homology/Local/Noncompact.lean:108–116` uses connectedness, vanishing
  top-dimensional singular homology for noncompact manifolds, and nonvanishing
  top homology of the sphere to contradict noncompactness. It is not using the
  false general assertion that arbitrary homotopy equivalence preserves
  compactness.

## 2. Actual proof architecture and internal assumptions

The public theorem calls
`nonempty_homeomorph_sphere_of_uniform_relativeNewman`
(`Topology/HighDimensional/RelativeEngulfing.lean:12–25`) and discharges its
uniform Newman hypothesis with
`Engulfing.relative_newman_at` (`Topology/Engulfing/NewmanTheorem.lean:31–36`).

`relativeNewmanAt` is a substantive internal geometric proposition, not simply
the Poincaré conclusion under a different name:

- `Topology/Engulfing/Newman/Induction/NewmanProblem.lean:82–101` defines its
  problem data: finite simplicial complexes, source/target dimension bounds,
  continuous map, injectivity on a fixed subcomplex, closed obstacle, open set,
  adapted local PL charts, codimension, connectivity, and decomposition.
- At `NewmanProblem.lean:99` its codimension field is `p + 3 ≤ n`.
- At `NewmanProblem.lean:112–114`, `relativeNewmanAt M n p q` universally solves
  these problems with arbitrary positive approximation tolerance.
- `NewmanProblem.lean:13–18` spells out `NewmanConnectivity`: nonempty open set,
  nullhomotopy of ambient sphere maps through dimension `p`, and corresponding
  nullhomotopies inside the open set through dimension `p - 1`.
- `Topology/Engulfing/Newman/Data/NewmanLocalData.lean:94–104` spells out the
  adapted chart: an actual open partial homeomorphism to Euclidean space, affine
  behavior and injectivity on the fixed complex, and a finite obstacle complex
  of dimension at most `p`.
- `Topology/Engulfing/Newman/Data/NewmanGlobalData.lean:14–16` requires these
  charts around every ambient point. This is a real premise of the internal
  Newman problem, rather than an automatic property of arbitrary continuous
  maps.

Crucially, the downstream application constructs the necessary internal data:
`Topology/Engulfing/ProtectedPolyhedron.lean:94–172` derives protected
polyhedron engulfing. It constructs a map in a given open Euclidean cell,
obtains `hasAdaptedPiecewiseLinearCharts_of_chart` at lines 141–142, and builds
the `NewmanProblem` at lines 143–162, filling its codimension, connectivity and
other fields. Thus these internal PL hypotheses should not be presented as
unacknowledged extra assumptions on the top-level manifold merely because they
appear in the Newman API.

The rest of the high-dimensional reduction is visible:

1. `Topology/Engulfing/CellEngulfing.lean:95–111`: engulf a finite polyhedron of
   dimension at most `p` while retaining a compact cell core, assuming
   `p + 3 ≤ n`.
2. `Topology/Engulfing/ConnellFromNewman.lean:14–65`: reduce three compact cell
   cores to two cells using low and dual skeleta.
3. `ConnellFromNewman.lean:67–80`: obtain a cover by two open Euclidean cells
   and invoke the two-open-cell sphere criterion.
4. `Topology/Sphere/TwoOpenCells.lean:11–80`: a compact metric space covered by
   two open embedded copies of `ℝ^n` is homeomorphic to the standard sphere;
   the displayed proof uses collapse maps and cellularity machinery.

This is substantial source content, but listing its architecture is not an
independent proof audit of all of those theorems.

## 3. Decisive obstacle to simply changing `n ≥ 5` to `n = 4`

The dimension restriction is used in the geometric argument, not just attached
to an otherwise dimension-independent public declaration.

`ConnellFromNewman.lean:40–42` chooses the low skeleton of dimension `n - 3`.
Lines 43–51 use the complementary vertex restriction in a barycentric
subdivision. The key generic estimate is
`Topology/SimplicialComplex/Weights/DualSkeleton.lean:94–112`:

```lean
-- In an n-dimensional complex, complementary high part after removing the
-- r-low-centroids has each face of cardinality at most n - r.
s.card ≤ n - r
```

Putting `r = n - 3` gives face cardinality at most `3`, hence dimension at most
`2`. To engulf **both** parts using the same parameter `p = n - 3`, the proof
needs this bound to imply `s.card ≤ n - 3 + 1`; its arithmetic step at
`ConnellFromNewman.lean:48–51` uses `5 ≤ n`, equivalent here to `2 ≤ n - 3`.
The two engulfing calls at lines 52–58 also require `p + 3 ≤ n`.

For `n = 4`, this exact construction has:

- low skeleton dimension `1`;
- complementary high part guaranteed only dimension at most `2`;
- codimension-three engulfing permits only `p ≤ 1`.

Consequently the existing proof cannot engulf the second part by its stated
theorem. Choosing `p = 2` would require `2 + 3 ≤ 4`, which is false. This is the
specific blocked proof step. It does not establish impossibility of every
other four-dimensional proof; it establishes that merely specializing,
relabeling, or weakening the displayed high-dimensional theorem does not
resolve the four-dimensional challenge.

## 4. Bounded checks for proof shortcuts

A recursive lexical scan beginning at `PoincareHighDim.lean` found 236 local
Lean files (39,245 source lines) and 122 external import names, all under
`Mathlib`. In that local import closure the scan found no tokens matching
`sorry`, `admit`, `axiom`, `sorryAx`, `unsafe`, `opaque`, `extern`,
`implemented_by`, `skipKernelTC`, or `ofReduceBool`.

These are lexical observations, not a kernel certification. They neither prove
the whole repository sound nor establish that every definition has its desired
mathematical strength. The inspected relevant definitions above were traced
to avoid equating absence of `sorry` with correctness. A few ordinary
`False.elim` uses exist in the wider engulfing files, e.g. contradictory interval
inequalities in `Prism/PrismColumns.lean:69,74`; their presence alone is not
evidence of an inconsistency. This audit found no demonstrated route to
unconditional `False`, and makes no such allegation.

## Conclusion for the requested task

The repository offers a source-level high-dimensional theorem and reusable
topology infrastructure. It does not supply the four-dimensional theorem by
specialization. A complete solution of the four-dimensional topological
challenge still needs the missing dimension-four mathematics to be formalized
and checked, or a separately verified existing dimension-four formalization.
An explicit additional hypothesis strong enough to imply a sphere
homeomorphism would only give a conditional reduction, not the challenge's
unconditional target.
