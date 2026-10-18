# Actual ambient half-space charts on the foot away from its closed attaching disk

Two sources are frozen after official Lean 4.35.0 full-source direct checks with empty diagnostics. The final fresh author gate is **PASS**: both fresh full sources have exit 0 with empty diagnostics and zero warnings; all **33** public declarations use only `Classical.choice`, `Quot.sound`, and `propext`; **5,217** actual import-header sources and **5,254** tracked records are hash-stable; forbidden tokens and unresolved imports are empty. Results are in `evidence/verification.json`; independent peer review is separate. No canonical, reference, project configuration, or delivered archive was modified.

## Exact actual terminal

`Poincare4D.FootAwayHalfSpace.exists_foot_away_halfSpace_chart negative b p hp haway` takes:

- arbitrary plumbing sign and foot index;
- the original `p : ActualParentKirbyBridge.Cocore`;
- `hp : CocoreBall.boundaryPredicate p`, the literal product-boundary condition `height=−3` or `height=3` or `norm normal=r`;
- `haway : p ∉ range (tubeCutDisk negative)`, exclusion from the **entire original closed attaching disk**.

It constructs an actual `e : OpenPartialHomeomorph S3 ((ℝ×ℝ)×ℝ)` with the original point `sphereCocore negative b p` in its source and mapped to zero, and proves:

`∀x∈e.source, x∈range(sphereBall negative) ↔ 0≤(e x).1.2`.

The terminal does not take local flatness, a chart at the target, an expected member predicate, or an ambient-standardness premise. The product-boundary condition is transferred to the actual Euclidean sphere by the canonical whole-source `CocoreBall.homeomorph_mem_sphere_iff`.

## Euclidean unit ball: explicit construction

`UnitBallHalfSpace.lean` has 16 public declarations. Its unit north vector is the actual Euclidean vector `CocoreBall.linearCoordinates (1,0)`. Its norm is proved using the canonical Euclidean **sum-of-squares** identity, not the max norm on the coordinate product.

For any `q` on the Euclidean unit sphere, the genuine real-linear isometry `Submodule.reflection` in the orthogonal complement of `q−north` takes `q` to `north`; this follows from the native `Submodule.reflection_sub` theorem with the proved equal norms. The formula also covers `q=north` without a discarded exceptional case.

In the resulting coordinates `x↦(a,t) : ℝ×ℂ`, the explicit whole-ambient homeomorphism is

`(a,t) ↦ ((Re t, sqrt(1−norm(t)^2)−a), Im t)`.

Its inverse reconstructs `t` and sets `a=sqrt(1−norm(t)^2)−h`. Both directions are genuinely continuous on the entire coordinate spaces. The chart restricts the ambient source only by `a>0`. On that source, the proof derives

`0≤sqrt(1−norm(t)^2)−a ↔ a²+norm(t)²≤1`.

In the forward direction, positivity of `a` forces the square-root argument positive; in the reverse direction, the ball inequality proves the argument nonnegative. Consequently no use of `sqrt(x)^2=x` at negative `x` is hidden in the argument. The actual norm identity then yields **whole-source** closed-unit-ball membership iff the chart's designated coordinate is nonnegative. The original sphere point is in the open source and maps to zero. No sphere atlas, desired flattening, or unproved local inversion is used.

## Same actual S3 object and complete exclusion

`FootAwayHalfSpace.lean` has 17 public declarations. The actual ambient open set is the complement of the complete closed tube image intersected with the complement of the entire other foot image. It is open by the actual closed-embedding theorems.

For the original point `sphereCocore negative b p`, absence from the tube is proved using the exact canonical `sphereTube_intersection_sphereCocore`: any coincidence with the tube would be in the actual closed endpoint disk, and injectivity of the same co-core would contradict `haway`. The other foot is excluded by the proved complete disjointness. This works for all product-boundary corners and edges, provided they satisfy the stated closed-disk exclusion.

On this open set, the genuine complete joining-quotient range decomposition from `CutSeamLocalization.mem_range_sphereBall_iff` reduces whole actual ball membership to membership in the current foot. No geometric range decomposition is supplied as a new hypothesis.

The actual `CocoreBallNeighborhood.ambientChart` is an open embedding of the **whole E3** into the same S3; its inverse open partial homeomorphism is used. Its complete `preimage_foot=closedBall 0 1` theorem transfers the current-foot membership exactly to the unit ball. Composing the explicit Euclidean ball chart and restricting by the exclusion open set gives the stated genuine S3 chart. At the original point, `ambientChart_restrict` and `parameterization_homeomorph` prove that the inverse is precisely the same `CocoreBall.homeomorph p`. Thus the point and original attaching disk are retained, rather than replaced by a newly normalized object.

## Reproduce the author gate

```sh
python3 research/foot_away_halfspace/verify.py
```

The gate clears stale own objects, recompiles both complete sources in order into a fresh `objects/` directory, independently scans every public declaration, and queries all transitive axioms. The real recursive import-header source closure and configuration/provenance records are hashed before and after. Source-freeze hashes, exact commands, environment, logs, all-public queries, and generated object hashes are retained in this directory. The only noncanonical import is the first source of this same fresh two-source batch. No development object is used by the final gate.

## Scope

This proves actual local ambient half-space charts at original foot-boundary points outside their closed attaching disk, including genuine product corners. It does not cover the original tube's off-seam lateral boundary. It supplies no global collar/bicollar, ambient isotopy, global sphere standardness, Kirby framing comparison, or four-dimensional recognition theorem. The separate frontier/interior bridge may consume the whole-source predicate later; it is not assumed or re-proved here.
