# Signed plumbing primitive: verified scope

The actual source is `formal435/Poincare4D/KinkyPlumbing.lean`, namespace
`Poincare4D.KinkyPlumbing`. This constructs and realizes a local plumbing
of two disk-bundle coordinate pieces. It does not define a Casson handle,
and does not yet construct a self-plumbing of one connected disk.

## The constructed geometry

`Plane = ℂ`, `Ambient = ℂ × ℂ`. The theorem `finrank_ambient` proves its
real dimension is four. For radii `0 < r ≤ R`, the open pieces are

```text
tube r R = { (u,v) | ||u|| < R and ||v|| < r },
port r   = { (u,v) | ||u|| < r and ||v|| < r }.
```

`planeTwist false` is identity and `planeTwist true` is complex
conjugation as a real continuous linear equivalence. The genuine signed
coordinate interchange is

```text
signedSwap σ (u,v) = (planeTwist σ v, planeTwist σ u).
```

It is an explicit involutive continuous linear equivalence, and each
plane twist preserves the actual complex norm. Both the positive and
negative coordinate transitions are therefore explicit smooth local
coordinate maps; their inverses are the same formulas.

`Plumbing σ hrR` is the actual upstream `AdjunctionSpace` quotient of two
copies of `tube r R`, via the actual small port inclusions and the signed
transition. Its topology is the quotient topology. It is **not** given a
Euclidean topology by definition.

`plumbingHomeomorph σ hrR` proves this quotient is homeomorphic to

```text
crossSet r R = tube r R ∪ tube R r ⊂ Ambient.
```

The proof uses the canonical quotient realization, proves injectivity
and surjectivity, and proves it is open as well as continuous.
`overlap_exhausted` checks that every physical intersection of the two
images really comes from the specified small port. There are no extra
unexplained identifications. In particular:

* `t2Space_plumbing` derives Hausdorffness;
* `isOpenEmbedding_realization` gives actual local ambient coordinates;
* `isOpenEmbedding_left` and `isOpenEmbedding_right` show the canonical
  tube maps themselves are open embeddings;
* `left_eq_right_iff` says precisely when a point in one tube equals a
  point in the other;
* `left_outside_port_ne_right` proves the first tube away from the small
  base port is never identified with the other tube.

This avoids the invalid construction that identifies arbitrary internal
closed codimension-zero balls and presumes its branch locus is a
manifold. Here the base/normal exchange is realized in coordinates and
the actual quotient is proved to equal the actual crossing.

## The actual transverse double-point neighborhood

The two parametrized real core planes are

```text
leftBranch z    = (z,0),
rightBranch σ z = (0,planeTwist σ z).
```

Both are explicitly proved smooth. `leftBranch_eq_rightBranch_iff`
proves that their only intersection is at their two centers.
`derivatives_transverse` proves that the direct sum of their actual
Fréchet derivatives is bijective at every pair of source points.
Thus transversality is not merely the word “normal crossing” in a
structure field.

`crossingFrame σ` is the actual direct-sum tangent isomorphism, and
`det_crossingFrame` proves its real determinant is `1` for `false` and
`-1` for `true`. The sign changes an actual branch parametrization and
its oriented crossing determinant. It is not a label attached to an
unchanging geometric map. The determinant of the four-dimensional
coordinate interchange itself is not separately exported in this pass.

`leftCore` and `rightCore` map the two genuine open core disks into the
actual quotient. Their realization formulas identify them with the
above planes. They are continuous and individually injective;
`leftCore_eq_rightCore_iff` proves their two centers are the only
cross-identification, and `core_double_point_exists` proves this
intersection actually occurs for `0 < r ≤ R`.

These are **two local source disks**. They are not silently treated as
one connected immersed disk with an outside connecting strip.

## Compact plumbing and an actual retained boundary marking

The analogous compact objects `closedTube`, `closedPort`,
`ClosedPlumbing` and `closedCrossSet` are also constructed. The compact
quotient again uses the actual crosswise coordinate swap.
`closedPlumbingHomeomorph` proves a homeomorphism to the actual compact
ambient crossing, and `t2Space_closedPlumbing` derives Hausdorffness.
The proof is via the actual finite-dimensional compact realization and
the checked overlap, not a Hausdorffness assumption on a raw quotient.

The map

```text
outerSolidTorus : sphere (0:ℂ) R × closedBall (0:ℂ) r → ClosedPlumbing σ hrR
```

is given by the actual first-piece inclusion. It satisfies:

* `closedRealization_outerSolidTorus`: its physical coordinates are
  exactly `(u,v)`;
* `isClosedEmbedding_outerSolidTorus`: it is an actual compact embedded
  solid torus;
* `outerSolidTorus_mem_frontier`: its entire image is on the frontier
  of the compact ambient crossing;
* `outerSolidTorus_disjoint_right`: if `r < R`, that marking is disjoint
  from the entire second-piece image, so the local plumbing leaves it
  untouched.

“Frontier” here is the proved ambient-set frontier. This pass does not
construct a rounded smooth boundary atlas for the compact crossing, or
identify that atlas's manifold boundary with its ambient frontier. No
global zero-framing or linking-number theorem has been inferred from
this local solid torus.

## Exact remaining global gap

The patch is a plumbing of two local tubular pieces. To obtain a genuine
single kinky handle one must still connect the two local core disks as
the two preimage ports of the **same** immersed disk, attach the outside
disk-bundle part compatibly, and prove the resulting global quotient is
a Hausdorff smooth four-manifold with the intended original attaching
solid torus and its zero framing. The original boundary solid torus
must be tracked through this global construction and any corner
rounding.

The local crossing does not itself have the kinky handle's new
fundamental-group generator: that loop uses the connection between the
two double-point preimages through the outside portion of the single
core disk. Consequently `outerSolidTorus` is not renamed a global kink
generator or the final marked attaching pair. The separate actual
adjunction-core filling theorem can be applied once that global map
and its boundary coherence are genuinely constructed.

No `EuclideanInterior`, cell-engulfing, ball-exhaustion, Casson
standardness or relative-pair conclusion is a constructor premise here.
There are no conclusion-bearing structures in this module.

## Verification

The module was independently built with Lean `4.35.0-rc3`:

```text
lake build Poincare4D.KinkyPlumbing
Build completed successfully (2513 jobs).
```

The final build has no warnings. `AxiomAudit.lean` checks every public
declaration; `axioms.log` records the actual results. Source hashes and
the exact scope are recorded in `verification.json`. The parent-owned
aggregate and every previously verified module were left untouched.
