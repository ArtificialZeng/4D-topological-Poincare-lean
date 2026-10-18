# Physical boundary for every finite kink count

The four sources construct a boundary-compatible H4 atlas on the literal
`FiniteKinkPlumbing.Space sign` for every `n : ℕ` and `sign : Fin n → Bool`,
including `n = 0`. They consume the frozen four-source finite atlas through
its raw research module names and the frozen canonical238 ports. They do
not simultaneously import a canonical copy of that new atlas.

`FiniteKinkBoundaryDefs` defines the retained local set by the original
actual physical local boundary in every summand. Equivalently both physical
coordinate norms are at least r = 1/8. The retained outside set is exactly

```
‖base‖ = outerRadius n ∨ ‖normal‖ = r.
```

It is defined as the complement of both strict inequalities and proved to
equal this explicit face union using the actual outside radius bounds.
Strict normal-interior points of the inner circular ports are glued
interior points, not spurious boundary faces. Every one of the `2*n` local
and outside attaching predicates is proved equivalent to normal norm r.

The literal `boundarySet sign` is the union of the actual quotient images
of those retained branch sets. Its full disjoint-sum preimage, the exact
membership of each branch and every seam, and its closedness in the actual
quotient topology are proved. No target manifold structure is used in
those set-theoretic and quotient-topology arguments.

`FiniteKinkBoundaryLocal` transports the old block boundaries through the
actual disjoint-family model homeomorphism. Quotient induction checks that
the common-annulus maps preserve boundary membership on every actual
representative. At annular outside points both base radii are strictly
below their respective outer radii and the full normal parameter is
unchanged. Old compatible charts therefore give entire-source compatible
charts at every new local point.

`FiniteKinkBoundaryOutside` checks every point in each actual outside
window. Inner translated windows have strictly interior bases on both
sides. In the outer annulus the old base is scaled by
`scale n = 3 / outerRadius n`. The genuinely proved positive scale and
`scale n * outerRadius n = 3` give

```
‖oldBase‖ = 3 ↔ ‖newBase‖ = outerRadius n.
```

The normal coordinate is identical. Thus the entire old and new boundary
predicates correspond, including the outer/normal corners. The theorem is
about all window parameters, not just its centre or core axis.

`FiniteKinkBoundaryAtlas` proves full actual quotient coverage and exports
these public interfaces in `Poincare4D.FiniteKinkBoundary`:

* `exists_chart sign x` with whole-source `Compatible`;
* `chartedSpace sign` and `chosenChart_normal_zero_iff sign x y hy`;
* `isBoundaryPoint_iff sign x`;
* `manifoldBoundary_eq sign` and `manifoldInterior_eq sign`;
* `isManifold_zero sign`.

No physical-boundary identification, atlas or coverage conclusion is an
extra hypothesis. The zero-kink case follows from the same construction;
its local summands are empty and the actual outside disk bundle supplies
all charts.

All four proof sources are frozen. `verify.py` performs whole-source
official Lean 4.35.0 checks, all 44 public axiom queries, and before/after
hashes of the recursively resolved actual source closure. Evidence and
logs are in `evidence/`.

This is a literal boundary identification and topological atlas. A global
core, its fundamental group, preferred framing, standardness, and a
Casson-handle theorem are not asserted. No previously frozen proof source
was edited.
