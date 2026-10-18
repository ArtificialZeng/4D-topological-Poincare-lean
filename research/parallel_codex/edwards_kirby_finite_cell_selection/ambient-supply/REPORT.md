# Ambient compact-set supply — AUTHOR FINAL PASS

`AmbientCellSelection.lean` has two public theorems, four compiled declarations including generated/private proof declarations. The complete final source compiled with official Lean 4.35.0 with no diagnostics; all four compiled declarations were queried and passed standard-three-axiom and axiom/unsafe/partial/implemented_by checks. The actual loader has 5269 modules including Init. After the preliminary development run, the root three-source batch froze and passed its author gate. The final scoped author gate freshly rebuilt this entire source in empty target objects, reused the exact frozen root `FiniteCellSelection` author object read-only, and excluded all development paths and old target fallback. It is not an independent review of that root prerequisite.

## Actual producer

`EdwardsKirbyCellSelection.exists_ambient_protected_cell_selection` accepts only finite-dimensional real normed E with finrank4, compact C, open U/V, closed D, C⊆U and D⊆V. It constructs an actual affine-independent five-vertex simplex whose open simplex contains C. Its literal `simplexComplex` gives a finite ambient PL4-ball K. It then calls the existing protected selection theorem on that same K, rather than accepting ambient K as an input.

The output K/R/S/L includes K/R finite, genuine IsPLBall4 for both spaces, C⊆interiorK.space, R subdivision of K, actual combinatorial-four-manifold-with-boundary R, literal S/L face inclusions, whole selected-cell cover of C, whole S-stars⊆U∩interiorR.space, whole L-stars⊆V, and whole S\L cells disjoint from D. Each S-face additionally has its entire convex hull and cell in the interior, is not a boundaryComplex4 face, and has cardinality between1 and5. K itself is not asserted to lie in U.

`exists_nonempty_protected_cell_selection` uses C={0}, U=V=univ and D=empty, and derives S.faces.Nonempty from actual coverage of0; it is not just the empty compact case.

The nonboundary proof uses the original actual frontier=boundaryComplex-space theorem: a hypothetical boundary face has a vertex in the frontier, while the entire face's convex hull is in the interior. The cardinal upper bound is the existing combinatorial-manifold face bound. No new geometric expanded-chart or face-order library was added.

## Exact imports and reference availability

Only existing original references are imported: GeneralPosition, SimplexComplex, SimplexBall, SimplexBoundary, ManifoldInvariance, ManifoldSubdivision and FrontierBoundary, alongside the root FiniteCellSelection. Their whole union with the pre-existing StarSubdivision/DerivedNeighborhoodCells closure contains5267 actual reference headers. It required **zero newly missing reference builds**:5266 source/object pairs exactly match the accepted pair20 evidence; the remaining StarSubdivision object is the previously freshly verified reference-build artifact, now reused read-only. The reference-only verification locked56423 source/cache/tool/config hashes and passed. No reference source was edited or old prefix polluted.

`development-environment.json` is the exact usable source environment. The development LEAN_PATH combines the local reference `objects` overlay with the root development prefix. The final `evidence/environment.json` instead selects the fresh `evidence/objects/AmbientCellSelection.olean` and frozen root author evidence prefix; the reference namespace contains only read-only links to the exact reused artifacts. The final fresh runner must put its own target object first and exclude this development target as fallback.

## Scope

This constructs the finite ambient PL ball and protected cells needed by the next actual finite E-K consumer. It does not construct expanded charts, finite-order deformations, E-K globalization, Casson standardness, DET, or the original Poincare target. No canonical or root proof source was modified.

Earlier elaboration attempts (statement DecidableEq and placement of `open Classical in`) are retained in development logs; the final third complete source log is empty and the all-declaration query contains no sorryAx.

## Final scoped author gate

- Session36629: DONE0. Fresh **1** complete mathematical source with zero diagnostics; all **4** compiled declarations, **2** public, standard-three axioms and strict safety checks passed.
- Actual loader: **5269** modules including Init. One is the fresh target, one is the exact frozen root author prerequisite, and5267 are previously verified references. No development object or old AmbientCellSelection fallback was used.
- **52822** source/cache/sidecar/tool/control hashes stayed unchanged. Original root three-source final freeze SHA: `1aa4b48863985fddf0781661007cf394198a2442d9076732f5e51df1489a27cb`. The inherited environment reference list describes its upstream StarSubdivision reference selection; zero reference sources were freshly rebuilt in this final one-source gate.
- Source SHA: `0e0503f57d4896b4d7e03ce4fce7e18ed62f5bd8bf7f5c7cbf9058483d464435`. Final author verification SHA: `e2a34358ee7c6bc918c5246369d88aecf277658e6c5c5d84ecc80e343da183af`.

Formal nonauthor fresh4 review is expected separately. No source statement or body changed after the development PASS.
