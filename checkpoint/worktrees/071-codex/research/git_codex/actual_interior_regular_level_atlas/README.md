# Actual native-interior regular-level atlas

This package supplies the local four-manifold atlas input identified by Whitney
audit W02. It constructs a genuine `ChartedSpace Euclidean4` and smooth manifold
structure on the actual regular level in the native interior of the same
`W = CappedCylinder U`. It does not supply fundamental-group or DET disk data.

## Exact actual object and inputs

`Poincare4D.ActualInteriorRegularLevel.LiteralLevel U g t` is exactly
`{x : CappedCylinder U // I_native.IsInteriorPoint x ∧ g x = t}`.
The constructed `Level U g t` is the equivalent nested subtype. The proved
`literalLevelHomeomorph` preserves the original ambient point and subspace
topology; it does not replace the level by an unrelated four-manifold.

The actual inputs are the original smooth four-dimensional base atlas, native
smoothness of `g`, and
`∀ x, I_native.IsInteriorPoint x → g x=t → mfderiv I_native I_real g x ≠ 0`.
No boundarylessness of the whole W, new topology, chart-existence certificate,
simply-connected level, good group, dual sphere or disk embedding is assumed.
Empty levels are allowed; this package does not prove connectedness/nonemptiness.

## Genuine general infrastructure

The pinned Mathlib `InteriorBoundary.lean` lists interior boundarylessness as a
TODO and has no completed Euclidean interior atlas. Its open-subset atlas retains
the original corner model. The package fills that precise chart gap:

1. `InteriorEuclideanAtlas`: when every point is interior (the existing
   `BoundarylessManifold` point predicate), every ORIGINAL extended chart has open
   Euclidean target. Those charts construct the atlas and smooth transitions.
   Smooth maps stay smooth, and scalar manifold derivatives agree with the
   original derivatives under the canonical real/Euclidean tangent identifications.
2. `InteriorRestrictionAtlas`: constructs the actual open interior, proves its
   all-points-interior predicate, and constructs the Euclidean atlas and natural
   smooth inclusion; it adds no boundaryless premise on the ambient manifold.
3. `InteriorRegularLevelAtlas`: reindexes only vector models by continuous linear
   equivalences, derives regularity from the ORIGINAL derivative condition, then
   reuses the reference `RegularLevel.levelChartedSpace`/`levelIsManifold` and
   `contMDiff_level_inclusion`. Its Euclidean target model may be reindexed again
   without changing any level point or topology.
4. `ActualInteriorRegularLevel`: instantiates the machinery at native five-
   dimensional W and target `Euclidean4`, proves natural inclusion continuous,
   topologically embedded and smooth, and supplies actual local four-dimensional
   open charts. The finite-dimensional linear reindexings use existing Mathlib
   `LinearEquiv.ofFinrankEq`; no additional geometric theorem is hypothesized.

## Build and scope of verification

`python3 prepare_overlay.py` prepares only task-owned links to existing reference
objects. The ordinary reference bank contains LevelAtlas; the previously compiled
CriticalPoint object is taken from the recorded frozen native reference bank.
`OVERLAY.json` records those physical origins. Nothing in either bank is rebuilt
or modified. The unused failed attempt to import broader research Morse chart
infrastructure is recorded in failed logs; the final mathematical sources do not
import it.

Then run `python3 compile.py InteriorEuclideanAtlas InteriorRestrictionAtlas
InteriorRegularLevelAtlas ActualInteriorRegularLevel Audit` with official Lean
4.35. The runner records actual source hashes, exit codes and logs. The all-owned
gate checks every declaration in all four mathematical sources, including private
and generated declarations, for standard-three axioms and absence of new axioms,
unsafe/partial declarations or implemented-by replacements.

## Remaining Whitney-audit boundaries

This closes only the actual local regular-level atlas construction. It does not
prove the selected level is connected, simply connected, has a good group, has
the required boundary/disk/dual-sphere/framing packet, or has a negligible
complement. It does not prove global handle cancellation, proper product, DET,
Casson standardness or original Poincare, and makes no percentage adjustment.
