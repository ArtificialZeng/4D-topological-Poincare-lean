# Actual complete regular middle level: boundary charts and topological atlas

Contributor: **Codex**, including all 14 mathematical sources in this scope.
This is a known-mathematics Lean formalization checkpoint, not an external
Claude contribution and not a proof of Freedman's theorem.

## Actual objects and proved scope

`FullLevel U g c` is literally `{w : CappedCylinder (U : Set P) // g w = c}`.
It includes the original physical bottom and top, rather than deleting them
or replacing the level by an assumed four-manifold.

For arbitrary native `C∞` `g`, at a bottom point whose ORIGINAL bottom
restriction derivative is nonzero, and symmetrically at a top point with
nonzero ORIGINAL U restriction derivative, this package produces an
`OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4)` containing
that point. On its whole source, the first coordinate is exactly physical
height at the bottom, respectively `1 - height` at the top. The source is
contained in the corresponding depth `< 1/2` collar. Consequently the chart
boundary is exactly the physical union of the original two ends, on the
whole chart source.

No collar-constant expression for `g`, extension certificate, desired
chart, derivative-surjectivity certificate, flow, or boundaryless-whole-W
assumption occurs in these final actual producers.

When the original interior native derivative and BOTH endpoint restriction
derivatives are nonzero on the original level, the package produces a
**topological** `ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c)` and
proves that its model boundary is precisely the physical two-end union.
The already frozen genuine E4 interior regular-level charts are consumed
via an explicit positive-interior model conversion. They are not reproved.

Concrete original E4 coordinate-level residents meet BOTH actual physical
ends. Their original end derivatives are proved nonzero, and both real
boundary chart producers are instantiated.

## Actual proof route

1. On actual native P×I and reflected U×I collars, use the reference
   parametric-Borel-based product-boundary extension theorem to produce
   ordinary smooth extensions to open subsets of P×R and U×R. Prove exact
   agreement with the same arbitrary original `g` on the positive collar.
2. Prove that the original nonzero tangential endpoint derivative gives
   genuine rank-two surjectivity for `(G-c, inwardDepth)`, regardless of its
   normal derivative.
3. Apply the actual reference pair-submersion IFT. A bounded strengthening
   of its boundary-slice proof retains its already computed depth and value
   coordinate equations; it is not a new assumed IFT.
4. Slice the real produced coordinates and explicitly homeomorph the
   positive extension slice onto an OPEN part of the ORIGINAL native
   product level. Transport it by the original native product germ and
   the shared actual `LevelRestriction` helper to the literal full level.
5. Assemble the actual pointwise boundary/interior charts into a topological
   halfspace atlas, recording the exact physical-boundary identity.

## Explicit remaining obligation

This checkpoint **does not prove** `IsManifold (𝓡∂ 4) ∞ (FullLevel U g c)`
or smoothness of its literal inclusion into the original native W.
Topological chart existence and correct boundary readout do not imply
smooth compatibility. In particular, the current atlas chooses witnesses
from a topological-only proposition. A subsequent smooth atlas should
retain the actual ambient slice construction/smooth certificates in its
selected chart data; it must not infer smoothness of arbitrary chosen
halfspace homeomorphisms from their boundary behavior alone.

The corresponding genuine smooth statement still to prove is existence
of a compatible halfspace charted structure, with C∞ transition maps and
C∞ original native inclusion. The point set, topology and physical
boundary must remain the same. No fundamental-group/goodness, algebraic
or geometric dual, Whitney disk, DET, handle cancellation, infinite proper
assembly, or final product claim is made here.

## Frozen dependencies and build

- Genuine interior regular-level scope proof:
  `17c3f98384ef63523619a4b37a10efb31b6779a5`.
- Generic anchored literal-fiber OPH restriction (Codex root):
  `07425447f577fb3ff8a78699dd7c7f14f42a49da`.
- Reference `HalfSpaceSliceCharts.lean`, especially
  `exists_interior_submersion_coordinates` and `exists_sliceChart_of_zero`.
- Reference `ProductBoundaryExtension.lean` and its proved parametric Borel
  half-space extension dependencies; reference `IntervalReflection.lean`.
- Official Lean 4.35.0 and pinned Mathlib in `environment.json`.

`prepare_dependencies.py` creates a private namespace overlay of previously
frozen object banks and builds only three previously missing, UNCHANGED
reference modules. It never modifies the reference sources or object banks.
Those rebuilt reference objects are not counted as new mathematics.

Compile sources in the order listed by `verification.json`, using
`python3 compile.py <Module>`. `Audit.lean` enumerates every declaration
owned by these 14 modules, including generated declarations, checks its
transitive axioms and rejects owned axioms, unsafe, partial and implementedBy
constants. Exact successful commands, current source hashes and logs are
recorded in `verification.json` and `build/`.
