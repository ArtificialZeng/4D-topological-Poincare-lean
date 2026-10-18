# Actual global disk core of the compact signed self-plumbing quotient

Source: `formal435/Poincare4D/GlobalPlumbingCore.lean`, namespace
`Poincare4D.GlobalPlumbingCore`. This file constructs the map into the
previously verified raw global compact quotient; no core, retraction,
Hausdorff, framing or regular-neighborhood property is an input field.
The frozen local and global plumbing sources are unchanged.

## Constructed map and actual closed-piece continuity

`SourceDisk = closedBall (0 : ℂ) 3`. It has three explicitly closed pieces:

```text
outerPiece = {x | x ∈ outsideBase},
holePiece b = {x | dist x (center b) ≤ 1/4},
center false = +1, center true = −1.
```

`closedPieces_cover` proves that they cover the entire source disk, and
`disjoint_holePieces` proves the two hole pieces are disjoint.

On `outerPiece`, `outsideCore` is the actual outside zero section followed
by the canonical outside inclusion. On a hole piece, `holeCoordinate`
is the actual translation `x−center b`, and `holeCore` composes its actual
local axis with the local-patch inclusion. `localAxis false` uses the
first canonical tube and `localAxis true` the second canonical tube.
Its physical realization is respectively `(z,0)` and
`signedSwap negative (z,0)`; thus the plumbing sign genuinely enters the
map.

`outer_hole_radius` proves each overlap is the actual inner circle.
`outsideCore_eq_holeCore` derives equality on that overlap from the
previously constructed `innerPort_coherence`. `core` selects these
formulas with dependent conditionals; `core_on_outerPiece` and
`core_on_holePiece` prove all three exact restriction identities.
`continuous_core` proves continuity by the finite closed-pasting lemma
applied to those actual restriction maps, with the overlap equality
already established. Continuity is not postulated or obtained by giving
the target a topology induced by the desired map.

## Exact fibers, boundary and image

`sourceCenter b` is the actual source point `center b` in the radius-three
disk. `sourceCenter_ne` proves the two centers are distinct, and
`core_centers_eq` proves they have the same image. The full theorem is

```text
core negative x = core negative y ↔
  x = y ∨
  (x = sourceCenter false ∧ y = sourceCenter true) ∨
  (x = sourceCenter true ∧ y = sourceCenter false).
```

The proof of `core_eq_iff` checks all possible kinds of collisions.
Each outside map and each individual axis map is injective. Distinct
axes collide only at zero, by the actual physical signed coordinates.
For an outside/hole collision the actual adjunction collision criterion
forces a port. `localAxis_eq_port` proves that it must be the matching
port and its actual base coordinate; opposite-port collisions are
excluded by its nonzero radius. Consequently the outside and hole
source points are equal, and there are no additional seam fibers.

`core_outerCircle` proves pointwise equality on the entire source outer
circle with `outerMark negative (z,normalZero)`, in the retained actual
outer product coordinates. `isCompact_core_image` proves compactness of
the complete core image from actual continuity and compactness of its
source.

For the geometric retraction consumer, `sourceHolePoint` and
`holeCoordinate_sourceHolePoint` prove that the full closed local axis
disk is covered. `localAxes_iff` proves that every local-patch point with
one physical coordinate zero lies on one of the actual signed axes.
The final exact image theorem `range_core` is

```text
range(core negative)
 = outsideInclusion negative '' {p | normal(p)=0}
   ∪ localInclusion negative '' {p | physical(p).1=0 ∨ physical(p).2=0}.
```

Thus this is the actual global pinched disk inside the raw compact
plumbing space, and its full image is identified with the outside zero
section plus local axes. No deformation retract is supplied or claimed
in this module; a separate actual homotopy may use the image theorem.

## Scope and checks

The result does not identify the raw compact quotient with a smooth
rounded four-manifold or the source's framed kinky-handle pair. It does
not compare this core map with the separate explicit polynomial Whitney
disk, establish zero framing, a regular neighborhood, the `S¹ × D³`
normal form, or any Casson tower/handle theorem.

Independent `lake build Poincare4D.GlobalPlumbingCore` completed with
2517 jobs, exit 0 and zero warnings on Lean 4.35.0-rc3. All 52 public
declarations are checked by `AxiomAudit.lean`. The audit reports only
`propext`, `Classical.choice` and `Quot.sound`, without `sorryAx`.
The source hash and exact metadata are in `verification.json`, with
raw logs in `build.log` and `axioms.log`.
