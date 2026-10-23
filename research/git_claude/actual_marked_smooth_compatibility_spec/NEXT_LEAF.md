# NEXT LEAF (revised after `39614cb4e`) — the seam corner locus of the actual parent attaching tube

The earlier closed-piece-atlas proposal is WITHDRAWN as a duplicate of the canonical interior affine charts
(`FiniteOrientationTransitions.chartMap_overlap_transition`, `FinitePhysicalInteriorCover.exists_chartMap`). Root
owns that assembly.

## Why this leaf

- The first PS object of 4.3 that leaves the interior is the new core `δⁱ = ⋃ⱼ aⁱⱼ ∪ C⁵ⁱ` (p.389–390). It passes from
  the terminal annulus, whose part with `t < 1` lies in the interior atlas, through the Stage seam along the parent
  attaching tube into the next-stage core.
- Its PS and framing data sit exactly where the parent tube meets the parent's corner stratum.
- Nothing in the canonical or project files names this locus. The search was bounded to the read set.

## Exact proposed statement (same objects; new definitions explicit; no success input)

```lean
namespace Poincare4D.ActualSeamCornerLocus
open GlobalSelfPlumbing (Plane normalRadius)

/-- The concave plumbing corner torus of kink `k`, in the block. -/
def cornerTorus {n} (sign : Fin n → Bool) (k : Fin n) : Set (FiniteKinkPlumbing.Space sign) :=
  FiniteKinkPlumbing.localInclusion sign k ''
    {p | ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num) p).1‖ = normalRadius ∧
         ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num) p).2‖ = normalRadius}

/-- EXACT parameter locus where the explicit attaching tube meets that corner, for EVERY normal parameter. -/
def tubeCornerParams {n} (sign : Fin n → Bool) (k : Fin n) : Set (ExplicitFiniteGeneratorTubes.SolidTorus sign k) :=
  ExplicitFiniteGeneratorTubes.tube sign k ⁻¹' cornerTorus sign k

def seamCornerLocusTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n),
    -- other kinks' corners are never met
    (∀ j ≠ k, Disjoint (range (ExplicitFiniteGeneratorTubes.tube sign k)) (cornerTorus sign j)) ∧
    -- exact formula of the locus in literal circle/normal parameters, through
    -- BoundaryPeriodicLocal.localCoordinates/baseHomeomorph: first half only, σ = 0
    tubeCornerParams sign k = {p | ∃ t : unitInterval, (p.1 : _) = ((t:ℝ)/2 : ℝ) ∧
        (BoundaryPeriodicLocal.localCoordinates (sign k)
          (BoundaryPeriodicLocal.longitudinal (sign k) t, (p.2 : Plane).re, (p.2 : Plane).im)).1 = 0}
```

The second clause is to be frozen only after its exact `ExplicitProtectedTube.tube_apply` and `localFamily` chain is
checked in a probe.

## Construction

- Use `ExplicitProtectedTube.tube_apply`, `old_core_first_half/second_half` generalized to all transverse `q`, and
  `FiniteTubeCoreCoordinates.coreCircle_first_half/_second_half` (canonical).
- `closedRealization (closedBoundaryPoint …) = polarMap (localCoordinates …)`, as in `LocalArcProjection`.
- Then `‖·‖ = firstRadius σ`, `secondRadius σ`, and `firstRadius σ = secondRadius σ = r ↔ σ = 0`
  (`LocalPlumbingBoundary.radius_difference`).
- The outside half never reaches the corner: its normal is on the outside normal sheet.

Expected consequences:
- sign `false`: one corner crossing per normal parameter;
- sign `true`: the middle-phase arcs, matching `04813b84e`.

Estimate: about 150–250 lines.

Suppliers (stable435 olean sha, first 12):

| module | sha |
|---|---|
| ExplicitProtectedTube | b37ec9751be0 |
| BoundaryPeriodicFamily | 30ff9c14ac90 |
| LocalPlumbingBoundary | d528f132e070 |
| KinkyPlumbing | bf5345c6a237 |
| ExplicitFiniteGeneratorTubes | e2897d545216 |

## Uncertainty

- `localFamily` composes `localTransverse`. Whether the closed `w`-disk maps into the transverse `Ioo` window is
  bounded by `radius_lt_width`. The exact `tube_apply` path for the FINITE block, through `coordinateLift`/`oldMap`,
  must be probed.
- The clause form is a proposal; it is not frozen or proved.

## Not this leaf

Corner rounding or a PS Stage structure; Kirby K1–K4; PS general position; Casson moves; 4.3, CH, DET.
