# Actual global NDR of the original attaching core

## Exact result

`actualAttachingCoreNDRTarget_holds` constructs `NDRData (PositiveBoundary sign) (originalCore sign k)` for every original finite signed block and its actual port k. The only original inputs are n, sign, and k. Neither an NDR nor a successful deformation is assumed.

The zero set is precisely the literal original generator-core circle. The global distance is continuous and has chart formula `min (‖w‖ / δ) 1`, where δ is the **existing** original attaching-tube radius. The global motion is continuous in both time and the original boundary point; it starts at identity, fixes every core-circle point at all times, and brings distance<1 points into that same circle at time one.

On **every point of the original closed δ tube**, including its transverse edge, the motion is exactly `originalPositiveTube (z, (1-t) • w)`. The original tube, core circle, normal coordinate, and clock were not reselected or shrunk. A genuine compact support K misses the entire original negative collar. The consumer proves that the same global witness fixes both the whole original negative collar and the entire negative face pointwise.

## Construction and continuity

1. Consume the actual strict chart extension 3a6c39a3d: R > δ, an open embedding of `loopCircle × ball 0 R` into the same positive boundary, equal to the old closed tube and avoiding the original whole negative collar.
2. Set ρ = (δ+R)/2. The cutoff is `max 0 (min ((ρ-‖w‖)/(ρ-δ)) 1)`. It equals one on norm≤δ and zero on norm≥ρ. Coordinate motion multiplies w by `1-t*cutoff`.
3. Use the actual inverse chart on its open image. Outside that image define the global motion as identity and distance as one.
4. The image of `loopCircle × closedBall 0 ρ` is compact and is contained in the chart. On its complement the chart formula itself is identity/one. This yields a cover by two true open sets: the chart image and the complement of that compact set. The formulas agree on the overlap, proving global continuity, including chart-image boundary points.
5. Verify all six NDRData fields and transfer its center-set definition to the original literal center circle. Keep the complete original normal formula, not just a setwise image.

`chartInverse` is a total function only to write formulas. Its arbitrary values outside the chart are guarded and unused; continuity outside the chart comes from the compact-support argument, not from asserting a global continuous inverse.

## Real consumer and source

Root's `RelativeCylinderTarget` contract is pinned at 14e1eaa642; that commit freezes the generic interface and is not counted as its proof. This package supplies the missing **actual** NDR. The next author has already reported `BlockPortCollapseMain001` consuming this actual producer with only n/sign/k and passing Lean/std3 without warnings. That downstream packet and its independent acceptance remain separately recorded by its owner.

Freedman (1982), printed pp.379 and 385, requires the actual cores plus connecting cylinders. This is the relative-neighborhood ingredient for assembling such a spine. The construction uses the existing physical boundary and original tube geometry, not a replacement standard carrier.

## Limits

This NDR is not itself a two-block Stage-compatible strong deformation retract. Parent/child seam compatibility, fixation of all connecting cylinders, a complete finite-Stage deformation, complement π₁ control, reembedding 4.4/4.5/5.1, infinite Casson standardness/shrinking, Whitney/DET, and the full Poincaré theorem remain separate obligations. No ambient isotopy, smoothness, or embedded disk conclusion is claimed for this deformation.

## Validation

The frozen original target and expanded raw theorem match textually and after elaboration. All owned public, private, and generated declarations are checked for exactly standard axiom dependencies and excluded unsafe/partial implementations. Final source/log/object receipts are bound by hashes. Earlier compiler failures and removed linter warnings are retained and are not counted as successful builds. No supplier was rebuilt. See VERIFICATION.json for final counts and receipts. Independent semantic acceptance is not self-claimed.
