# Constructed retaining cell and stretching map

`formal435/Poincare4D/StretchingGeometry.lean` assembles the actual geometry for
a single flat-cell replacement in an already standard four-sphere.

## Inputs and output

`exists_stretching_geometry` takes:

- an actual whole-space open embedding `phi : R4 -> S4` specifying the outer
  cell `B = phi '' closedBall 0 1`;
- a compact core `C` contained in `phi '' ball 0 1`;
- the old total obstacle `E` and old source singular set `Er`, each with the
  explicitly defined `RegularPart` properties: sigma-compactness, flat cell
  neighborhoods, and nowhere density;
- the inclusion `Er ⊆ E`.

It constructs actual witnesses `psi`, `rho`, `U`, and `i` and proves:

- `psi` is a whole-space open embedding and has exactly the same outer unit
  closed cell as `phi`;
- `0 < rho < 1` and `U = psi '' closedBall 0 rho`;
- `U` is compact, `U ⊆ interior B`, and `C ⊆ interior U`;
- the actual ambient frontier of `U` misses both `E` and `Er`;
- the actual ambient homeomorphism `i` fixes `U` pointwise;
- `closure E ∪ B ⊆ interior (i '' B)`;
- `Er \ U` and `(i ⁻¹' Er) \ U` are mutually separated, meaning that each
  misses the closure of the other.

Neither `U`, `i`, the separation result, nor any of these geometry conclusions
is assumed as input. The unperturbed expansion is separately certified by
`exists_unperturbed_stretching_geometry`.

## Proof chain

The global puncture chart from `FlatSphereStraightening` preserves the given
outer cell and contains `closure E`. The compatible inner chart from
`InnerFlatCell` preserves that outer cell and full chart range, contains the
compact core in a smaller concentric ball, and clears the obstacle from the
inner coordinate sphere. Actual ambient interior/frontier formulas identify
that sphere with the real retaining-cell boundary.

`RetainedExpansion` constructs the initial homeomorphism fixing the inner
cell, with the complete compact obstacle and outer cell in the expanded image
interior. `PerturbationMargins` then applies the proved supported Baire
mutual-separation construction while retaining this compact containment.
Pulling the obtained separation back by the actual final homeomorphism and
using its proved pointwise fixation of `U` yields the required inverse-image
singular-set separation.

The source is already standard `S4`. No unknown-manifold recognition, arbitrary
annulus/stable theorem, opaque extension premise, or assumed new geometry is
used. This theorem supplies the single-cell geometry; it does not by itself
prove the full admissible finite or infinite replacement theorem or the
four-dimensional Poincare benchmark.

## Verification

Lean 4.35.0-rc3 builds the module with zero warnings. All four checks in
`research/StretchingGeometryAxiomAudit.lean` contain exactly `propext`,
`Classical.choice`, and `Quot.sound`. The source hash and commands are in
`verification.json`.
