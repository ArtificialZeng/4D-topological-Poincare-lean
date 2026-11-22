# Relative rounding of the original Row3 compression

## Lean interface

`compressionRoundedHomotopy` constructs a
`ContinuousMap.HomotopyRel` from the frozen `TorusCompression.sphere`
to the explicit `roundedCompression` map. Its fixed set is
`compressionExterior δ ∪ compressionRims`. Both maps are on the
literal `CylinderSphere`. For `R : Row3Output …` and the original
port `a`, `row3Rounded_from_compression` has the exact
`Row3WhitneyDual.from_compression` type on `Complement Q`.

The terminal map changes the frozen paste only in two disjoint seam
bands of the original cylinder source. At each end, write `u` for the
unit direction of the actual disk coordinate and `s` for the normal
coordinate. On the cap, `s = ‖z‖⁻¹ - 1`. On the cylinder, `s` is
minus twice the distance in height to the marked end.
`compressionDepth_meridian` proves that this is exactly the parameter
of the previously accepted seam meridian near zero. The clipping in
the global depth function only handles points away from the bands.

The time parameter interpolates the old positive part `max s 0` with
`s * Real.smoothTransition ((s + δ) / (2 * δ))`. For the current
offset `v`, the tube read uses radius `(1 + v)⁻¹` and signed phase
offset `(s - v) / 2`, with opposite signs at the two ends. The norm
bounds put every intermediate coordinate in the admitted tube. The
frozen cap and torus formulas give time zero exactly, including the
upper phase read modulo one. At the outer edges the profiles agree
with the old ones, allowing a closed-cover paste on time times the
actual source. At both marked rims, the offsets vanish for every
time. The endpoint radial and angular offsets are smooth and their
pair has injective transverse derivative.

## Geometric inputs

`CompressionNormalTube` requires a genuine open partial homeomorphism
from coordinate space to the original complement, containment of the
small radial and angular offsets in its source, and exact reads of the
torus and the literal cap on the corresponding collars.
`row3CompressionNormalTube` transfers a read of `E.torus a` to the
literal torus using the two admitted distinguished-torus equalities.
The original cap boundary equation then forces agreement at the rim
from the torus read there. The positive tube width, chart existence,
side read away from the rim and cap equality off the boundary are
geometric inputs. The frozen boundary equality supplies no off-rim
cap formula.

The stable two-cap development uses a marked tube, phase and radial
profiles, independently admitted caps, and the source `CellBoundary 3`.
This construction takes place directly on `CylinderSphere`. The
existing relative cap-smoothing target assumes a native working open
set and an admitted smooth tube. Its homotopy starts at a map with
image in the working set. The type supplies no initial equality
with the frozen Row3 cap. A full A9 immersion
still needs the smooth tube compatibility, cap smoothness and rank
away from the bands, and the oriented source atlas and rank proof for
the whole endpoint. Once that exists, the accepted generic
`compactWindow_holds` applies to the rounded immersion on the same
`CylinderSphere`. A9 still needs the remaining GPL and algebraic
intersection inputs.

## Reproduction

The base is `2c9b5812a2fd01df1857e92c78e07f83994b382a`. The manifest
pins the original seam suppliers at `57be0c6d96`, the window consumer
at `31e436fa41`, Global GPL and both frozen Row3 and Row4 statements.
Run the official source-bound gate in this scope.

```sh
for module in GPLCompressionRoundingProfile GPLCompressionRoundingBands \
  GPLCompressionNormalTube GPLCompressionRoundedHomotopy GPLCompressionRoundingAudit
do
  python3 environment/build.py --probe "$module" &&
    python3 environment/build.py "$module" || exit 1
done
python3 environment/verify.py
```
