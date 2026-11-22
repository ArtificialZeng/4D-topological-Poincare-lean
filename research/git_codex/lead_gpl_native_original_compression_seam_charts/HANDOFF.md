# Native source charts for the original Row3 compression

## Checked interfaces

- `compressionChartAt` is an actual open partial homeomorphism from the
  literal `CylinderSphere` to `ℂ` at every original point. It transports
  stereographic coordinates through the accepted
  `cylinderSphereHomeomorph`. The two membership theorems identify the
  original closed cylinder side and closed caps by opposite weak
  inequalities in the round coordinates. Equality is their overlap.
- `compressionMeridian` stays on the original subtype. At parameter zero it
  gives the specified original rim point. Positive parameters lie in the
  cap interior, and sufficiently small negative parameters lie in the open
  cylinder side. A neighborhood of zero stays inside the actual seam
  chart. `compressionMeridian_chart_smooth` proves that crossing is smooth
  in that chart: locally the round image is the normalization of one
  affine line.
- `compressionSphere_piece` evaluates the frozen
  `TorusCompression.sphere` by its actual closed-cover equations.
  `row3Compression_torus_nativeRead` identifies the literal Row3 torus
  with `E.torus a` and obtains smoothness and rank two in that admitted
  torus atlas. `row3Compression_side_regular` derives ambient regularity
  on the closed cylinder side, including both rims, in `coreAmbient E`.
- `row3Compression_rim_overlap` shows that both actual meridian traces
  remain locally in the same original ambient chart. In that chart,
  `row3Compression_chart_conflict` rules out smooth reads at both ends
  when the literal periodic side trace has a nonzero derivative at the
  rim. The two cap traces are identical. On the side their real phase
  parameters have opposite derivatives, because the upper phase is read
  modulo one. Uniqueness of the one-sided derivatives gives the conflict.

## Boundary for the window consumer

The frozen `TorusCompression` supplies a continuous cap and its boundary
values. The torus smoothness and rank refer to the actual
`E.torus_immersion` atlas. The derivative of the angular phase path in that
atlas, and smooth rank-two cap germs in the original ambient, are separate
geometric inputs. The obstruction is conditional on a nonzero angular
velocity in the displayed ambient chart. No nonzero velocity is inferred
from topological path parametrization or from mere boundary equality.

The open source charts and smooth meridians do not by themselves supply
the signed chart transitions of an `OrientedCharts` record. In a source
atlas compatible with the displayed seam charts, the same derivative
conflict applies whenever the angular velocity is nonzero. A successor
needs actual rank-two seam germs compatible with both sides or a separately
justified geometric change that retains the required compression homotopy.
The rounded two-cap development found in the repository uses its own
`CellBoundary 3` source and rounded profiles. Its interface supplies no
pointwise identification with this frozen paste.

The accepted `compressionCoreWindows_holds` still needs a full
`ImmersedSurface (coreAmbient E) (R.compression a.1 a.2).sphere` for the
literal first window. This scope stops at the actual source geometry,
admitted torus reads and exact seam obstruction.

## Reproduction

The base is `2c9b5812a2fd01df1857e92c78e07f83994b382a`. The original
compact-window consumer is integrated at `31e436fa41` and Global GPL
at `64d50996c8`. The manifest pins both and the original `R34Row3`.

```sh
for module in GPLCompressionSource GPLCompressionMeridian GPLCompressionReads \
  GPLCompressionSmoothTrace GPLCompressionSeamAudit
do
  python3 environment/build.py --probe "$module" &&
    python3 environment/build.py "$module" || exit 1
done
python3 environment/verify.py
```
