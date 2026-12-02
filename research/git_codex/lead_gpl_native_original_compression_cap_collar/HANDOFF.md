# Original Row3 inward cap collar

## Source and concrete geometry

The frozen revision-2 Row3 output comes from the accepted transfer
in `R3v2Transfer` of the `Row3Output` supplier. Its `Row3Caps`
compression chooses a continuous filling of the first marked generator.
The boundary equation identifies that disk's rim pointwise with the
torus at the marked phase. The chosen cap comes with no annular formula
off that boundary.

`row3InwardStripMap Q a` constructs a topological embedding into the
actual `Complement Q` on normalized coordinates satisfying
`‖z‖ ≤ 1`, `‖w‖ ≤ 4/3` and `z,w ≠ 0`. It rescales by the actual
normal and face radii, uses the signed closed plumbing realization,
and follows the original fixed block inclusion. The existing off-core
and low-spine pullback lemmas certify complement membership. At
`‖z‖ = ‖w‖ = 1` it reads the literal `R.torus a.1 a.2`.
`row3InwardCapRead_boundary` then reads the unchanged frozen cap on
the rim at its actual phase. All statements are uniform in the actual
plumbing sign.

The explicit outward counterpart leaves this closed cross when
the first normalized radius exceeds one and the second is kept
on the marked torus. That is a limit of this realization formula.
An embedding gives a homeomorphism onto its image. The image's
openness in `Complement Q` and native smooth atlas compatibility
require separate proofs. The accepted `row3Compression_torus_nativeRead`
gives rank two for the torus in its supplied Row3 atlas. It gives no
derivative statement for the four-dimensional strip or the cap.

## Cap and sphere homotopies

`row3CapCollarTrack` starts exactly at the literal frozen cap. It
rescales the original cap to a smaller disk, then inserts an annulus
using the actual inward strip at the original phase. The middle
circle on each slice evaluates to the original cap boundary and the
outer rim is fixed pointwise for all times. At time one, the
new cap has the exact inward read for `7/8 ≤ ‖z‖`, giving the cap-read
formula on the normalized rounding band for widths at most `1/7`.

`row3CollaredCompressionHomotopy` pastes this track onto both ends of
the literal `CylinderSphere` and fixes the whole original side.
`row3CollaredRounded_from_compression` composes it with the accepted
rounding homotopy for any tube supplied for the collared cap. Its
conclusion has the exact type needed for `Row3WhitneyDual.from_compression`
for the rounded endpoint. The new cap is the endpoint of this explicit
relative homotopy. In particular, the new annular formula is proved
for the endpoint of that track.

`row3CollaredNormalTube_of_extension` isolates the additional
topological geometry. An open chart in the actual complement that
contains the rim and agrees with the actual inward strip on overlap
gives all the `CompressionNormalTube` fields for the collared cap.
Compactness of the original rim supplies the uniform positive
two-sided offset width. The torus and cap equations come from the
actual reading lemmas.

## Remaining geometry

An actual open extension across the outward face and its smooth
compatibility with the Row3 ambient atlas are still needed. The
collar-insertion track has a folded radial join. The cap interior
still needs smooth rank-two regularization relative to its new outer
annulus, as well as the corresponding global immersion and algebraic
intersection work for A9.

## Reproduction

The assigned base is `2c9b5812a2fd01df1857e92c78e07f83994b382a`.
The manifest pins the accepted rounding dependency at `4167ebd414`,
the Row3 cap suppliers and the corrected-carrier transfer.
Run the probe and official build for each module under the scope's
existing Lean 4.35.0 limits, then verify the final receipts.

```sh
for module in GPLOriginalInwardTorusStrip GPLOriginalCapInwardCollar \
  GPLOriginalCollaredCompression GPLCollaredTubeExtension GPLOriginalCompressionCollarAudit
do
  python3 environment/build.py --probe "$module" &&
    python3 environment/build.py "$module" || exit 1
done
python3 environment/verify.py
```
