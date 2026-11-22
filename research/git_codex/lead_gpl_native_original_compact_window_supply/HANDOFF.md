# Original compact GPL windows for Row4 A9

## Lean interfaces

- `Poincare4D.GPL.Global.compactWindow_holds S D K hK hr` supplies
  `∃ W : Window D S, W.window = K` on the original immersed surface.
  Its only hypotheses on the physical parameter set are compactness and
  containment in the regular source. The empty set is included.
- `Poincare4D.Row4Design.compressionCoreWindows_holds` uses
  `(R.compression a.1 a.2).sphere` and `E.core_immersion b` on
  `Row4Design.coreAmbient E`. The first window is the entire literal
  `CylinderSphere`, given a regular immersion of that compression map.
  The second window is the exact preimage `E.core b ⁻¹' L` of any compact
  set `L` in the original complement. Compactness is derived from the
  actual `E.core_proper b` field.
- `Poincare4D.Row4Design.timeOneCompressionWindow_holds` takes the
  original compression/core `Problem` and invokes the accepted
  `globalDiskTransversality_holds`. Its window is attached to the
  projected native time-one immersion, has the entire original
  `CylinderSphere` as its parameter set, and the native lift gives a
  homotopy from the literal compression to the lifted sphere.

## Construction

At each regular source point, the source chart is centered at the
original point and the ambient slot is chosen using `D.atlas.cover`.
The source chart target intersected with the preimage of that ambient
chart source is open. On this domain, the literal read is locally the
composition of the actual source transition, the point-centered
immersion read and the actual ambient transition. The two inverse
identities hold on genuine open overlaps.

A closed disk of half the chosen open disk radius lies inside this
domain. Its image under the original source inverse chart is compact
and contains an open neighborhood of the original point. Its exact
parameter image is the closed disk. `GPLUpdate.extend_near_compact`
extends the literal read. The parameter open is the common domain
intersected with the interior of the extension's agreement set. The
interiors of the resulting pieces cover the given compact set and a
finite subcover becomes the original `Fin`-indexed GPL window. The
window's set field is literally the given set.

## Remaining A9 inputs

These interfaces consume a regular immersion of the literal
compression and geometry on the actual complement ambient. The
time-one interface also consumes the actual `Problem`. For A9 the
remaining supplied data must include the compression immersion,
compatible ambient geometry and the region, fixed set, preparation,
separation and normal-crossing inputs needed to assemble that
`Problem`. The based algebraic intersection statement and
Whitney pairing in `Row3WhitneyDual` still require their own proofs.

## Reproduction

The base is `2c9b5812a2fd01df1857e92c78e07f83994b382a`. The accepted
Global GPL dependency is `64d50996c8d0be50843147f856bf014cdef3446a`.
The receipt verifier checks source and object hashes, lookup paths and
the accepted source and receipt blobs. Use the pinned build runner in
this scope.

```sh
for module in GPLCompactWindowSupply GPLRow4CompressionWindows GPLCompactWindowAudit
do
  python3 environment/build.py --probe "$module" &&
    python3 environment/build.py "$module" || exit 1
done
python3 environment/verify.py
```
