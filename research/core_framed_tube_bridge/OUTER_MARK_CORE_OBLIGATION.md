# Remaining actual outer-mark cancellation obligation

The object here is the **explicit** `CoreFramedTubeBridge.CorrectedNext`, not the older chosen-tube tower. Its zero-child Fin-1 specialization is `FiniteSingleCancellation.Filled sign`.

## Already consumed actual geometry

- `FiniteSingleGlobal.lean:236,265`: the full finite parent is homeomorphic to the original global parent; the whole CommonSpace map and every parameter of its explicit closed solid torus are preserved.
- `FiniteSingleCancellation.lean:141,166,196` (in `research/core_reference_cancellation`): the entire corrected outer marking transports to the global outer marking with its actual normal twist; the full attachment quotient is identified with the actual single-kink filling, and this is a closed B4. These are unmarked cancellation statements. They do not identify the cancelled outer knot.
- `GeneratorOutsideSurface.lean:60`: an actual continuous real correction is prescribed simultaneously on the complete embedded Gamma ribbon, both full hole circles, and the entire outer circle; the extension is proved through the compact quotient and Tietze.
- `GeneratorOutsideSurface.outsideSurface` is an actual closed embedding of the **entire** outside pair of pants into the same `BoundarySpace negative`.
- `outsideSurface_ribbon` keeps every parameter of the chosen closed real Gamma ribbon and equals the literal `outsideFamily`.
- `surfacePhase_port` gives the exact Hopf-annulus phase on both complete hole circles, with the signed sheet interchange checked.
- `surfacePhase_outer` / `outsideSurface_outer` give the exact outer normal direction `phase(z)^(-2 epsilon)`, including the second sign. This is an exact formula, not merely a winding equality. The index correction alone was not used as an unknot certificate.

The four Generator* sources have an expedited author gate: fresh own objects, complete own source diagnostics, every public axiom query, and own source before/after hashes. No recursive header/config hash gate or independent peer is claimed for this new partial batch. See `generator_surface_evidence/verification.json`.

## The exact whole-parameter target still unproved

For `sign : Fin 1 -> Bool`, the strong one-kink target is

```lean
∃ h : FiniteSingleCancellation.Filled sign ≃ₜ
    (closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1) ×
      closedBall (0 : Plane) GlobalSelfPlumbing.normalRadius),
  ∀ a : FiniteKinkPorts.OuterTorus 1,
    h (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteCorrectedOuterMark.correctedMark sign a)) =
      (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2)
```

This is a target, **not a hypothesis, theorem, axiom, or new structure field**. The original uncorrected center is unchanged by `correctedMark`; therefore even its unknottedness must first be proved.

## Actual compression consumer now proved

The fixed-radius/germ mismatch is resolved by `GeneratorRadiusChange.lean`. It constructs a whole-parent ambient homeomorphism supported in the actual larger protected tube and inward collar, fixes **every parameter of the entire outer marking**, and descends to a homeomorphism of the whole actual filled spaces. Its positive real normal scaling introduces no angle rotation. `GeneratorFilledRadiusChange.finiteToSmallFilled` consumes this for the original finite one-kink filling, not for a hypothetical replacement space.

`GeneratorSeifertSurface.lean` descends one surface predicate through all original local/outside port fibers and proves, for every circle parameter and every point of the small closed normal disk,

```
restrictedTube(theta,w) ∈ markedSurfaceSet ↔ w.im = 0.
```

The added full outer radial-normal annulus avoids the entire protected tube, so there are no unexamined outer-annulus intersections.

`GeneratorCompression.lean` constructs the actual compact adjunction obtained by removing the open tube trace and attaching the two actual child disks at normal values ±rho. It proves all within-piece injectivity and the **complete** cross-fiber classification, and hence `isClosedEmbedding_compressionMap` into the same actual filled space.

`GeneratorCompressionBoundary.lean` uses the real physical half-space charts and invariance of domain to rule out an actual parent-boundary point becoming ambient interior under a whole-parent E4 embedding. Applied to the actual cancellation coordinates, every retained parent point is on the outer/normal boundary of the cancelled bidisk. Its attaching-face interior is excluded by the exact whole-tube formula, not by a new boundary hypothesis.

`GeneratorCompressionSphere.lean` proves the complete capped compression lies in the actual cancelled S3 and gives its closed embedding `sphereCompression`. The finite consumer `finiteSphereCompression` uses `finiteBallCoordinates : FiniteSingleCancellation.Filled sign ≃ₜ closedBall (0:E4) 1`; `finiteSphereCompression_originalOuterBoundary` retains **each original zero-normal outer-circle parameter** in this actual finite filled space.

These six new consumer sources passed an expedited author gate: six fresh own objects, complete source checks with empty diagnostics, all 115 public declarations with only `propext`, `Classical.choice`, and `Quot.sound`, no forbidden proof placeholders, and unchanged own source hashes. Evidence: `generator_compression_evidence/verification.json`; freeze: `GeneratorCompression-freeze.json`. No independent peer or recursive import/config hash gate is claimed for this batch. Canonical and references are unchanged.

## One remaining geometric recognition obligation

The source `FiniteCompression sign` is the **concretely constructed compact capped adjunction**. It has not yet been proved to be a disk. The remaining required theorem is a real homeomorphism

```
closedBall (0:Plane) 1 ≃ₜ FiniteCompression sign
```

whose full unit-circle boundary is `finiteOriginalOuterBoundary sign` up to an actual circle homeomorphism (and hence up to an Alexander extension retaining the desired parameter).

Geometrically this is the outside pair of pants cut along the actual whole Gamma strip, joined to the local Hopf annulus cut along the same whole generator strip, and capped with the two complete child disks. The identification must be proved from these actual pieces and their complete seam maps. An abstract disk-recognition field, a center-circle calculation, a van Kampen conclusion, or an unmarked B4 cancellation does not supply it.

Once that marked D2 recognition is established, the already proved `finiteSphereCompression` embeds that disk in the **actual S3 boundary** with the original outer-center knot as its boundary. Thus the former separate boundary-location gap is now closed; the missing result is the marked source-disk recognition. Neither the outer unknot conclusion nor the stronger entire corrected outer-torus standardization is currently asserted.


A further separately checked recognition step is in `GeneratorCompressionDisk.lean`: `localAnnulusHomeomorph` identifies the **entire** actual local surface-condition piece with `Icc (-gap) gap × Circle`, including both full port circles and the middle cross corner. `annulusMap_ribbon` gives the exact position of every point of the actual local strip under that same homeomorphism, including the bent negative-plumbing arc. This is only one whole-piece input to the remaining disk gluing; the capped source is still not identified with D2. Its separate expedited evidence is `generator_disk_piece_evidence/verification.json`, and its separate manifest explicitly says partial recognition. No new ambient-local-flatness or whole-torus standardization theorem is claimed.
