# Older actual compression chain: reuse audit

**Substantial duplicated work is present.** The older chain already has exact small-tube/page intersection, the outer radial annulus, actual capped compression in the cancelled S3, a homeomorphism of its **entire source to D2**, and a finite consumer for the **same original `FiniteSingleCancellation.Filled sign`**. Its genuine residual gap is ambient local flatness/product-neighborhood control and the whole solid-torus comparison. It is not missing disk-source recognition or blocked merely by changing the filling radius.

This is a short read-only statement/proof/evidence audit. **No source was edited or compiled and no new Lean theorem or independent kernel PASS is claimed.** No live round-five or new outer-annulus branch was read. The findings were sent to root as soon as the actual terminal and radius-change formulas were identified.

## 1. Exact decisive existing statements

All names below lie under `Poincare4D.CoreFramedTubeBridge`.

**Whole actual tube intersection.** [GeneratorSeifertSurface.lean:233](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorSeifertSurface.lean:233) states, with `{r : ℝ}`:

```lean
restrictedTube_mem_surfaceSet_iff (negative : Bool)
  (hr : r < ExplicitProtectedTube.radius negative)
  (hstrip : r ≤ GeneratorOutsideRibbon.radius)
  (p : loopCircle × closedBall (0 : Plane) r) :
  GeneratorRadiusChange.restrictedTube negative hr p ∈ surfaceSet negative
    ↔ (p.2 : Plane).im = 0
```

This covers the full longitude, closed transverse disk, both periodic joins and both physical port cases. `condition_port_iff` at line 78 first makes the local/outside condition compatible on the **whole original port solid tori**; the local, outside and periodic family iff results at lines 151, 190 and 219 establish the displayed result. Its small-width conditions are real numerical/domain restrictions, not a desired intersection conclusion disguised as a field.

**The original zero-normal outer boundary is already attached.** `outerAnnulus` at [line 298](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorSeifertSurface.lean:298) is the actual map

```text
(z,t) ↦ outerMark negative (z, t • (normalRadius • surfacePhase negative (outerBase z))).
```

`outerAnnulus_zero` and `outerAnnulus_one` identify its ends pointwise with the original outer center and outside graph. `markedSurfaceSet` includes this whole annulus. `restrictedTube_mem_markedSurfaceSet_iff` at line 356 proves the same exact real-normal criterion after adding it, because the full protected tube avoids the outer collar. Moreover the older outside construction prescribes the outer phase simultaneously with the ports and ribbon (`GeneratorOutsideSurface.exists_marked_real_correction`, line 60); A4's arbitrary outer phase is not silently identified with this one.

**Actual cap gluing and whole-source embedding.** [GeneratorCompression.lean:172](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorCompression.lean:172) defines

```lean
Compression negative hr hr0 hstrip :=
  AdjunctionSpace capAttach (keptAttach negative hr hr0 hstrip)
```

Here `keptSet` removes the actual **open** solid-torus trace from the actual marked surface, retaining the two normal endpoints ±r. `capMap` uses the actual child disk at those ±r points. `cap_eq_kept_iff` at line 154 proves all cross fibers, and `isClosedEmbedding_compressionMap` at line 205 proves

```lean
IsClosedEmbedding (compressionMap negative hr hr0 hstrip)
```

into `GeneratorRadiusChange.Filled negative hr`, the actual restricted-tube adjunction. `GeneratorCompressionSphere.compression_mem_sphere` (line 145) puts **every** source point on the Euclidean sphere under its actual cancellation homeomorphism. `sphereCompression` and `isClosedEmbedding_sphereCompression` are the resulting S3-valued whole-source map and embedding, not merely a map into B4's interior.

**The entire compression source really is a disk.** [GeneratorWholeCompressionDisk.lean:124](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorWholeCompressionDisk.lean:124) provides the actual homeomorphism

```lean
compressionHomeomorph (negative : Bool) (hr0 : 0 < r) (hrpi : r < Real.pi)
  (hr : r < ExplicitProtectedTube.radius negative)
  (hstrip : r ≤ GeneratorOutsideRibbon.radius) :
  GeneratorCompression.Compression negative hr hr0 hstrip ≃ₜ HandleDisk
```

This is not inferred from Euler characteristic or the name `Compression`. `GeneratorCompressionOuterPieces.kept_cases`/`compression_cases` cover the **whole** original kept surface/compression, including its outer annulus. `GeneratorCompressionDiskRecognition.planePieces_eq_iff` (line 160) proves all nine branch-pair fiber equivalences for the central, outside and outer pieces. The whole quotient descends to an injective `diskPlane` whose range is exactly `closedBall 0 4`, then is rescaled by 1/4. The original radius-three outer parameter is exactly z/3 under `compressionHomeomorph_originalOuterBoundary`.

## 2. Radius change does not invalidate reuse in the original Filled model

[GeneratorRadiusChange.lean:323](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorRadiusChange.lean:323) constructs a **whole-parent** homeomorphism, using the actual inward ambient tube chart and compactly supported extension. It fixes **every parameter** of the retained outer marking. `parentHomeomorph_tube` at line 365 sends the full radius-δ disk to the full radius-ρ disk by the positive real disk scale ρ/δ, with no angular twist. `filledHomeomorph` at line 407 descends this together with the actual child disk scale to a homeomorphism of the two complete filled adjunctions. Its whole-parent, whole-child and outer-mark formulas are proved.

The selected small radius is

```lean
smallRadius δ := min δ GeneratorOutsideRibbon.radius / 2.
```

Positivity and both strict bounds are proved. [GeneratorFilledRadiusChange.lean:26](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorFilledRadiusChange.lean:26) constructs

```text
finiteToSmallFilled sign :
  FiniteSingleCancellation.Filled sign ≃ₜ
  SingleKinkCancellation.RestrictedFilled (sign 0) [the actual small-radius bound].
```

`finiteToSmallFilled_outerMark` (line 38) retains every original `(z,w)` parameter, apart from the already known radius-eight-to-three base coordinates. `finiteToSmallFilled_correctedMark` (line 60) retains the complete corrected marking with its actual twist. These are quotient homeomorphisms and full formulas; they do not relabel small interior caps as boundary caps in the original child. Under the actual child scaling, its old boundary ±δ becomes the new boundary ±ρ.

Thus the small-radius proof may be transported to the original Filled space without an unproved parent extension or marking hypothesis. A4 deliberately avoided this route, but the stronger whole-parent extension and filled descent already exist here.

## 3. Finite terminal: same original Filled, with a different chosen B4 coordinate

[GeneratorFiniteSpanningDisk.lean:27](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorFiniteSpanningDisk.lean:27) gives

```lean
finiteCompressionHomeomorph (sign : Fin 1 → Bool) : FiniteCompression sign ≃ₜ HandleDisk
finiteSpanningDisk (sign : Fin 1 → Bool) : C(HandleDisk, sphere (0 : E4) 1)
isClosedEmbedding_finiteSpanningDisk sign : IsClosedEmbedding (finiteSpanningDisk sign)
```

All generic positivity, width and ribbon conditions are discharged for this actual model. `smallRadius_lt_pi` is also proved. The finite theorem has **only sign**, not disk existence, local flatness, a desired homeomorphism, or a strip inequality as input.

Its exact marking theorem, line 64, is

```lean
(finiteSpanningDisk sign (finiteCircleParameter z) : E4) =
  (finiteBallCoordinates sign (parentInclusion sign
    FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
    (FiniteKinkPlumbing.outerMark sign (z, GlobalPlumbingCore.normalZero))) : E4)
```

for every original radius-eight z, and `finiteCircleParameter_value` proves the source parameter is **z/8**. This is a pointwise original center-circle statement, not only homotopy or homology.

The coordinate nuance is important: [GeneratorCompressionSphere.lean:245](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_framed_tube_bridge/GeneratorCompressionSphere.lean:245) defines

```text
finiteBallCoordinates = finiteToSmallFilled.trans (cancellationBall at smallRadius).
```

It is not asserted definitionally equal to the earlier `FiniteSingleCancellation.cancellationBall`. Nevertheless its **domain is the same original Filled sign**. Pulling the displayed disk back by its inverse immediately gives an actual closed embedded D2 in that original Filled model with the original outer-center boundary. Therefore the different chosen B4 coordinate is not an obstruction to the existential full-pair target. Requiring this disk's image in a separately fixed B4 coordinate would need an explicit coordinate transport; it must not be called a definitional equality.

## 4. Comparison with A4 and exact remaining geometry

The old surface is not proved equal to A4's newly chosen Tietze page, and their quotient-domain definitions differ. Its exact intersection theorem cannot simply be rewritten as a theorem about A4's arbitrary newly chosen field. But no such equality is needed to use the older disk directly for the full-pair existence problem.

Relative to A4, the older chain already supplies all four items A4 leaves before compression: small-radius exact tube intersection, an outer annulus to the true center, genuine cap compression in the S3 boundary, and entire-source D2 recognition. Re-proving those merely to reach an embedded spanning disk duplicates existing mathematical work. For a direct theorem about A4's exact page, A5 may still need its own intersection equality, but that is not necessary to obtain **some** actual spanning disk for the original curve.

The genuine missing theorem remains **ambient**: local flatness / a two-sided ambient product neighborhood of this specific closed embedded disk, including all quotient seams and its boundary, and then an ambient comparison controlling the **whole original solid-torus neighborhood**. An intrinsic `Compression ≃ D2` and a closed embedding `D2 ↪ S3` do not by themselves prove that neighborhood theorem; wild disks must not be excluded by naming the map a disk. The marking theorem above is restricted to `normalZero`; the full corrected solid-torus range is not thereby standard. The full-torus radius-change formula preserves its parameters, but does not prove it is Kirby zero or unknotted.

The shortest reuse route is to take this existing finite spanning disk as the actual disk object and prove its ambient local-flat/product charts from the already explicit graph, Hopf-band, cap and seam pieces. Then compare its induced boundary collar with the original full outer solid torus. This avoids manufacturing another compression source or another disk-recognition proof. No new desired ambient homeomorphism or framing equality should be inserted as a hypothesis.

## 5. What is actually frozen and checked?

I inspected the actual verification records and matched all their recorded source hashes to the current files:

- `GeneratorSurface-freeze.json` / `generator_surface_evidence/verification.json`: **author PASS, 4 sources / 57 queries**; expedited gate, explicitly no recursive closure/config gate.
- `GeneratorCompression-freeze.json` / `generator_compression_evidence/verification.json`: **author PASS, 6 sources / 115 queries**; includes RadiusChange, FilledRadiusChange, SeifertSurface, Compression, Boundary and Sphere; same expedited scope.
- `GeneratorCompressionDisk-partial-freeze.json` / `generator_disk_piece_evidence/verification.json`: **author PASS, 1 source / 12 queries**, not itself the final whole-source disk theorem.
- `GeneratorWholeDisk-freeze.json` / `generator_whole_disk_evidence/verification.json`: **author FINAL PASS, 28 fresh sources / 426 public declarations + 14 projections = 440 queries**; every complete source has zero diagnostics, only the standard three axioms; 6130 recorded header sources / 6168 tracked hashes stable. The recorded time is **2026-10-17 06:05:27 UTC**, earlier than A4's **11:23:10 UTC** verification.

The 28-source freeze's `status` text still says author gate pending, but its source hashes match the later actual successful verification and final `WHOLE_COMPRESSION_PROGRESS.json`. That stale status label is not a failure of the proof or later gate.

**I did not locate an independent whole-chain peer PASS for these particular old batches.** The old final report itself explicitly separates independent review/canonical integration from the author gate. Existing A4 independent review reused a different thirteen-object old dependency set and did **not** freshly compile or independently review this 39-source surface/compression/disk chain. Neither that cache reuse nor this short read-only audit upgrades these author-only results to an independent PASS. Before reporting the chain as formally accepted, arrange its exact source/provenance independent review; do not replace that missing review by rebuilding the same geometry in new modules.

Decisive unchanged terminal hashes are `GeneratorWholeCompressionDisk.lean = eb22dc7b66ef0e589bf37155503d8bbbaef6c8899106e9a76a3cf05b741400eb` and `GeneratorFiniteSpanningDisk.lean = e7c9bb7881a097716fc66be81d6ff1261077b642a7bcb049d9ef05496ab4a4a5`. No recompilation was performed in this audit. The original theorem remains unproved.
