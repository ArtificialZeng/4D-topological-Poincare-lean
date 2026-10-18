# Actual whole marked compression disk and finite-filled consumer

## Proved endpoint and exact scope

The 28 sources frozen by `GeneratorWholeDisk-freeze.json` prove a homeomorphism of the **entire original capped compression quotient** to the genuine closed unit complex disk. The same original S3 embedding then produces a closed embedded spanning disk for the original outer center in the actual finite one-kink explicit-tube/zero-child filling. Both signs are quantified. The endpoint retains every original outer-circle parameter.

The two terminal modules are:

- `GeneratorWholeCompressionDisk.lean`, SHA `eb22dc7b66ef0e589bf37155503d8bbbaef6c8899106e9a76a3cf05b741400eb`.
- `GeneratorFiniteSpanningDisk.lean`, SHA `e7c9bb7881a097716fc66be81d6ff1261077b642a7bcb049d9ef05496ab4a4a5`.

The finite terminal is

```lean
GeneratorFiniteSpanningDisk.finiteSpanningDisk sign :
  C(HandleDisk, sphere (0 : StandardKirbyReference.E4) 1)
```

with `isClosedEmbedding_finiteSpanningDisk sign` and the pointwise equation

```lean
(finiteSpanningDisk sign (finiteCircleParameter z) : E4) =
  (GeneratorCompressionSphere.finiteBallCoordinates sign
    (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteKinkPlumbing.outerMark sign
        (z, GlobalPlumbingCore.normalZero))) : E4)
```

for **every** `sign : Fin 1 → Bool` and `z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)`. The literal disk parameter is proved to be `z / 8` (`finiteCircleParameter_value`). This uses the existing actual filled-space homeomorphism and its outer-mark-preserving relative radius change; it does not replace the curve by a homotopic or homologous representative.

## Whole-source recognition, rather than a local or abstract disk

1. The actual cut-local piece is a closed disk with the entire four original port/seam arcs. Gluing its two entire actual cap disks along the original upper semicircles gives the actual central disk.
2. In the actual outside base plane, the two entire hole disks plus the entire narrow ribbon form a literal compact disk `N`. Its whole frontier is the four explicitly parametrized outside arcs.
3. `GeneratorCentralFilledDisk.centralToFilledDisk` maps the **entire** central disk homeomorphically onto this literal `N`. A proved ambient planar extension matches all four original arc parameters; Jordan inside/closure transport establishes equality on the whole disks.
4. `GeneratorCompressionPieceFibers.central_eq_outside_iff` proves the complete central/outside intersection, including every endpoint, as exactly those four marked arcs. The proof descends through the original quotients and uses the actual full tube injectivity; an intersection-germ assumption is not used.
5. `GeneratorCompressionOuterPieces` includes the original whole outer annulus. It proves complete coverage of the original kept surface and original compression, central/outer disjointness, and the exact outside/outer fibres.
6. `GeneratorCompressionDiskRecognition.planePieces_eq_iff` checks all nine branch combinations for the sum of central, outside, and outer pieces. These are precisely the fibres of the original quotient. No unnamed component is discarded.
7. `GeneratorWholeCompressionDisk.diskPlane` descends that map through the actual compact quotient. Its range is exactly `closedBall (0 : Plane) 4`; it is injective. Scaling by `1/4` gives `compressionHomeomorph` to `HandleDisk`.
8. On the original radius-three outer circle, the same homeomorphism is exactly `z / 3`. Composing its inverse with the earlier actual S3 closed embedding gives the same-curve spanning disk. The finite transport changes the source outer radius from eight to three, and hence the final marked disk parameter is exactly `z / 8`.

`GeneratorCompressionOuterPieces.kept_cases` and `compression_cases`, together with `range_planePieces`, are the full cover checks. `planePieces_eq_iff` is the full fibre check. The disk recognition is not inferred only from Euler characteristic, a surface-classification claim, or boundary range equality.

## Which hypotheses remain, and which are actually discharged?

The generic disk theorem quantifies a real radius `r` and assumes:

- `0 < r`;
- `r < Real.pi`;
- `r < ExplicitProtectedTube.radius negative`;
- `r ≤ GeneratorOutsideRibbon.radius` (the `hstrip` hypothesis).

The **actual finite consumer has none of these as inputs**. For `δ = FiniteSingleCancellation.tubeRadius sign`, it uses the already proved actual relative radius change and sets

```lean
r = GeneratorRadiusChange.smallRadius δ
  = min δ GeneratorOutsideRibbon.radius / 2
```

`smallRadius_pos`, `smallRadius_lt`, and `smallRadius_lt_ribbon` discharge positivity, the protected-tube bound, and `hstrip`. `smallRadius_lt_pi` is proved from the actual finite tube bound, protected width, local gap and the numerical gap bound. The earlier `finiteToSmallFilled_outerMark` fixes the **entire** original outer marking under this radius change. Thus the finite disk's strip, chart-domain and radius conditions are construction facts, not added geometric assumptions.

## Verification and frozen-source provenance

All 28 complete sources passed direct official Lean 4.35.0 checks with empty diagnostic logs (`direct_<module>.log`). The historical 22 saved source hashes are unchanged. The six added sources are CentralFilledDisk, CompressionPieceFibers, CompressionOuterPieces, CompressionDiskRecognition, WholeCompressionDisk and FiniteSpanningDisk.

The reproducible author checker is `check_generator_whole_disk.py`. It compiles **all 28 complete sources into fresh own objects**, then queries all **426 explicit public declarations** (including named instances, abbreviations, and the `Quad` structure) plus its **14 public projections**. It hashes the actual recursive header-resolved import closure, package/canonical configurations, freeze manifest and checker before and after. Frozen earlier raw modules are recorded dependencies; this gate does not claim to freshly rebuild them. **FINAL author PASS** is recorded in `generator_whole_disk_evidence/verification.json`: all 28 fresh whole sources have empty diagnostics; all 440 queries use only `propext`, `Classical.choice`, and `Quot.sound`; 6,130 actual import-header sources / 6,168 tracked hashes are unchanged; forbidden tokens and unresolved imports are empty. Session 2708 completed with exit 0. Independent peer review and canonical integration are separate stages.

Reproduce from the project root:

```text
python3 research/core_framed_tube_bridge/check_generator_whole_disk.py
```

The final object directory is `generator_whole_disk_objects`; `generator_whole_disk_evidence/AxiomAudit.lean` lists every query. The direct finite-consumer check completed with exit 0 in session 80022. No canonical, reference, configuration, `sources/`, or delivery ZIP file was edited. The abandoned `GeneratorOutsideAnnulus.lean.draft` and failed reference JordanAnnulus build are outside this proof closure.

## Residual relative geometry — explicitly not claimed

This endpoint is a **closed embedded disk in the actual S3 with its full original center-circle parameter**. It does not yet prove:

- local flatness / an ambient product neighborhood of this entire disk, including its glued seams and boundary;
- a same-S3 ambient homeomorphism straightening this disk and the original outer curve with a specified normal collar;
- the full marked equation on every point `(z,w)` of the original outer solid torus, under an independent Kirby zero-framing reference;
- identification of the derived correction integer with that relative Kirby normal marking;
- a marked finite handle cancellation for arbitrary kink count, arbitrary Casson standardness, or the original 4D recognition endpoint.

In particular the proved equation is for `(z, normalZero)`. It is not promoted to equality for all normal-disk parameters. A closed embedded spanning disk alone is not used here as an unproved local-flatness or ambient-unknot theorem. The next precise geometric obligation is an actual ambient/product comparison controlling this disk's collar and then **all** original normal parameters; a desired relative homeomorphism or framing equality has not been inserted as a structure field.
