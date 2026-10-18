# Whole corrected solid torus in the actual normal neighborhood

This is the next concrete consumer of the independently reviewed 10-source normal product and 3-source enlarged-disk neighborhood. The three new proof bodies are frozen in `torus-source-freeze.json`. Their direct official Lean 4.35 checks have empty diagnostics. The fresh author kernel/public-declaration gate is recorded in `torus-evidence/verification.json`; numerical completion is appended below only after that gate ends.

The actual finite one-kink sign family is `sign : Fin 1 → Bool`. The same original cancelled sphere, disk `finiteSpanningDisk sign`, and full retained torus `finiteOuter sign` are used throughout. Nothing is inferred from equality only on a center circle.

## What the three sources prove

1. `OuterNormalCoordinates.lean`: on any prescribed open complex neighborhood V of zero, construct a continuous injective map C from the ENTIRE original closed normal disk, C(0)=0, and k>0, k≤1, such that
   `M(Re(Cw), Im(Cw)) = (k / normalRadius) • w`.
   Both Re(Cw) and Im(Cw) satisfy strict actual neighborhood bounds. This is a real inverse construction: restrict the already proved jointly injective Möbius map to a sufficiently small closed disk, obtain its actual inverse on its image, use invariance of domain to find a whole small target disk, and then restrict that inverse to the scaled original closed normal disk. No inverse/product existence is assumed.

2. `MarkedNormalTorus.lean`: construct ONE actual open neighborhood map N, preserving every old disk parameter at time zero. N is chosen BEFORE the quantifier over V. For every such V, produce k, C and a continuous map J on the ENTIRE old outer torus with
   `J(z,w) = linearCoordinates (Im(Cw), ((1 - Re(Cw)/4)/3) • z)`
   and
   `N(J(z,w)) = finiteOuter sign (z, surfacePhase(z) * (k • w))`.
   The formula includes the complete closed normal disk, its rim, and all longitudes. For Re(Cw)≥0 the proof descends through the actual old positive outer-annulus representative of the compression quotient; for Re(Cw)<0 it uses the actual negative annulus of the enlarged disk, with parameter `-8*Re(Cw)`. At Re(Cw)=0 these are the same actual seam. Thus this is not an arbitrary normal-neighborhood map fitted afterwards to a required marking.

3. `CorrectedTorusCoordinates.lean`: prove that the actual finite corrected marking phase equals the exact page phase. It uses the genuine `surfacePhase_outer` pointwise power formula, the true Fin 1 correction sum, the actual finite-to-global base scaling 8→3, and the complete `markingTwist_normal` formula. Then consume the independently reviewed ambient torus-shrinking homeomorphism A. For every original finite closed solid-torus parameter p,
   `A(finiteOuter sign (outerCoordinates(markingTwist sign p))) = N(L p)`.
   Here L has the same displayed J formula, with `z = (outerCoordinates p).1`; its two transverse coordinates depend ONLY on the original normal parameter p.2, with no longitude dependence. The existing `finiteOuter_original_corrected_mark` identifies the left marking, at every parameter, with the actual parent inclusion followed by the actual filled-ball coordinates.

## Why the order of quantifiers matters

The same N is fixed outside `∀ V`. One can therefore apply a whole-chart construction to N, choose its actual time radius and three-ball bound, then choose a sufficiently small V and obtain the whole torus in that SAME chart. We do not assume that membership in `normalTimeRegion` alone puts a torus in an arbitrary previously chosen straightening ball.

## Verified scope and remaining consumption

The new conclusion is a full solid-torus, longitude-independent normal-coordinate comparison for the actual one-kink corrected marking, after a genuine same-sphere ambient shrinking homeomorphism. It supplies the missing marking contract beyond the old zero-slice product. Root's separate `NormalWholeChart` consumer constructs the same-sphere straightening and its full cell formula; this batch does not silently replace that remaining composition by a center-circle or range assertion.

This is not yet a theorem about arbitrary finite-kink cancellation, an arbitrary Casson handle relative pair, or the original complete four-dimensional recognition goal. Nor does it identify the old weakly specified chosen tube with the explicit tube. All dependencies remain their actual frozen maps.

## Reproducibility

- Direct checks: `OuterNormalCoordinates.direct.log`, `MarkedNormalTorus.direct.log`, `CorrectedTorusCoordinates.direct.log`.
- Fresh author gate: `verify_torus.py`, with new `torus-evidence/objects`; no new author development objects are selected.
- Accepted dependencies: the independent normal-product 10, enlarged-neighborhood 3, expanded-disk 3, outer-shrink 4, and prior reviewed pages/ports and Möbius sources. Selected cache targets and all loader sidecars are individually hashed and matched to previous accepted evidence.
- Actual recursive source headers include implicit Init; before/after hashes also cover the selected configs, source manifests, and checker.
- Public declarations are enumerated from the compiled environment, including any generated public declarations, then each is queried for axioms.

The full original theorem remains unfinished.

## Final author gate

Session 96822 completed with exit 0 and `pass=true`.

- Fresh complete sources: **3**, all with **zero diagnostic bytes and zero warnings**.
- Compiled public inventory: **5**, all queried; **13** private helpers compiled in their whole sources.
- Axioms: exactly the allowed standard set `Classical.choice`, `Quot.sound`, `propext`.
- Actual recursive headers: **6,317**, including implicit Init.
- Tracked source, selected cache/sidecar, provenance, tool, and configuration hashes: **54,848**, all identical before/after.
- Frozen source SHA256s:
  - `OuterNormalCoordinates.lean`: `13b2575fc0b05dabea7ba3d1842f9c8e317ceb220c907a3a1ca503214fdcd942`
  - `MarkedNormalTorus.lean`: `3c032ce0a72726f422e19df4a11cef1b996ec1199a6ad3e42c6da389c3486a70`
  - `CorrectedTorusCoordinates.lean`: `e001ef7e7cec5f149c79a37d9bd150d6b5f5a12af4c3204059b1ccd36110bb5d`

This is an author gate; independent review of these three new sources is still separate. The 13 earlier normal-product/neighborhood sources and all other frozen source bodies were unchanged.
