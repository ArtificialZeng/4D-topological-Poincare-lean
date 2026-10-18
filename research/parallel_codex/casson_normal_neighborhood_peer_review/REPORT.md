# Independent review — actual ambient normal neighborhood of the old whole disk

**FINAL PASS.** Independent session **10327** finished exit 0: three whole frozen sources compile with empty diagnostics; the compiled census contains exactly the same **25** public declarations queried in the axiom audit, all using only `propext`, `Classical.choice`, and `Quot.sound`. I read all **561** source lines, including all **10** private helpers, and the necessary previously independently reviewed old-product/enlarged-disk interfaces. No mathematical defect, unwanted geometric premise, source edit, or repair suggestion was found.

Scope is the actual old `GeneratorFiniteSpanningDisk.finiteSpanningDisk sign` in the same actual S3. The final theorem constructs an **open embedding from a genuinely open subset of Euclidean3** that contains every old disk point at the prescribed coordinates `(0,d)`, including the entire original outer edge. This closes the missing ambient-neighborhood issue of the previous unextended closed D2×I embedding. It does not establish the retained original solid-torus coordinate/framing comparison or the full Kirby pair.

## Frozen scope

| Source | Lines fully read | Public | Private |
|---|---:|---:|---:|
| NegativeNormalStrip | 106 | 6 | 3 |
| ExpandedCompressionStrip | 290 | 11 | 4 |
| ActualNormalNeighborhood | 165 | 8 | 3 |
| Total | 561 | 25 | 10 |

All source SHA256 values match `casson_normal_product/extension-source-freeze.json` and the independent `REVIEW_FREEZE.json`:

* NegativeNormalStrip: `5ff151b9f97fd2d3e115a827219ee587168ec5aa7673334409a7f6b895ac149d`.
* ExpandedCompressionStrip: `4c7fb0cff10aaeab2ca082bb97da9b31a9c5591df60063f35c3407e85176431e`.
* ActualNormalNeighborhood: `9ca73f5a4997f3880aaad34f8bc82076cfc7193c8b2627de2059fdccc7b31874`.

## Exact result

`Poincare4D.CassonNormalProduct.exists_actual_normal_neighborhood sign` constructs

```
N : C(normalOpenSource (radius sign), S3),
IsOpenEmbedding N,
∀ d : HandleDisk, ∃ p : normalOpenSource (radius sign),
  p.val = CocoreBall.linearCoordinates (0,(d:Plane)) ∧
  N p = finiteSpanningDisk sign d.
```

The source is an explicit subset of E3, transported through the fixed linear coordinates from

`{a : ℝ | |a| < 1/2 ∧ |2*arctan a| < radius sign/2} × ball(0:Plane) expandedRadius`.

Its openness is proved. Zero lies in the first factor because the ACTUAL radius is positive; the entire closed old disk lies strictly in the second factor because `expandedRadius=33/32>1`. Thus the domain really contains old edge points; no open-neighborhood or disk-standardness certificate is supplied as input. The terminal takes only `sign`.

## Semantic checks

**Negative strip.** It uses exactly `outerMobius (-(t:ℝ)/8) a` on the negative annulus. The actual complete normal disk parameter is retained. Since `t∈[0,1]` and `|a|≤1/2`, its norm is strictly below one. It maps through the already constructed `finiteOuter` into the same S3. Injectivity recovers the outer circle by the genuine original outer-torus embedding, then both Möbius parameters. `action_page_outer_norm` proves that any phase-rotated original page point on this retained marking must have original boundary normal norm; it does not suppose the needed absence of page intersections.

**Full enlarged base and matching.** The old compression source plus the entire negative annulus maps onto the LITERAL enlarged closed disk; surjectivity follows from the exact prior enlarged-disk image equation and its closed embedding. The cross-fiber theorem recovers precisely negative radial time zero and the original complete outer-boundary representative. At that seam the old product's outer Möbius value is its t=0 value, exactly the negative product's t=0 value. This is an equality for all circle and all normal parameters, not merely an endpoint/germ assertion.

**No new cross-time collisions.** All four ordered old/negative branch pairs are treated before claiming global injectivity. An old cap cannot reach the negative annulus by the ORIGINAL tube/collar disjointness. An acted old page cannot reach it because the page normal norm equals `normalRadius` while the negative strip norm is strictly smaller. For the remaining old outer annulus, full Möbius injectivity forces equal transverse time and equality of a nonnegative radial parameter with a nonpositive one, hence both radial times zero; the actual quotient cross-fiber theorem then identifies exactly that seam. Quotient descent and product-quotient continuity yield the genuinely jointly continuous strip over the whole enlarged disk. Compactness and actual injectivity yield its closed embedding.

**Exact zero slice.** `expandedCompressionStrip_zero` checks both original compression and negative-annulus representatives. On the original branch it invokes the previously independently reviewed whole-disk zero identity, and on the added branch it computes `outerMobius t 0=t`. Consequently the zero slice is the same `expandedDisk`, and restriction to `oldInclusion d` is pointwise the old `finiteSpanningDisk sign d`.

**Ambient openness.** `normalSourceParameters` is a concrete continuous injection of the open E3 domain into the compact product-parameter space. Composition with the actually injective expanded strip is continuous and injective into the original S3. The previously independently reviewed `Round7PageChartFromCoordinates.openEmbedding` is the real same-dimension invariance-of-domain theorem and yields `IsOpenEmbedding N`. No local-flatness/product conclusion is assumed to invoke it. There is no claim that an unextended closed D2×I was already open at its edge; the genuine enlarged base is used here.

## Evidence / cache provenance

The independent gate excludes **both** the development `extension-objects/` and the author fresh `extension-evidence/objects/` target objects. All three new sources are rebuilt from an empty `casson_normal_neighborhood_peer_review/evidence/objects/` directory. The prerequisite ten-source original product is selected from our accepted `casson_normal_product_peer_review/evidence/objects/`; the enlarged base is selected from root's accepted `casson_disk_extension_peer_review/evidence/objects/`. Actual selected hashes are checked against those accepted independent records, as are the imported Port/A7/Möbius modules and identified historical old caches.

There are **6,311** actual recursive headers including implicit Init, **6,308** reused old modules, and **54,830** exact source/configuration/cache/loader-sidecar/control hashes unchanged before/after. `cache-reuse.json`, `resolved-real-headers.json`, `hashes-before.json` and `hashes-after.json` record the actual selection. This is fresh checking of the three new modules, not a rebuild or new independent semantic claim for every old library file. The older twelve research prerequisites remain the explicitly identified historical prerequisite whitelist, not newly rebuilt here.

Author source/freeze, old caches, shared environments and proof files were not changed. `evidence/verification.json`, `REVIEW_FREEZE.json`, and `FINAL_ARTIFACT_FREEZE.json` record the result.

## Remaining boundary

This batch genuinely supplies an ambient open neighborhood of the entire original disk with its fixed zero-slice coordinates. Its terminal does not yet state an open-partial-homeomorphism inverse formula or the full preimage of the old disk (these follow from injection plus its displayed zero-slice equality but are not asserted as new proved APIs here). No equality with the entire original retained solid torus, prescribed normal framing, standard Kirby pair, arbitrary Casson handle, or original four-dimensional theorem is claimed. No new global knot/recognition theorem is inferred simply from the word “neighborhood.”
