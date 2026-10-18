# Handle collar straightening: independent FINAL PASS

Both complete frozen sources, including every private proof and the nonidentity example, were read independently and freshly compiled. No mathematical blocker or requested source correction was found. The reviewer is an author of neither source and modified no author/reference/canonical file.

| Source | Frozen SHA256 | All compiled | Public census |
| --- | --- | ---: | ---: |
| `HandleCollarStraightening.lean` | `175cdde3343c96ceda39ed6d4c44b42f85cddd26c1ea0896b8c5f38f3afb9e6b` | 76 | 29 |
| `HandleCollarExample.lean` | `920f0697c2e62b812aeb9023e1c6dcb47356e4969e2dc34a775c1d1e03e5540b` | 23 | 3 |

Official Lean 4.35.0 independent session **54243 DONE0**: **fresh2**, both whole-source logs empty, **all99/public32** constants checked by native defining-module ownership and `Lean.collectAxioms`, using only `Classical.choice`, `Quot.sound`, and `propext`. Private/generated constants are included; own axioms and unsafe constants are rejected.

## Actual input and topology

The physical source is `[-1,1] × closedBall(0 : Fin 3→ℝ)4`, and the target is `[-1,1] × (Fin 3→ℝ)`, with their native product/subtype topologies and the finite-function sup norm. `Emb1` consists of actual continuous injective maps, the exact equivalence between input/output attaching-side membership, and pointwise fixation of the entire attaching side. Compact source and Hausdorff target make every such map a closed embedding; this is proved, not supplied as another field.

The boundary condition is the paper's proper-boundary condition. The target's boundary is the pair of side faces, not the transverse norm-four face of the compact source. The separate `sourceBoundary` is the complete ambient four-coordinate source boundary: side modulus one **or** spatial norm four, including all corners. The terminal preserves the **old embedding's values** on this set, not a falsely asserted identity on its transverse face.

The input may mix the side and spatial coordinates. No fibrewise or side-coordinate-preserving hypothesis is introduced.

## Actual conjugation, seam and injectivity

Write

```text
χ(z)=max(0,min(1,7−2‖z‖)),
c_t(z)=1−tχ(z)/2,
j_t(b,z)=(c_t(z)b,z).
```

For unit time, `1/2≤c_t≤1`. Thus division by the width is legitimate. `normalized` uses the actual interval projection to define a continuous total map everywhere; on the active band `|b|≤c_t(z)` the projection is proved to be the literal quotient `b/c_t(z)`.

Inside the band the constructed map is exactly

```text
j_t(e(j_t⁻¹(b,z))).
```

The outside map is the original coordinate inclusion. Crucially, the final `j_t` uses `c_t` at the **output spatial coordinate of `e`**. It does not incorrectly reuse the input width. That is essential for maps mixing coordinates.

At the seam `|b|=c_t(z)`, normalization lands on the original attaching side. The given embedding fixes that side, so its spatial output is exactly `z`; the conjugation therefore equals inclusion at the seam. The native continuous-if-on-a-closed-comparison criterion proves genuine joint continuity in embedding, time, and source point. Currying gives compact-open continuity of the actual family into `Emb1`, rather than only a separately continuous selection.

For injectivity, inner-inner equality is cancelled through the injective output shrink, the original embedding, and the literal normalized quotient. Inner images satisfy the output-band inequality `|b_out|≤c_t(z_out)`. Outer images are unchanged and satisfy the strict opposite inequality. Hence no inner/outer collision is possible, even if the original embedding changes spatial coordinates. Outer-outer injectivity is the literal inclusion's injectivity.

For proper-boundary preservation, output side modulus one in the inner branch forces the original output onto its side boundary. The original proper-boundary condition puts the normalized input on its attaching side, where the already proved seam identity recovers the actual input. The reverse implication uses the pointwise fixed attaching-side formula. This proves the full boundary iff, not merely one direction or fixation of a few endpoints.

## Time endpoints and whole source boundary

At time zero every width is one, so normalization and shrink are literally identity; the new embedding is exactly the original `e`. For the inclusion input, the inner maps cancel and the exterior is inclusion, so the entire family stays inclusion.

At time one, `χ=1` on the **whole closed spatial cube of radius three**, hence width equals `1/2`. Every point with `1/2≤|b|≤1` is either exterior or on the seam. The complete closed attaching-side collar is therefore pointwise identity for all spatial parameters, including its edges and corners.

The actual open parameter neighbourhood `collarNeighborhood` is produced by the compact-open condition that the spatial error on the entire compact source is below `1/4`. It contains the actual inclusion. There is no desired deformation or support certificate in its definition. For a source point of spatial norm four, the input width is one, and the original output spatial norm is greater than `4−1/4=15/4>7/2`; its output width is therefore one as well. Thus the conjugation keeps exactly `e(p)` on the **entire transverse source boundary**, even when `e` changes the side coordinate. Combining this with attaching-side fixation gives the terminal's complete source-boundary equality for every time.

Only spatial displacement is controlled by this neighbourhood; full metric closeness and a side-coordinate estimate are neither assumed nor needed for the claims proved here.

## Genuine nonidentity mixed-coordinate witness

The second source sets `a(z)=clamp(z₀,−1,1)/8` and maps

```text
(b,z) ↦ ((b+a(z))/(1+a(z)b),z).
```

The denominator is uniformly positive. The formula takes the interval to itself, fixes both endpoints, has no extra endpoint preimages, and is injective by cancellation with the positive factor `1−a(z)²`. The spatial coordinate recovers `z`, so this proves full source injectivity, not merely injectivity on each side fibre. Joint continuity is proved by the actual formula.

Its spatial error is zero, so it belongs to the actual parameter neighbourhood. At side zero and spatial point `(1,1,1)`, its side output is `1/8`, whereas inclusion gives zero. The source proves these are different `Emb1` elements. Since the side output depends on a spatial coordinate, this is a genuine non-fibre-preserving input, not just an identity witness or a rebranded fixed-coordinate case.

## Original source and exact scope

The saved original Edwards–Kirby scan's printed **pp.66–67 were actually viewed**, not inferred solely from OCR. `PRIMARY_SOURCE_REVIEW.json` records their exact read-only image/PDF hashes. Proposition3.2 supplies collar straightening; the start of Lemma4.1 on p.67 uses precisely identity on `[1/2,1]B¹×3B³` while preserving the original whole source boundary.

This batch proves that **concrete standard-handle collar first step**, with the required actual compact-open neighbourhood and a nontrivial mixing-coordinate input. It is not a proof of Proposition3.2 in its full arbitrary-manifold and arbitrarily prescribed small support-neighbourhood generality. It also does not yet make the entire `B¹×B³` central handle identity: that requires the subsequent attaching-side-relative periodization/extension construction. No full Lemma4.1, general compact fragmentation, Lees realization, S2, smoothness, or coordinate-flag theorem is claimed.

## Independent loader and hash evidence

The independent `LEAN_PATH` contains only its initially empty own objects and native toolchain/package/reference cache prefixes. Author `development/objects` and `evidence/objects` were removed. Both fresh targets are checked absent from every old prefix and must load from their new nonsymlink independent objects. There are **no external research prerequisites**.

The loader confirms **4,808 actual modules including Init**, of which two are fresh and **4,806 old native modules** are read-only reuse. Recursive actual source headers match the loader set. All source/cache objects and actual loader sidecars, relevant configurations, compiler, runner, author freeze, and the final author verification snapshot are locked: **49,423 before/after hashes are identical**. This is not a rebuild of the native libraries. The author PASS snapshot matches SHA `d13a437825f8918ea2b0d65afb06cc0c3a2a7ff8975775e306915b5aa878f831`.

`verification.json`, `compiled-declarations.json`, `actual-loader.json`, `cache-reuse.json`, before/after hashes and the final review freeze retain the independent evidence. Structured inventory stdout in the loader/census logs is not a source diagnostic; both actual source logs have zero bytes and all invocations have zero warnings/errors.
