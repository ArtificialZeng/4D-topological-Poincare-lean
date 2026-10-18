# Independent review: complete compact Connelly collaring

**PASS.** Reviewer: `geometry_replacement`, independent of the author. All six frozen new source bodies were read completely, together with the previously reviewed two foundations, the local full primary Connelly text and the relevant closed-cover/adjunction interfaces. No mathematical defect or required repair was found. No author, canonical, reference, configuration, or prior frozen proof source was edited.

The new source scope is exactly six sources and 45 public declarations:

| Source | Public declarations | SHA256 |
| --- | ---: | --- |
| `ClosedGraphReplacement.lean` | 7 | `e0d15ee8138e0b836adc679a5dd032a9c3795cc54c92cbdc40575ed5a987b2e0` |
| `ExtendedLocalPatch.lean` | 8 | `1061018c1fdda9f60dbac70c8f2de010ef52752a8d8ad175f57aff0acf97488e` |
| `GraphPatchGeometry.lean` | 10 | `5b5df0061d309e3b48d5c0e70e0b62f98d0c5cc151b554d6d4faecc6bf743a64` |
| `LocalGraphMove.lean` | 11 | `2670de85bb5b35e13da65dc5771859ff793154a68ea2fa9e22d8f3d018fa2932` |
| `GraphRegionPush.lean` | 5 | `a17829bddd77dd786a71ad9526946c64987f3e198eb188b3671363846c004c06` |
| `CompactCollaring.lean` | 4 | `5f3a55c5e208d99b5cd800d766d94ad4196b3229669ec5b039dfbba14847e146` |

The separately peer-reviewed `FiberGraphPush` and `CollarExtensionSpace` are fresh prerequisites in this gate, not recounted as new sources or new queries.

## Exact terminal and scope

`exists_compact_collar` proves the compact local-to-global collar theorem. Its hypotheses are compact Hausdorff `X`, compact subspace `B`, and at every `b:B` an actual open neighborhood `U` in `B` with a genuine map from `closure U × I` into `X`. The local map is continuous and injective, fixes the whole zero slice, meets `B` exactly at time zero on the whole closed product, and its initial strip over `U` is open in the whole `X`.

It constructs an actual continuous `c:B×I→X`, proves `IsClosedEmbedding c`, exact original zero marking, full preimage of `B` equal to time zero, and openness in the whole `X` of the initial half-open product image. No global collar, completed GoodPair, desired graph image, finite refinement, Urysohn cutoff, or patch homeomorphism is an input of the terminal. In particular, the new six-source chain removes the completed-GoodPair condition present in the earlier foundation extraction.

This is the compact-`X` case; it does not claim Connelly's full Hausdorff noncompact generality. It is not yet the application to the actual dumbbell exterior: the actual exterior local maps must separately satisfy the stated natural local geometry. No ambient standardness, Kirby framing, or original four-dimensional endpoint follows by itself.

## Complete proof audit

1. **Closed replacement.** The two-piece map on `K union L` is pasted on a genuine finite closed cover. The homeomorphism on `K` and identity on `L` agree on their full overlap. The inverse is separately pasted on `K' union L`, with its own full overlap identity. Both composite inverse identities are proved on all representatives of the two unions. Consequently global injectivity is derived from actual two-sided inverses, not inferred from individual patch injectivity.

2. **Extended local patch.** The local positive collar is pasted to the actual added negative cylinder in `X+`. The seam is fixed by the original zero formula. Equalities between positive and negative representatives are read through the complete actual adjunction collision formula and the local `B iff time zero` condition, forcing both times zero and the same base point. Positive-positive and negative-negative equalities use the actual branch injectivity. Thus the extended whole compact patch is genuinely closedly embedded. The exact added and old representative readouts are used later, rather than assuming an ambient product chart on `X+`.

3. **Whole graph regions and overlap geometry.** The local image plus the unchanged part is proved equal to the entire graph region, including all old `X` points and all added points above the graph. The unchanged part is actually closed because the local initial strip is open in the whole `X`, the original inclusion is closedly embedded, and the exterior added part is closed. A local point on this unchanged part is proved to have base outside `U` or to lie on the top face; the proof handles old and added representatives separately. These are exactly the affine fixed fibers/faces.

4. **Local move and global push.** The local-strip move is conjugate to the explicit increasing affine fiber homeomorphism, with the full base unchanged and both directions explicit. It is conjugated through the proved extended-patch embedding to the full actual local image. Both old-to-new and new-to-old overlaps are fixed; the fixed part for the lowered graph is literally the same set because the cutoff vanishes outside `U`. The closed replacement theorem then gives a true homeomorphism of the complete graph regions. The original whole boundary is read exactly as the new bottom graph, including bases outside the patch closure. Composing the old actual GoodPair homeomorphism with this region homeomorphism derives the next GoodPair and its full image, rather than adding the invariant as a new field.

5. **Finite completion.** Compact Hausdorff `B` is normal. The proof actually shrinks the local open cover to open `V` whose closures lie in the corresponding original `U`, extracts a finite subcover and chooses Urysohn cutoffs equal to one on these closed smaller patches and zero outside `U`. Finset induction applies the proved graph push. A previously lowered height minus one remains minus one under every later cutoff. The finite cover therefore forces the final height to be minus one at every `b:B`. The proved complete-pair extraction supplies the actual collar with the original marking and open initial image. Empty-boundary/empty-finite-cover cases introduce no extra nonemptiness premise.

The formulas and strategy match pages 180–181 of the locally preserved Connelly primary. The source does not import an external collaring assertion as an axiom.

## Independent fresh kernel gate

The independent gate freshly rebuilt both foundation sources and all six new sources in dependency order into this review directory's clean `objects/`. No author or earlier peer object was reused. Official Lean 4.35.0 returned zero for all eight complete source checks, with empty diagnostic logs. All 45 new public declarations were independently enumerated with leading whitespace stripped and queried; their combined axioms are exactly the permitted `propext`, `Classical.choice`, and `Quot.sound`.

All 4,782 actual recursive import-header source hashes and 4,823 tracked source/configuration/freeze/checker/primary-provenance hashes are unchanged before and after. All six new freezes and both prerequisite freezes match. Forbidden-token and unresolved-import checks are empty. `evidence/verification.json` is the terminal record; `evidence/AxiomAudit.lean` contains the complete new public-query list.

Reproduce from the workspace root with `python3 research/connelly_collaring_push_peer_review/verify.py`.
