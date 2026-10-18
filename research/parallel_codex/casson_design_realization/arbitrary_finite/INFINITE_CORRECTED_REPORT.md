# Actual infinite corrected block union

AUTHOR FINAL PASS, 2026-10-18. The three new complete sources are frozen:
`InfiniteCorrectedBlockCover` (140 lines), `InfiniteCorrectedBlockRelation` (119), `InfiniteCorrectedBlockQuotient` (132). Total391 lines. No old frozen or canonical source was changed.

## Exact actual output

Namespace `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected`.

```lean
homeomorph (T : LevelTree) : BlockUnion T ≃ₜ Complement T
```

`Complement T` is the original `RootHandle T` minus the entire literal `actualRegions T` cap limit. `BlockUnion T` is the native quotient of `BlockSum T := Σ a : (Σ d,Vertex T d), FiniteKinkPlumbing.Space (T.sign a.1 a.2)` by `Relation.EqvGen (Edge T)`. `Edge` is independently defined by precisely each original corrected child outer mark and its original explicit parent attachment, for every entire `OuterTorus` parameter. It is **not** defined as a map kernel. `evaluation_eq_iff_generated` proves both implications relating that pre-existing generated equivalence to the actual evaluation map.

The only geometric input of `homeomorph` is the existing arbitrary `LevelTree`; no complement homeomorphism, region certificate, final-topology condition, zero-framing field, shrinking or singleton limit hypothesis appears. Arbitrary widths, node kink counts and signs, including terminal vertices, are allowed.

`homeomorph_block` fixes every original point of every original signed block by its exact `nodeBlock` formula. `homeomorph_root_outer` preserves the original root longitude and every complex closed normal parameter. `nodeEmbedding_occurrence` and `homeomorph_window_occurrence` genuinely consume the previously accepted finite-window occurrence and coordinate formulas, identifying them with these exact infinite block points.

## Proof, including the infinite topology

1. `block_ne_two_caps` uses full parent/cap overlap, whole attaching trace and cap injectivity to recover the child point as an original outer point. The latter cannot lie in any next child cap. Thus every whole depth-d block misses **all** depth-(d+2) cap regions; no part of an original block is hidden in the end continuum.
2. The actual finite layer cover gives surjectivity onto the complement. At a point outside the limit a finite level region union misses that point. Its complement is an actual open neighbourhood, and nesting excludes all later-level blocks. The finite number of preceding vertices proves `locallyFinite_blocks` for the actual full block images. Each image is closed and its source original block is compact.
3. `adjacent_block_equal_iff` recovers the entire original seam parameter and both original representatives. Equality of blocks can only occur at the same depth or adjacent depths: depth difference at least two contradicts the two-level exclusion; separate branches contradict actual same-level region disjointness. Same-block injectivity, the adjacent formula and these exclusions prove that every equality lies in the **original generated edge equivalence**. The converse is genuine quotient coherence.
4. The whole sigma evaluation is a continuous **closed surjection**: the image of a closed sigma subset is a locally finite union of compact closed block images. Hence it is a quotient map. The native quotient factor is bijective by the exact-fibre theorem and itself a quotient map. This constructs the actual homeomorphism; the proof does not infer a homeomorphism merely from a noncompact continuous bijection.

The four next obligations identified in NEXT_INFINITE_CONSUMER.md are thus now proved for this exact explicit/corrected block model.

## Honest remaining scope

The construction retains all physical boundary and complete closed normal rims. It does not perform the later Casson physical-boundary deletion or assert that an untrimmed block union is a Casson handle. It never uses the capped-window expansion as an unfilled tower inclusion. No historical weakly chosen tube comparison is required or asserted.

The actual finite marked-pair calibration, actual cap regions, finite-window consistency and this infinite quotient comparison are now proved. The relative smooth preferred-framing/ramified Whitehead-link and standard-slice certification in Freedman printed pp394–395 is not supplied by these topological statements. Neither mitosis/reembedding/engulfing nor design/shrinking, a final ball quotient, Casson standardness, DET or recognition is claimed. The cap limit is the **entire** possibly nondegenerate continuum set; it has not been assumed to consist of singleton branches.

## Complete author check and exact cache scope

Official Lean4.35.0, session43100 DONE0. Fresh3 complete sources in a new empty objects directory, each zero diagnostic bytes. Native defining-module census plus `collectAxioms` checked **all51 compiled declarations /43 public**, including generated and private declarations. Counts are Cover19/16, Relation12/11, Quotient20/16 (all/public). All dependencies are contained in `propext`, `Classical.choice`, `Quot.sound`.

**6886 actual loader modules** were recorded and **14 scoped hashes** were unchanged. All three new targets resolve to this gate's fresh objects; normal/development target fallback is excluded. Reused objects are the independently accepted actual-tree and finite-window targets and the accepted complete native dependency overlay. These are read-only old caches, not freshly rebuilt or newly independently audited by this author gate. The exact direct prerequisite source/object hashes and selected/resolved loader paths are saved.

Final SHA256:

* Cover: `342730223d2eabdc20de1654d992a08540c843b7a1af6a71ca455d603d2a2dfe`
* Relation: `70922a22ba725c9d668108e88033d4d9690cae764f2659c3673b1ad2307b4cac`
* Quotient: `702728bdcb84fdf72a0913a4482e2ba12b6359c26f8dcd48679e2615eda4f23a`

Source order/hashes: `infinite-corrected-source-freeze.json`. Final complete evidence: `infinite-corrected-author-evidence/verification.json` and adjacent runner, environment, logs, census, loader map and hash snapshots. Independent review of these three new sources is pending. No process is live.
