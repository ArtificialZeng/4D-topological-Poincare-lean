# Independent review: actual horn representative extension

**FINAL PASS**, official Lean4.35.0, independent session2759 exited0. Both complete sources were read, including all private helpers. This reviewer authored neither target; some previously accepted general pasting prerequisites were earlier work of this reviewer and were reused as prerequisites, not relabelled as newly independently proved here. No mathematical correction is requested within the scope below. No author/canonical source or object was changed.

## Frozen inputs and actual gate

* `HornSpatialDeformation.lean`: `bbd6f97deeddff3738775a2021d6d9ab62e73bedc2394da955b1bbc80a375755`.
* `HornRepresentativeExtension.lean`: `36b096c012a4d0dafc37b504f33bfb4108e425114d6c3cad348b5f40c4daa07b`.

The initially empty independent `objects/` freshly compiled both complete targets, with empty source logs. Native module ownership census checked **all109 constants**, private/generated included:33 from the already accepted horn geometry, and **76 from the new representative source**. Nonprivate/noninternal counts are13+**8**. All axiom dependencies lie in `propext`, `Classical.choice`, and `Quot.sound`.

Parsed full source headers and actual Lean loader agree on **6207 modules including Init**. All6205 reused modules resolve to the recorded accepted canonical/reference/native caches; no reused object resolves into an author/research target directory. Both target modules resolve to the fresh independent objects. The sole effective library path is the independently generated complete overlay, eliminating normal-directory/author fallback. The original source hashes, complete loader provenance and **61639** tracked source, object/sidecar, tool and configuration hashes are unchanged before/after. This is a fresh two-source check, not a rebuild of the old canonical/reference/library closure.

The exact verification, runs, complete declaration inventory, cache-reuse manifest, actual loader and before/after hashes are saved alongside this report. The prior standalone horn review is consistent with this fresh combined result.

## Semantic audit

### Genuine original data and overlap topology

The main theorem assumes actual original representatives Psi on `horn × M` and Phi on `simplex × U`, for the literal pullbacks of the same microbundle xi. It assumes compatibility on an **open neighbourhood of the whole overlap section in its actual pullback subtype**. This includes membership in both original representative sources and equality of their physical values. It does not assume an extension, a representative over the later closed union, or a global neighbourhood for that union.

`overlapTotalHomeomorph` is explicitly constructed between the literal overlap pullback and the subset of `simplex × T` with parameter on the horn and physical projection in U. Its forward and inverse retain the physical point and original parameter. `exists_ambient_overlap_germ` then uses the induced subspace topology to produce a genuinely ambient open O whose restriction is exactly the given overlap germ. It does not strengthen relative openness to ambient openness without this restriction; no openness of the horn is assumed.

### Closed-piece representatives and actual source control

The private helpers construct actual pullback/restriction homeomorphisms and representative rebasing maps. Their fibre-injectivity proofs use fixed source base points and retain the physical fibre coordinate. They do **not** require the base retraction or parameter map to be injective.

For a representative over a closed-base piece, `exists_closed_piece_values` produces an ambient open domain containing that piece's entire section. The total value function is required continuous only on the appropriate closed piece intersected with that open domain. Its fallback value outside the piece is not silently asserted globally continuous. Actual original-source membership, projection, section and fibre-injectivity properties are recovered on the precise piece/domain intersection.

`glue_closed_representatives` first derives agreement of the two base maps at the overlap by evaluating the actual representatives on their section and applying the target projection. It builds the continuous base map by true finite closed-cover pasting. It then applies the accepted locally finite microbundle germ-pasting theorem to the actual extracted domains and compatibility neighbourhood. Finally it constructs a second common section neighbourhood and restricts the result. This last step really ensures that **every applicable point of the resulting source is in each original piece's source**, as well as having its original value. It is not just agreement of arbitrary total functions outside their legitimate domains.

### Closed endpoint region and same-physical-point pullback

The main proof uses the actual horn/spatial deformation to choose V,F,D with

```
C contained in V, closure(V) contained in interior(F), F contained in U.
```

The endpoint lies in the closed region `S2=(horn × M) union (simplex × F)`. Its two relative closed pieces genuinely cover S2. Original Psi and Phi are restricted and rebased onto those pieces, and the produced overlap O is used for their compatibility. The actual representative on S2 is obtained from the preceding construction, rather than being a new input certificate.

The endpoint r is continuous into S2 and satisfies `pr_M(r(a))=pr_M(a)` exactly. Rebasing the pasted representative along r keeps the original physical fibre point. On the horn, the deformation fixes the complete parameter/base pair. Over V it does the same because it fixes simplex times closure(V). These two facts give the final original-source membership and exact physical values on the **entire actual output source** in each case.

No claim that all S2 is fixed is needed or made. No spatial movement of M or target microbundle transport is hidden in the endpoint pullback. Fibrewise injectivity, rather than injectivity of r, is the correct property used by the rebasing construction.

## Precise output and limitations

The result is a genuinely constructed base map `f : C(simplex × M,Q)` and a genuine `BundleMapRepresentative` covering f, together with an actual smaller open V containing C. On every output-source point on the horn the value and original source membership agree with Psi; over V they agree with Phi. In particular, evaluating at the section and projecting gives the corresponding original base-map restrictions. It is not a statement that a separately prescribed global base map H, absent from its input, has been retained outside these restrictions.

This is representative-level extension from **already represented compatible horn/spatial data**. It does not yet define the full formal-map germ simplicial sets, derive a single Psi from arbitrary facewise simplicial input, identify the restriction map, or state/prove the complete native Kan/TheoremA packaging. It does not assert an immersion realization, preservation of derivatives of genuine immersion families, Lees TheoremB, or open smoothing. The simplex dimension is positive as in the underlying horn producer; no zero-dimensional horn retraction is silently used.

The compatibility contract is nonvacuous. For eta=xi and the original spatial projection base maps, the accepted literal `pullbackProjectionRepresentative` on both pullbacks has source univ and returns the same physical point. Choosing the overlap germ univ satisfies its compatibility requirements without supplying a desired global extension. The underlying horn source also contains a separately proved actual R4 instance with a parameter point that genuinely moves.

Within that exact scope the source closes the actual closed-cover representative assembly, and no repairs are needed.
