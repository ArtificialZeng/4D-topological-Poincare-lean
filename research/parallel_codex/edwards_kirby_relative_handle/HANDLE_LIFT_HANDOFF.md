# Actual original Emb1 to bounded relative lift

This batch implements the bounded relative-homeomorphism producer needed by the minimal four-dimensional E–K attaching-side deformation, using the original uncollared Emb1 parameter. All four sources are authored here; their completed author fresh gate is mechanical verification, not nonauthor independent review. The earlier accepted peer caches are reused read-only.

## Exact source and parameter contract

Namespace `EdwardsKirbyRelativeHandle`. The source is `HandleSource = Side × closedBall (0 : Fin 3 → ℝ) 4`, the target is `HandleSpace = Side × (Fin 3 → ℝ)`, and `Side = Icc (-1) 1`. Emb1 consists of continuous injective maps into HandleSpace with the actual equivalence of side-boundary membership and pointwise fixation of both complete sides. The maps may mix the side with spatial coordinates.

`handleEmbeddingNeighborhood` is an actual open neighborhood of the original inclusion in Emb1. Its conditions are produced by compact-open neighborhoods: the whole alpha-cylinder maps into the actual open alpha image; the inverse-conjugated height moves by at most 1/100; and the original entire closed radius2 central handle maps into the spatial norm<3 region. These are proved at the inclusion, rather than assumed of an input family. `handleLiftParameters` is a further actual open restriction, requiring the native torus displacement to lie in the (-1,1) chart uniformly, and the original map to lie in `collarNeighborhood`. Only this latter neighborhood's whole-source spatial-error condition is used; the collar deformation is never invoked in these four sources.

## Actual construction

1. `HandleAlphaThree` inserts the actual planar alpha twice, obtaining an injective open embedding of the interval-times-two-torus into the spatial radius4 cube. Its central radius3 cube has a literal quotient-coordinate inverse. Product with the real side is an open embedding; the side is a spatial output, not an external parameter.
2. `HandleConjugatedFamily` uses the actual image homeomorphism inverse of that product alpha. It constructs the continuous relative cylinder family from the original embedding and proves its exact conjugation equation, injectivity, side fixation, proper-side equivalence, uniform height bound, and inclusion value.
3. `HandleTorusFamily` consumes the accepted relative CylinderPasting/Quotient producer. It constructs a homeomorphism of the side-times-three-torus, jointly continuous with its inverse, fixes both whole sides, and retains the original central handle equation under the literal period-eight covering.
4. `HandleBoundedLift` uses the actual native small AddCircle chart to lift only the three spatial displacements. The side output is the actual side output of the torus homeomorphism. The inverse uses the same torus inverse and subtracts the same small displacement. Their exact inverse identities follow from the covering formulas. Compactness of the whole side-times-torus produces the uniform small-lift parameter neighborhood. No lift or inverse is an input.

## Public downstream API

- `handleLiftOriginal : C(handleLiftParameters, Emb1)` and `isOpenEmbedding_handleLiftOriginal` forget the two open restrictions. `handleLiftOriginal_inclusion` is exact.
- `handleLiftOriginal_spatial_error p x` gives norm<1/4 on the **entire** original radius4 source.
- `handleBoundedLift p : HandleSpace ≃ₜ HandleSpace` is the actual family.
- `continuous_handleBoundedLift` and `continuous_handleBoundedLift_symm` give joint continuity in the same parameter.
- `handleBoundedLift_fixes_sides` and its inverse version fix every point with |b|=1, with no bound on the spatial coordinate.
- `handleBoundedLift_spatial_bound` gives spatial displacement≤1; `handleBoundedLift_dist_bound` gives the full product distance≤2, including the moving real side coordinate.
- `handleBoundedLift_inclusion` is the identity homeomorphism.
- `handleBoundedLift_central p q` gives literal agreement with `(handleLiftOriginal p)` on the **entire closed radius2 handle**. It uses the actual torus central equation plus the independent original spatial error<1/4 to identify the unique real small representative.

The source/target Fin3 norm is the native sup norm. The product distance bound2 is valid for all points; it does not assert that the side displacement is≤1. The lift fixes the full side boundary |b|=1; it does not assert fixation on |b|≥1/2.

## Scope and downstream work

This batch supplies an actual bounded relative family; it does not itself construct the supported Alexander deformation, perform arbitrary-open-Q localization, or assert the original E–K support radii unchanged. Those are separate root-owned consumers. In particular, there is no transverse-only radial compactification: the later accepted operator uses the full four-dimensional radial construction. Original source boundary preservation for the final deformation still has to be verified by that consumer.

## Evidence

The immutable source order and hashes are in `handle-lift-source-freeze.json`. The exact environment is `handle-lift-environment.json`; the empty-overlay runner and results are in `handle-lift-evidence/`. The final author gate, session84278 DONE0, freshly rebuilt all four complete sources with zero diagnostics. The native environment census contains 193 declarations (including private and generated declarations), all with only `propext`, `Classical.choice`, and `Quot.sound`; 61 are public. Module counts are 33/60/31/69 total and 13/22/8/18 public. No target author/development object fallback was possible and the actual loader selected all four fresh objects.

The real import closure has 5565 headers and 5561 reused older objects. The 57624 tracked source/cache/control hashes were equal before and after. These old objects were not rebuilt. Every reused research object additionally matches the exact accepted peer actual-loader object SHA and frozen source SHA; `handle-lift-evidence/prior-peer-provenance-match.json` records the per-module matches. The accepted research prefixes are the existing collar peer `independent/objects`, relative-cylinder peer `relative-cylinder-independent/objects`, and earlier E–K `original-local-independent/objects`. The last prefix is a prior independent mechanical full-chain verification, with its earlier mixed author roles already disclosed in that report. No claim is made that this four-source author gate constitutes a nonauthor semantic audit.

Actual formal-consumer endpoints, all proven without additional certificates, are `handleLiftOriginal`, `isOpenEmbedding_handleLiftOriginal`, `handleLiftOriginal_inclusion`, `handleLiftOriginal_spatial_error`, and `handleBoundedLift_central`. The independent review of this batch is assigned separately to `handle-lift-independent/`.
