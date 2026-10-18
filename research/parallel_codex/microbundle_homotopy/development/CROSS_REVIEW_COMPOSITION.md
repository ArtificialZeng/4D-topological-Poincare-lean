# Scoped independent semantic cross-review: composition and the two-piece lift

Review snapshot: 2026-10-17T18:21:27.303461+00:00.

Both complete files were read, including the private definitions/proofs of `HalfIntervalTriviality`. No mathematical or interface blocker was found at this snapshot. No author source was edited. Exact reviewed source hashes:

- `LocallyFiniteLiftComposition.lean`: `556d2294276fb6a5685ae9224b0b05b455444c0c09d436060ee4e3c897017d9f`.
- `HalfIntervalTriviality.lean`: `ddc8f1e7bec5adfb444ccd3d8cf93a8b0df3fdf3efce1881f7c26cc8d0af1bb8`.

This is an independent semantic review, not a new empty-object/all-declaration kernel gate for these two files. The parent reports their official whole-source compiles as zero-diagnostic. A read-only signature probe importing their existing objects passed official4.35; `CompositionReviewSignatures.log` confirms independent carrier universes (six for the general composition theorem) and the actual closed interval restriction types. No entire library was rescanned or rebuilt. If either source changes, this snapshot does not silently cover the new hash.

## Ordered composition and filtering

`composeBase` and `composeRepresentatives` use the same order: the tail acts first, followed by the head. Each representative composition has its actual valid-intermediate-point source; no representative is extended continuously outside that source.

`composeRepresentatives_filter` proves both validity of the reduced word and equality of the actual value, starting only from validity of the original word. The invariant `q(r_i b)=q b` gives equality of the activity parameter at each valid intermediate image. Thus an inactive head is removed only after proving the corresponding point really belongs to that head's source, exactly where `hfix` applies. An active head retains source validity using the already-proved tail equality. The proof never assumes an identity formula outside a representative's source, nor the reverse implication that any filtered-word source would be an original-word source.

`exists_pasting_of_filtered_words` applies the genuine closed-cover producer to the actual word representatives. Section and projection compatibility are proved using `hbase` only on the relevant closed piece. Fibrewise injectivity is inherited from the actual composed representative. On overlaps both original words have valid sources; each is filtered at the same preserved activity parameter, and the explicit `hword` equality identifies those reduced words. This yields actual pointwise agreement and permits overlap domain `univ`. The common global source and continuous representative are outputs of the earlier pasting producer, not hypotheses.

The finite words, locally finite closed cover, overlap filtered-word equality, and base identification remain stated inputs of this intermediate theorem. The new `LocallyFiniteControlCover` producer supplies the first covering/control data and genuine sorted-active-word equality; the parent's interval/max-function consumer must still instantiate `hbase` and the actual local stages. This file alone does not assert an infinite homotopy lift.

## Lift on an actual closed restriction

`restrictedTotalHomeomorph` identifies the literal subtype pullback over `C` with `ξ.projection⁻¹ C` using the original topology and section. Neither side is replaced by an assumed product and C need not be open.

`exists_piece_lift` applies the proved `liftBaseMap` to the actual restricted germ and to the continuous restricted base map `rC`. Its source is open in the restricted total space. Pulling that source through the real restriction homeomorphism and using `isOpen_induced_iff` produces an ambient-open V. This is a legitimate open lift of the **domain only**; the resulting total-extension G is required and proved continuous only on `ξ.projection⁻¹ C ∩ V`, not on all of V. This distinction matches the actual hypotheses of the pasting theorem and avoids silently assuming an ambient extension of the restricted trivialization.

The section and projection equations use the same pullback points. Fibrewise injectivity recovers the first pullback coordinate from the projected target, then applies the genuine restricted lift's fibrewise injectivity. The fixed-base formula uses the actual `liftBaseMap_eq_self` at a point already proved in its source.

## Two-piece cover and the whole triviality conclusion

`exists_lift_of_closed_retraction_cover` pastes that local lift with the literal identity over C0. On C0∩C1 the given base retraction fixes the base, so the actual local lift fixes the total-space point. Both mixed Bool overlap cases invoke that formula. The map covers r and its entire original representative source over C0 is fixed pointwise; the conclusion is stronger than merely fixing its section.

`isTrivial_of_closed_retraction_cover` uses the produced representative G and actual pullback identities. Pulling G back along the commuting square `id/r` gives an identity-base representative; the Euclidean finite-dimensional local-equivalence theorem supplies a germ equivalence after an actual open restriction. It is not supplied an openness certificate. The composition direction was checked: ξ → pullback(id,ξ) → pullback(r,ξ) → iterated pullback along `i0,r0` → pullback of the trivial C0 microbundle → trivial E B. Both restricted trivializations are real hypotheses of this two-piece statement; no whole trivialization or whole lift is assumed.

The supporting `PullbackBundleMaps` complete source and the needed identity/composition/trivial-product definitions in `MicrobundlePullback` were read to check these directions. `BundleMapLocalEquivalence` was also read through its private chart-image argument: it shrinks near every actual section point and obtains openness from the parametric finite-dimensional invariance-of-domain result. This review does not claim a separate independent fresh gate for those prerequisites, and the frozen `BundleRetractionLift` is this reviewer's own previously verified source rather than an independently reviewed contribution here.

## Literal interval instance and edge cases

`isTrivial_of_two_interval_restrictions` constructs the actual retraction `(a,t)↦(a,min(t,cut))`. The closed pieces are exactly `t≤cut` and `cut≤t`; they cover by totality. The retraction fixes the first, maps the whole base into the first, and maps the second into their actual intersection at the cut. All restrictions are literal subtype pullbacks. The cut may be 0 or 1, and no open extension of either restricted trivialization is assumed.

The stated Euclidean fibre hypotheses are a finite-dimensional real normed space; the base is an arbitrary topological space. The signature probe confirms independent base, fibre and total-space universes. There is no hidden Type0 carrier restriction or boundaryless-base hypothesis.

## Outcome

No repair is requested for the reviewed source snapshot. The mathematically important source-domain, relative-openness, composition-order and fixed-point requirements are present and used. Final acceptance of the integrated Milnor6.9 consumer still requires its actual interval-stage construction and the later frozen whole-batch kernel/all-declaration audit.
