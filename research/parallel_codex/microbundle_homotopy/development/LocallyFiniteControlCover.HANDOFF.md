# Locally finite control cover — stable author result

Frozen SHA256: `bbdd578c3ad994bfa43c4355e40f2f634e4f8864d3396e2db5a857c950524fdd`.

Three public declarations in `PunctureSmoothing.MicrobundleHomotopy`:

1. `exists_locallyFinite_control_cover`: for any locally finite family `K : ι → Set A` on a paracompact Hausdorff space, constructs `C : A → Set A`, `F : A → Finset ι`, with C a locally finite closed cover and `(K i ∩ C a).Nonempty → i ∈ F a`. K does not need to be closed. Its pointwise activity is captured as an immediate special case.
2. `sorted_active_words_eq`: for any fixed `LinearOrder ι`, two finite sets containing all indices satisfying a predicate give exactly equal sorted-and-filtered lists. The proof uses membership, nodup, and uniqueness of sorted permutations.
3. `control_cover_active_words_eq`: consumes the actual strong control condition and a point of two overlapping pieces to give equality of the actual sorted active words at that point.

The producer derives open finite-intersection neighbourhoods directly from local finiteness, then uses the frozen actual subordinate-function producer to obtain a locally finite closed refinement. The finite controlling sets are the finite neighbourhood-intersection index sets converted to Finsets. No chosen control cover or capture property is an input. Index and base universes are independent.

Official4.35 development whole source: exit0/zero diagnostics. Shared `objects/LocallyFiniteControlCover.olean` is ready. Fresh own empty-object build plus all defining-module constants and all public #print axioms checks: `development/control-cover-evidence/verification.json`, session48951 DONE0, PASS. Five compiled constants (three public, two generated proof constants) use only the standard three axioms. Source, frozen SubordinateMaxFunctions source/object, config and toolchain hashes are unchanged. The native/old cache and the frozen subordinate-function prerequisite were reused read-only; no independent integrated-batch or whole-library rebuild is claimed.
