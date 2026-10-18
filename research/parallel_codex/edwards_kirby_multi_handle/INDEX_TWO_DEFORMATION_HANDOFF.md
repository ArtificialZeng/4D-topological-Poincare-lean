# Original index-two attaching-side-relative deformation

The actual published consumer is E–K Lemma4.1, printed p67, k=2,n=2; p65 fixes Bⁿ=[−1,1]ⁿ. This batch now completes that standard source/target signature, with arbitrary prescribed compact-open neighborhood control. It does not claim the index3 case, finite-handle fragmentation, the whole main deformation theorem, or Lees/S2.

## Actual final theorem

Namespace `EdwardsKirbyMultiHandle`, terminal `exists_original_indexTwo_deformation` in `IndexTwoDeformation.lean`:

```lean
(Q : TopologicalSpace.Opens Emb2) (hQ : inclusionEmbedding2 ∈ Q) :
  ∃ (P : TopologicalSpace.Opens Emb2) (hi : inclusionEmbedding2 ∈ P)
    (Ψ : C(P × unitInterval, Emb2)),
    (∀ e, Ψ (e, 0) = e.val) ∧
    (∀ e x, ‖x.2.val‖ ≤ 1 → (Ψ (e, 1)).1 x = inclusion2 x) ∧
    (∀ e t, EqOn (Ψ (e, t)).1 e.val.1 sourceBoundary2) ∧
    (∀ t, Ψ (⟨inclusionEmbedding2, hi⟩, t) = inclusionEmbedding2) ∧
    (∀ e t, Ψ (e, t) ∈ Q)
```

`sourceBoundary2` is the full **ambient** boundary of the original compact four-dimensional handle: either side has absolute value1, or the free-spatial sup norm is4. It is not just the relative frontier in SidePair×ℝ². The central conclusion includes the **whole** SidePair, not only its interior or a smaller side box.

The original Emb2 has only continuous injection, actual union-boundary preimage equivalence, and original entire attaching-boundary values. General embeddings may mix all coordinates. No desired cylinder, open image, periodized homeomorphism, bounded lift, extension, final isotopy, full-space atlas or support certificate is an input. All open-neighborhood hypotheses are actually produced around the original inclusion.

## Complete construction and exact terminal consumption

The four original sources (`IndexTwoModel`, `IndexTwoConjugatedFamily`, `IndexTwoTorusFamily`, `IndexTwoBoundedLift`) retain their exact earlier frozen bytes and have their own fresh4 checkpoint. Their actual original-embedding-to-lift construction is explained in `INDEX_TWO_HANDOFF.md`.

The fifth source explicitly identifies `indexTwoCarrier` with the terminal's `carrier indexTwo`, where `indexTwo={0,1}`. `blockPresentation` composes the already constructed metric-isometric subtype homeomorphism with this **proved equality** via `Homeomorph.setCongr`; no matching homeomorphism or isometry is assumed. The formula is precisely `![b0,b1,z0,z1]` and the full norm is `max (max |b0| |b1|) ‖z‖`.

The actual bounded lift is conjugated into this very Block. Complete boundary fixation follows from the actual union-boundary equation. The E4 displacement≤2 follows from the actual subtype isometry and the bounded lift's **full** product distance≤2, not merely free-spatial displacement.

The file invokes **all seven clauses** of `MultiCoordinateBlock.parametric_alexander_spec`. It does not call the truncated three-clause `indexTwo_family`. Its actual block Alexander family is conjugated back to the same Space2 and provides: joint forward/inverse continuity; t0 identity; both whole attaching boundaries fixed; both directions fixed at full E4 norm≥3; central agreement at t1 subject to both genuine source and image norm≤3/2; and all-time identity normalization. The central target norm condition is actually proved for the original embedding using its original whole-source free-spatial error<1/4 and the target's genuine SidePair bounds≤1.

The new embedding is literally `A(p,t).symm ∘ original_e`. Injection and continuous evaluation are preserved. The original proper-boundary equivalence is proved again for the new embedding using the actual side-fixed homeomorphism and inverse identities, not assumed. At the spatial norm4 outer source boundary, the original image has norm>3 by the proved <1/4 error; thus the actual exterior identity clause fixes it for every time. On attaching sides the original values are already literal inclusion and the entire Alexander family fixes them.

At the central spatial norm≤1 source, the bounded lift equals the original e by its actual small-representative argument. Both full E4 source/image norms are≤3/2, so the terminal's complete retention law applies and inverse composition becomes inclusion at t1. This is not an inference from height-only closeness.

Finally the nested actual open parameter restrictions are flattened to an actual Opens Emb2 via the proved open embedding. Compactness of the full unit time interval and continuity of the actual deformation produce a smaller original open P whose **entire** trajectory lies in the prescribed Q. Inclusion is an actual witness in every such P, since the same constructed family is identity at that parameter for all times.

## Verification scope and provenance

`INDEX_TWO_DEFORMATION_SOURCE_FREEZE.json` freezes all five sources, with the first four matching `INDEX_TWO_SOURCE_FREEZE.json` byte-for-byte. `index-two-deformation-environment.json` and `index-two-deformation-evidence/verify.py` rebuild all five in a new empty object directory and query **all compiled declarations**, including private and generated constants. No object for any of these five is available from older author/development fallbacks.

The exact accepted old research prefixes are the root-independent multi2 batch, the independently accepted terminal MultiCoordinateBlock/SupportedFamily batch and radial-exterior batch, the earlier relative-cylinder/collar peers, and the earlier E–K original-local independent prefix. Actual loader paths and source/object hashes record the exact modules selected; these caches are read-only reused, not rebuilt or newly semantically audited by this author gate. Both source fields and object SHAs are compared again with the corresponding accepted peer records.

This is an author integration gate of the five sources, not a claim that these author proofs have already undergone nonauthor review. Root has been assigned the independent five-source review. Author FINAL PASS53374 DONE0. All five complete source files rebuilt with zero diagnostics; native census287 total declarations (including private and generated constants),96 public, all using only propext/Classical.choice/Quot.sound. Module totals65/61/31/69/61 and public29/22/8/18/19. The first four census counts match their previous fullfresh4 checkpoint exactly. Actual5576 headers,5571 older objects reused,57667 source/cache/control hashes fixed before/after. Actual loaders selected every new module only from the empty five-source evidence overlay. All23 older research modules additionally match their exact accepted peer object/source hashes; see `prior-peer-provenance-match.json`. No older source/cache was rebuilt or edited in this gate. Nonauthor review is still separately assigned root, not claimed completed by this author report.
