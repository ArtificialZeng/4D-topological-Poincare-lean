# Original cap-relative ambient extension

Original target, verbatim mathematical scope: for every original n, sign:Fin n→Bool, k:Fin n, child count m, and h:CompactHandle m≃ₜCompactHandle m, the ONLY relative input is

```lean
hh : ∀ a : FiniteKinkPorts.OuterTorus m,
  h (ActualMultiChildFramed.parentOuterN a).val =
    (ActualMultiChildFramed.parentOuterN a).val
```

CONSTRUCT `extendCap sign k m h hh : CompactHandle n ≃ₜ CompactHandle n` with:

```lean
∀ x, extendCap ... (ArbitraryTree.cap sign k m x) =
  ArbitraryTree.cap sign k m (h x)
∀ l≠k, ∀ j, ∀ x:CompactHandle j,
  extendCap ... (ArbitraryTree.cap sign l j x) = ArbitraryTree.cap sign l j x
∀ p, extendCap ... (ArbitraryTree.block sign p) = ArbitraryTree.block sign p
∀ a:OuterTorus n, extendCap ... (parentOuterN a).val = (parentOuterN a).val
∀ x ∉ range (ArbitraryTree.cap sign k m), extendCap ... x = x
```

Both inverse and continuity fields must be constructed through the ORIGINAL quotient. Aim additionally for exact inverse law with h.symm. No ambient-extension, frontier identity, pair recognition or desired map hypothesis is allowed. For n=0 there is no k:Fin0; do not invent a cap.

Original source/target and actual maps are preserved. On the ORIGINAL zero-kink child coordinate space define

`zeroChildAction m h = (capCoordinates m).symm.trans (h.trans (capCoordinates m))`.

On the original finite Children sigma-space act by this homeomorphism at k and identity at every other port. Use original `DifferentialGeometry.Topology.adjunctionHomeomorph` with identity trace and identity parent kinky block. Its child seam equation must be proved from hh, the original full `capCoordinates_outer` formula and the original `traceRescale m` homeomorphism, including every closed normal parameter and rim. Then conjugate this original Filled-sign quotient homeomorphism by its preexisting `finitePair sign`. The inverse uses h.symm through the actual child/sigma inverse and original quotient universal property.

Direct original APIs only: canonical ActualFiniteCaps/ArbitraryChildReplacement, original finitePair and correctedChildMark/childrenInclusion/parentInclusion, original Attachment.Homeomorph universal property, and frozen ActualMultiChildContract parentOuterN / ActualSignedCoface capCoordinates_outer. First inspected universal property is the existing exact piecewise-homeomorphism constructor, so no new general quotient/pasting library is needed.

True consumers: original-tree full-four-dimensional finite-depth relative extension and carrier seam charts. This supplies an actual local ambient extension foundation. It does not rename a G-cap image as a preexisting standard model, identify full stages, prove all-depth conjugacy, shrinking, quotient nullhomotopies, Casson standardness, DET or proper product. Claude/native/other sources stay untouched. Only this new exclusive directory is writable; official435 new-source compilation and one final all-owned audit; fixed direct dependency records; root owns Git.
