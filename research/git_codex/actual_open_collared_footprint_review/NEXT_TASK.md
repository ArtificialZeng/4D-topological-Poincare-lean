# Proposed Claude-Q continuation: same-Fh original-radius whole-handle square

Status: exact target frozen and compiler-checked; **not yet proved or dispatched**. Root decides dispatch. This does not authorize edits of the accepted footprint scope.

Prove `Poincare4D.ActualReferenceRelativeAdjunction.originalCollaredHandleSquareTarget` in a new exclusive Claude-Q scope. Import/copy unchanged `source/OriginalCollaredHandleSquareTarget.lean` from this packet. Same original telescope, explicit transverse meeting/N5, complete original faces, same constructed Q and Nb remain mandatory.

## What must be added

1. Export `(∀ q, (Fh q).2 = q.2)` from the very same enlarged-package construction (`CollaredFootprint.lean` already has `hF2`).
2. Produce `Ehκ : StandardHandle 3 2 ≃ₜ StandardHandle 3 2` for **original** `κ₃ = handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s`, keeping that Fh.
3. Retain second coordinates and prove the complete boundary law:

```lean
Ehκ (cellBoundaryInclusion 3 m,w) =
  (cellBoundaryInclusion 3 (Fh (m,κ₃ • (w:E2))).1,w)
```

4. For every original m,w, give the original Θ₃/H₂/L/Hc face square through the actual boundary point of Ehκ, exactly as the new target states. No restriction to the intersection with Θ₂.
5. Keep Q, Nb, original a₂/a₃ formulas, signed model and final cross-incidence unchanged. Check a raw consumer on the whole original telescope and all-owned std3/safety.

## Reuse; do not recreate these suppliers

- Accepted proof `3e4606bdd0621cf74ad09f1a825b23295e2f556b`; handoff `8fff3b6ab4e16715eeca7f61ccff97d2538bc6e2`.
- `actual_open_collared_footprint/source/CollaredFootprint.lean:68`: replay/retain its coherent witness construction in the new module, preserving the earlier sources. Do not call independent old κ and new κ′ existence theorems and identify their witnesses.
- `CollarPackage.kappa_package`: it already returns hF2 and all coherent data.
- `ActualMarkedAttachingHandleReparam.exists_cone_extension Fh hF2 κ₃`, `actual_marked_attaching_handle_reparam/source/HandleReparam.lean:227`, is the exact cone supplier. The boundary calculation is already at lines 559–575.
- **Do not use the discarded κ₃′ extension:** `CollarPackage.lean:120` calls the handle supplier with κ′. That E has Fh(m,κ₃′w) on its boundary, so it cannot be reused unchanged as Ehκ.
- `FaceUnion.inFace_lower` gives original lower-set membership. The new square's mE is `(Fh (m,κ₃w)).1`, not a new choice of attaching parametrization.
- `sameActualBaseAdjunction`, `actual_reference_marked_face_union/source/ActualReferenceBaseAdjunction.lean:56`, is the immediate quotient consumer. With same Hc, it gives B and the literal attaching map `B ∘ L.symm ∘ C₃.attaching`. The marked face square applies to every selected attaching point.

## Verification and bounds

Use the current exact import environment, prepend only own objects, bounded official Lean 4.35 builder (240 seconds / 5 GiB), record real receipts and source bytes. This packet compiled the new target as `OriginalCollaredHandleSquareTarget-001`; no proof of the target is present. The separate theorem `originalCollaredHandleSquareTarget_implies_original` is merely an erasure check with the new target as an explicit premise, not a target proof.

Compile target before implementation; run raw original consumer and all-owned private/generated std3/safety; commit proof then handoff, with exact remaining hypotheses. No foreign source edits, new annular witness identification, sorry/admit/new axiom, model launch, account or payment changes, or push.

## What this does not close

The five-dimensional local thickening of Nb through actual/model collars, lower/vertical/support squares, remote-cell protection, N5, actual cancellation and the full theorem stay open. This small follow-up removes a precise source-handle marking gap needed by the true relative-adjunction consumer; it is not itself that full relative adjunction.
