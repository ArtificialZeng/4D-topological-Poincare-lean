# Arbitrary child-count replacement — author FINAL PASS

`ArbitraryChildReplacement.lean` is frozen at SHA256 `372a4000e96127e0b91a3a166a92272da1a676348f2f40d98fa316df3864aba9`.

## Actual input and output

For arbitrary `n`, an actual parent sign function `parentSign : Fin n → Bool`, independent child counts `count : Fin n → ℕ`, and arbitrary dependent signs `childSign : ∀ i, Fin (count i) → Bool`, the module constructs:

```lean
markedCappedChildrenReplacement parentSign count childSign :
  CassonGeneralConsumer.FamilySource childSign
      (fun i => CoreFramedTubeBridge.explicitAttachMap parentSign count i)
    ≃ₜ CassonDesignRealization.ArbitraryFinite.Filled parentSign
```

The source is literally the existing family adjunction, not a structure or a newly certified model. Each of its children is the actual `Filled (childSign i)` quotient with actual zero-kink children on its generators. No pair homeomorphism, standardness proof, trace agreement certificate, or replacement map is provided as an input.

Every point of the complete original parent maps to the identical point in the target corrected zero-child filling. Each entire child maps by the actually constructed `childReplacement`, and every complete original attaching trace maps to its exact original `explicitAttachMap parentSign count i a` point. Both the parent's raw and corrected outer markings are fixed pointwise in the same parent. Normal coordinates include zero and their complete rims.

`exists_two_level_finite_marked_pair` actually composes this replacement with the accepted general parent `finitePair`. Its conclusion is a homeomorphism of the same two-level source to `CompactHandle n`, preserving every original corrected outer base and normal parameter. It is not restricted to one kink on the parent or on any child, and includes zero counts and the empty family.

## Construction and parameter checks

1. `childReplacement` consumes the proved actual arbitrary-finite pair. It changes the resulting base radius from `outerRadius m` to `outerRadius 0`, leaves the complete original normal disk unchanged, and applies the actual zero-parent coordinates backwards.
2. `traceRescale m` is the genuine base-circle homeomorphism through the existing longitude coordinates. Its longitude equals the original longitude and its normal parameter is exactly unchanged. `baseRescale_boundary` proves the full disk-boundary formula.
3. `childReplacement_mark` sends the entire **corrected** original child mark to the literal zero-child corrected mark at `traceRescale m a`. It does not call the raw original child boundary fixed. For a raw child parameter, the formula follows by substituting the inverse original `markingTwist` into this corrected formula; its normal twist is not discarded.
4. `explicitAttachMap_rescale` checks that the existing parent's periodic tube map commutes pointwise with the child base-radius change. In particular the same chosen parent generator radius and every real/imaginary transverse coordinate are preserved; a replacement parent attachment is not introduced.
5. The actual sigma-family child homeomorphism and full-trace equivalence satisfy both legs of the native `adjunctionHomeomorph`. Its host map is literally `Homeomorph.refl`, which proves all-parent and both-outer-mark equalities by reduction. The full trace identity is derived through the actual quotient coherence equation.

At `count = fun _ => 1`, the new source abbreviation is definitionally the previous `CassonGeneralConsumer.CappedChildrenSource`; arbitrary counts generalize that original same-parent consumer rather than substituting a width-one tree.

## Verification

Official Lean 4.35.0. The complete new source was compiled into an empty `child-replacement-evidence/objects` directory; development objects were excluded. The native defining-module inventory checked all **29 compiled constants**, including generated/internal declarations, and all **19 public declarations**. Only `propext`, `Classical.choice`, and `Quot.sound` occur. Complete-source diagnostics are empty, and both fresh source and all-declaration stages terminated exit 0.

There are 6,848 recorded actual loaded module paths, including Init. The 11 scoped source/config/direct prerequisite-source/object hashes were unchanged. This is explicitly a scoped fresh-one-source author gate; it does not claim all transitive cache artifacts were rebuilt or re-audited.

The current general finite-pair independent object and the earlier independently accepted original marked-family overlay were reused read-only. Exact selected direct modules and source/object hashes are in `direct-reused-prerequisites.json`; all actual import paths are in `actual-loader.json`. No old proof or source was modified. Evidence is `child-replacement-evidence/verification.json`, native census and all-axiom log, source log, and before/after scoped hashes. Independent acceptance of this new source is separate from this author verification.

## Remaining scope

This closes one genuine finite-layer cancellation consumer: arbitrarily many filled children, each with arbitrary finite signed kink count, attached to the prescribed arbitrary finite parent. It supplies a relative substitution for subsequent bottom-up finite-tree constructions. It does not yet construct all finite-tree region systems, compare raw versus corrected infinite attachments, certify a Whitehead defining sequence, perform Theorem 5.1 reembedding or engulfing, prove shrinkability, DET, or arbitrary Casson-handle standardness. No branch intersection was assumed to be a singleton.
