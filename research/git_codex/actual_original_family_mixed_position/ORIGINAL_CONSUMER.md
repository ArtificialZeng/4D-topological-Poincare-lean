# Exact original geometry and real family consumer

The primary theorem is `ActualOriginalFamilyMixedPosition.originalFamilyMixedPositionTarget_holds`, imported from `OriginalFamilyMixedCore`. Its complete raw telescope is frozen in `OriginalFamilyMixedTarget.lean` and copied literally into `OriginalFamilyMixedRaw.lean`.

The extra raw geometry beyond 58798c24 is exactly the original one-disk telescope of `ActualNativeDualClearingNext.originalRelativeMixedPositionTarget`, now indexed by the finite original family:

| This packet's input | Original source |
| --- | --- |
| A_i and gammaL_i/gammaR_i, E_i, W_i | Original TubeArcData and OpenTwoMatchedEdges/OpenWholeCollar, unchanged |
| RichBoundaryGeometry W_i | Same original rich collar output of sameRichCollarGenericDiskTarget; no mixed-position conclusion |
| SAME F_i/N_i/B_i : ProtectedGenericDisk W_i.collar F_i N_i | Original inserted filling/protected generic disk data; none is reselected as an input |
| Fixed f/g and their pointwise normalSlice formulas | Exactly the two original surface formulas in originalRelativeMixedPositionTarget |
| SphereSheetArcConclusion for the SAME A_i arcs | Exactly its original clean-sheet-arc premise |
| Pairwise original circle disjointness | Existing signed original boundary family producer, also consumed by 7217 and 587 |

The signed producer `smoothSignedBoundaryTarget_holds` constructs ONE lifted smooth family and returns `SignedFamilyGeometry`. In its proof `hfamily p = ⟨hA p, ...⟩`; the first projection is the actual SphereSheetArcConclusion for those selected arcs. Its endpoint version agrees with our displayed leftExtension(0)/(1) endpoints through the SAME pair's `left_agrees` and the first two endpoint equations in that conclusion. Compatibility with the selected TubeArcData is literal same-arc compatibility, as in 7217's direct signed consumer, not a new successful avoidance assumption. This packet does not assert that independently selected unrelated families have the same arcs.

The raw geometry is consumed in `prepare_one_original_family_mixed_disk`, which actually calls `collarIsolationTarget_holds` on the SAME W_k and B_k. The old standalone relative mixed-position theorem is not assumed as a functional premise. Only its original geometric telescope is retained; collar isolation, residual generation, movable finite-sheet preparation, finite native coincidences, and rank exclusion are actual proved supplier calls. Finite interior hits and the eventual family no_triples are outputs.

The second complete target is `originalFamilyMixedRoundConsumerTarget`; its proof is in `OriginalFamilyMixedConsumer`. It retains ALL primary outputs and adds, for every given map family τ with `MapsTo (τ i) (closedBall 0 1) (planeCoordinates ⁻¹' lens)`, the literal conclusion

`∀ i p, p ∈ interiorHits f (Bfinal_i.beta ∘ τ_i) → (Bfinal_i.beta ∘ τ_i) p ∉ otherDisks (fun j => Bfinal_j.beta ∘ τ_j) i`.

This is exactly the no_triples field of `ManifoldArcRealization.FiniteFamilyDiskClearing.FamilyPosition` on the SAME original f. The proof obtains range f ⊆ range(normalSlice O T a) directly from its raw pointwise formula. There is no new no_triples premise, no new round map, and no small residual substituted for the closed disk. Since the primary conclusion holds on the entire original closed lens, this consumer only needs the actual closed-disk MapsTo fact for the given τ. Choosing the original τ and verifying the rest of its geometric interface remain separate source-transport obligations.

`familyPosition_of_whole_lens` in Algebra also assembles the actual FamilyPosition record using that no_triples proof and any separately supplied original `Position` records. It explicitly retains those other records as premises; the primary producer does not add them as hypotheses or claim to construct all their StartData/ExitData/source-fiber fields. In particular, this packet's single-disk surface outputs are finite pairs and complementary tangent ranges. It does not silently add the unique-disk-preimage clause of originalInteriorSheetPosition, which must be retained or supplied when assembling full Position.
