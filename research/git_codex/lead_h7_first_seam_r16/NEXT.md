# Remaining H6–H7 inputs in the adopted parity

**H2 pre-exchange seams.** Extend `H2F.E2Target` and `E2Incidence` with the exact Spec 0 owners for the original slabs.
Use `lead_h2_frame_r16/source/H2FStatements.lean:175–189` for the Diagram 10.6 slabs, with the shells and collar placements from `A1Target` and `A2Target`.
Give the H6 geometric supplier the literal pre-exchange overlaps and side marks for every pair of original chunks.

**H5/H6 incidence producer.** On the live H456 action, construct `PortH6.CertifiedChunksR4 F` with `ExchangedSeamIncidence`.
Use `live_h45_to_h6`, `ActionR4.added_eq_successor`, and the local collared exchanges preserving the handle-oriented lower/lower incidences.
Put the family-level carrier and face equations in H6 exchange geometry (`RemainingGeometryR3.exchange_geometry`). `oneChunkExchangeTargetR4` supplies individual chunks.

**Certified chunks and products.** Supply the actual indexed `ExchangedChunkR4` family, including TOP face collars and the cancelling presentation.
Obtain the products from `cancellationProductTarget_holds` and show ambient cover and local finiteness of the exchanged carriers.
Pass the same family to `CertifiedChunksR4.orientedSystem flipEven`. Every carrier and its side is preserved by this projection.

**Initial and later crossings.** H2 tailLower uses bottom for even and top for odd. H3.dir is negative on even chunks.
With bottom-to-top flow, flip even charts. The off-side directions at adjacent indices are 0 → 1, 2 → 1, 2 → 3, and so on.
The text introducing Diagram 10.6 uses V′ on the physical even/bottom end and V on the odd/top end. Read these as the physical bottom and top in Lean.

**Pasted lower marks.** Supply `SeamPastingInput` on the oriented chunks with first-layer marks, stop clocks and closed complementary reads.
Check coverage of each odd lower face and equality on every overlapping pair of pieces. Incoming reads use the first product at local time 1.
`allSeamsAdapter_holds` pastes the entire family at once. Shared-side corners use `NormalizedSideAgreement`.

**Full itinerary on the actual chunks.** Supply `ItineraryRemainder` for the pasted marks, including strict windows and physical roots.
Prove first starts, last stops, bottom coverage, forward and backward ownership, normalized side agreement and global mark injectivity.
Use `itineraryOfSeams` and `liveH7_of_orientedItinerary`. The original trajectory bridge consumes the resulting itinerary unchanged.
