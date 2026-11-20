# LEAD-R16-H7-SEAM handoff

## Continuation 3, adopted all-seam contract

- `firstExchangeOwnership_iff_directed` and `lower_lower_refutes_ownership_and_faces`
  verify the review on the original records. An off-side handle-lower/lower
  overlap contradicts the R1 ownership and unflipped faces. Existence of that
  overlap on the actual H1–H5 output still needs a geometric producer.
- `H7SStatementsR2.lean` freezes `ExchangedSeamIncidence` and the oriented
  projection at the same carriers and sides. `flipCertificate` reverses the
  end collars and transports the edge atlas. `flipProduct` reverses time
  while reading the original upper endpoint as its new lower coordinate.
- `flip_follows_h3_dir`, `tailLower_even` and `tailLower_odd` verify the
  parity. The H2 relative tail boundary uses the physical bottom for even n
  and top for odd n. The H3 handle flow is reversed for even chunks, so
  `flipEven = true` gives bottom-to-top products and directed crossings 0→1
  and 2→1. The text introducing Diagram 10.6 names the physical bottom V′
  and the top V (pp. 443–444, lines 3568–3613). In the Lean API use the
  physical bottom and top labels. The tail boundary identifies the physical
  layer, while the handle-lower face is a local product endpoint.
- `allSeamsAdapter_holds` pastes each odd lower face over the locally finite
  incoming pieces and the closed complementary piece, using one family of
  lower maps for the entire system. `pastedOffSideContinuation` gives both
  continuation equations at a directed off-side crossing. At shared-side
  corners `NormalizedSideAgreement` supplies normalized mark equality.
  `consecutiveSeamMarks` covers both orders for each adjacent pair.
- `itineraryOfSeams` consumes those reads and `ItineraryRemainder`. Both
  `h7_of_orientedItinerary` and `liveH7_of_orientedItinerary` pass that
  oriented system and itinerary to the unchanged
  `Section10H6.chunkTrajectoryBridgeTarget_holds`.

### Compiled model

`exchangedChain_nonvacuous` certifies three nonempty chunks on the full
cylinder over two copies of S⁴. The two even chunks cover the lower halves,
and the odd chunk covers the upper half of both components. A closed model
transfer with nonempty interior moves the first boundary from 1/4 to 1/2.
`modelExchange` verifies the closure and successor-transfer equations for
every index. `both_flow_seams` exhibits the two oriented crossings.
`modelItinerary` assembles every itinerary field from the same adapter and
the concrete pasting data. Its normalized mark is the actual ambient pair.
The model has empty sides. Its transfer tests the exchange equations in
dimension five. Canonical H1–H5 handle provenance remains a requirement on
the actual supplier.

### Actual supplier

H2F's `A1Target` and `A2Target` supply the shells and relative collar
placements. `E2Target` and `E2Incidence` are the Diagram 10.6 slab leaf.
The exact original Spec 0 face owners still need a statement in that H2
lane. The post-exchange owner is the H6 family geometry on the action from
`H456.Gate.live_h45_to_h6`. Its open output is a
`Cc : H456.PortH6.CertifiedChunksR4 F` carrying
`ExchangedSeamIncidence (fun i => (Cc.chunk i).triad)`, of the kind required
by `RemainingGeometryR3.exchange_geometry`.
The H456 successor transfer equation identifies the moved sets. The
collared post-exchange face identification, cover and local finiteness
still need proofs on those sets. Once present, `SeamPastingInput` and
`ItineraryRemainder` are the remaining itinerary inputs. See `NEXT.md`.

### Verification

The source-bound receipts for `H7SReviewCheck-002`, `H7SStatementsR2-001`,
`H7SAllSeams-002`, `H7SItineraryR2-002`, `H7SModelExchange-001`,
`H7SModelItinerary-001` and `H7SAuditR2-001` all record exit 0.
`STATEMENT_FREEZE_R2.sha256` matches the current R2 statement file.
The throwing audit followed 37,189 kernel declarations from 371 owned
constants. The separate probe checked all eleven modules for the generated
recursion companions and prohibited ownership flags.

## R1 record

The first pair is z₀ → z₁ on the single anchored realization. The original
`ExchangedChunk` triads and the two products from `CertifiedChunks.system` are
used throughout. `H7SStatements.lean` is frozen in `STATEMENT_FREEZE.sha256`.

## Results

- `first_exchange_formulas` uses `added_eq_removed_succ` for the two actual
  carrier equations. `initial_carrier_eq` specializes the first equation using
  H456's `removed_zero` and `added_eq_successor`. A transferred point has a
  receiving carrier read. Its other carrier read is exactly membership in the
  donating retained closure or in the next transferred set.
- `firstExchangeIncidence_holds` gives the exact directed overlap under
  `FirstExchangeOwnership`. `first_seam_on_original_sides` computes the face reads
  on any shared original side from local times (1,0). Equal original side clocks
  exclude that oriented seam on the common side.
- `firstSeamAdapter_holds` supplies `FaceIncidence` and the literal (0,1)
  instance of `Itinerary.continuation`. It constructs continuous last-leg base
  and start maps by closed pasting. `continuation_iff_mark_agreement` computes
  that field as equality of the two normalized marks at the same ambient point.
  The strict windows and `two_legs` then force first start = 0, last stop = 1,
  and strict interior seam time (`continuation_first_to_last`).
- `Live.firstSeamAdapterR4` plugs the same ownership and closed-pasting
  argument into the separately frozen `H2R5PortH6.Itinerary` on the live
  `BlueprintCore` package returned by the H456 migration. It uses
  `PortH6.ActionR4.removed_zero` and `added_eq_successor` directly.
- `firstRead_ends_at` recovers the same ambient point using the original first
  product's inverse at local time 1. At rooted first lines, the physical base
  alone distinguishes seam points (`rootedIncomingBase_injective`).
  `forwardFirst_of_successorCarrier` fills the successor lower read and mark
  equations when the endpoint is owned by the successor carrier off the common sides.

## T3 and one field for the lead

`transferEquations_counterexample` uses two copies of the intrinsic zero-handle
certified product over S⁴, with first removal and second addition empty. The
nonempty midtime slice is added to the first carrier and removed from the
second. Taking the closure recovers it in the second carrier. A midpoint lies
in both carrier reads and in no face or side read. This is a counter-instance
to the set-equation inference, with actual TOP certificates and products.
The midtime slice is a model transfer for testing the carrier equations.
Actual `WhitneyActionR3` traces have additional canonical provenance.

Propose **one field**, `FirstExchangeOwnership C₀ C₁`, in the post-exchange
geometry supplier for the initial pair. It asserts that a point of both literal
carrier formulas, outside the shared original sides, is owned by the actual first
upper face and actual successor lower face. `firstExchangeIncidence_holds`
and `forwardFirst_of_successorCarrier` re-prove the consumer under this field.
The original H6 and H7 interfaces are frozen.

## Open hypotheses for assembly

1. Produce the exchanged chunks from the actual H1–H5 input and certify
   `FirstExchangeOwnership` by the post-exchange geometry of Diagram 10.6.
   An actual crossing still needs a point of both directed face reads. For the
   forward consumer an unfinished first line supplies the endpoint, and its
   successor carrier read off the common sides suffices under the ownership field.
2. Supply first base and stop maps with physical first-root and clock data.
   For `LowerPastingInput`, supply a closed D in the actual successor lower face,
   its continuous complementary mark, coverage by D and the incoming seam,
   and equality of the two reads on their intersection. Progression to
   `forward` additionally needs ambient successor ownership for each unfinished
   endpoint, with a lower-face read at any common-side corner.
3. Supply the other parts of `CertifiedChunks` and `Itinerary` in `NEXT.md`.
   Actual itinerary construction and `H7TargetR3` remain open.

The official builds `H7SStatements-001`, `H7SSeam-002`, `H7SCounter-001`,
`H7SLive-001` and `H7SAudit-001` all exited 0. Their source hashes match the
current files. The throwing audit checked 43 local constants and 36,542
transitive kernel declarations under the three-axiom whitelist.
`PROGRESS.md` records the build chronology. `LANE_STATUS.md` records the
frozen upstream declarations and source-page provenance for Diagram 10.6.
