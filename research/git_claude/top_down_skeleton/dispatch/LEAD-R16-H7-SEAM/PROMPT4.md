# LEAD-R16-H7-SEAM, continuation 4 (time box: 90 minutes) — one frame for H6–H7: `h7Target_of_leaves`

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `H7S`. Revision R2 is accepted (gate AcceptH7AllSeams).
H1 and H2 now each have ONE theorem saying what is left (`h1Target_of_i3_i4_i5`, `h2Target_of_leaves_R2`). Do the same for H6–H7.
Targets:
T1. `H7SLeaves.lean` (frozen, official compile, freeze file): a contract `H67Leaves` listing, as named `Prop`s for the ANCHORED
    realization and the actual chunks, exactly the inputs your `NEXT.md` names: the H5/H6 incidence producer
    (`CertifiedChunksR4` with `ExchangedSeamIncidence`), the certified chunks with products (ambient cover, local finiteness),
    `SeamPastingInput`, `ItineraryRemainder`, and whatever `h6ToH7Target_holds` / the own-realization product still require.
    For each leaf: the producer upstream (H2 leaf of `lead_h2_frame_r16/r2`, H3/H4/H5 statement of the H456 gate) or NO PRODUCER.
T2. `h7Target_of_leaves : H67Leaves … → H7TargetR3` (the frozen target, at the anchored realization), reusing
    `allSeamsAdapter_holds`, `itineraryOfSeams`, `liveH7_of_orientedItinerary`, the trajectory bridge and
    `cancellationProductTarget_holds`. Every hypothesis is a named leaf.
T3. Non-vacuity: `H67Leaves` is inhabited on your certified three-chunk model (compiled), and no leaf is refutable by an
    empty or degenerate chunk family.
T4. One level up, as far as it compiles: the own-realization product / block charts from `H7TargetR3` (`R13.PRODUCT`,
    `R13.BLOCKS` of the register) and the conditional endpoint `poincare_of_actual_bare_proper_product` — state exactly which
    named statements stand between `H7TargetR3` and `poincare_4d_topological`. `WAVE.md`: the leaves as three-line briefs.
Audit `H7SAudit3` (no well-founded-recursive helpers).
