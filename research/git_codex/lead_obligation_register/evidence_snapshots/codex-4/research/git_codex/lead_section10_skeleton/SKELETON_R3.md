# Freedman §10 project map — revision 3

**Original theorem INCOMPLETE. No geometric node or unconditional theorem is
proved.** Earlier files are immutable; current reports are under `revision3/`.
All new owned declarations are in `Poincare4D.Section10SkeletonR3` (abbreviated
`R3` below). External names retain their supplier namespace.

The complete independent review `lead_review_triad_r2/REVIEW.md` was read first;
`lead_review_threading/REVIEW.md` §(d) determines the row8/10 dependency chain.
The imported supplier source/object/receipt hashes are in `revision3/SUPPLIERS.json`.
Objects are byte-identical copies staged in the scope's existing `objects/`
search entry. No environment was edited and no supplier was rebuilt.

## Review dispositions and witness replays

**MAJOR / F03: canonical incidence now consumed.** `PresentationExportR3 Q`
is a temporary legacy sphere adapter indexed by the imported supplier's
`CanonicalPresentationR3`: the SAME filtration, handle orientations/generators,
marked sphere/tube maps and incidence. Carrier/face/middle/map equations and
`incidence_eq` are mandatory. Its `boundary` is a DEFINITION of reindexed
`CompactTriadInterface.incidence`; the exchanged-boundary target reads that
canonical definition. `BlueprintR3` requires this export for EVERY B and X.
This uses the review's explicitly permitted temporary export with a canonical
incidence equation; it is not a new compact-triad design.

The reviewer's coefficient-only erasure no longer retains the export proof.
Its final `change/simp` forgery no longer changes canonical incidence into the
supplied coefficient map. See the expected-failure
`dev/probe/BoundaryForgeRejectedR3.lean`; diagnostics identify precisely those
two type mismatches. This fixes independent boundary replacement, not the
six-dimensional geometric boundary/intersection comparison itself.

**F02 PARTLY: existing contracts replaced by typed imports, remaining geometry
still explicit.** H2 uses the canonical export above. H4 uses the imported
`ThreadingContract.ActualFramedTower`, `ChosenHandle`, `SameTrackTube` and
`ReturnedHandle` with their actual equations. The R2 predicates merely named
`lead_triad_interface` and `lead_threading_contract`, and the R2 return-map
stand-ins, are not used by R3. RemainingGeometryR3 retains ONLY the genuinely
missing protected-exchange, relative-Morse/diagram/class-to-tail, oriented
Whitney-coverage, actual-pass, formula-origin and topological-exchange meanings.
Those are still signatures, not certified predicates or permissive production
interpretations. Affected nodes remain DESIGN-OPEN. No claim that all F02
geometry is fixed follows from replacing its already-available supplier ports.

**F03 remaining limitation (external):** the frozen triad's full
`RelativeModification`/`ActualRelativePresentation` was reviewed BLOCKER.
R3 imports its useful canonical incidence/marks without consuming either
blocked record. The audit rejects such consumption. Repair, honest product/
handle examples, original relative-Morse provenance and the actual canonical
B-class-to-tail basis comparison belong to `lead_triad_interface` and the
blueprint producer. R3 neither repairs nor claims an honest instance of that
full interface. Its raw Blueprint basis is not newly certified by an unrelated
matrix: the new incidence is tied, but the remaining class-to-tail geometry is
still an explicit H2 DESIGN-OPEN item.

**F04 OPEN, supplier-owned:** framed standardness/return is now the imported
contract, not a name for our own predicate. `ReturnedChartR3` only bundles
an actual imported chosen chart, tube and returned handle. The latter enforces
transport_eq and exact_return_frame. `returned_same_trackR3` directly invokes
`ThreadingContract.returned_on_same_track`. The attempted unrelated endpoint
replacement is rejected in `SelectionReturnRejectedR3.lean`; it cannot retain
the imported transport/framing proofs. This does not prove any actual request
or return exists. Actual sheet-to-frame and modified-Morse provenance remain
H2/H3 producers, exactly as the threading review requires.

**F05 PARTLY: exact returned charts and actual traces now bound.** H5 is indexed
by the chosen imported return family and a separately supplied pass phase.
PrescribedMotionR3 fixes maps about those chart coordinates; mandatory
Bcoordinate_action/Xcoordinate_action equations hold for ALL times and ALL
chosen compact-chart points. Actual Whitney-formula construction remains OPEN;
we do not claim an arbitrary prescribed motion has Whitney meaning.
BhandleTrace is now the RANGE of the same canonical three-layer characteristic
cell map. There is no field to erase. `characteristic_trace_nonemptyR3` exhibits
a point for each supplied handle label. The reviewer's eraseTraces fails in
`TracePassRejectedR3.lean`. Removed/added sets are images of THESE maps under
THIS action, not chosen sets. Actual collared trace exchange is not produced.

**F07 PARTLY: selected control now consumed.** BlueprintR3.index_eq forces
raw.tailIndex i = E.selected.index (B.selectedIndex i). Hence the raw tail pair
used by its H3 basis refers to the selected closed-tail sequence, not arbitrary
unbuffered indices. `blueprint_selected_tailR3` and `selected_closed_controlR3`
make this usable literally. Selection replacement retaining the old equality
fails in `SelectionReturnRejectedR3.lean`. The R2 all-five-control buffer and
parity-preserving 3n selection remain unchanged. Preservation during actual
progressive exchanges remains an unproved H1 construction, not a buffering fact.

**F08 PARTLY, not fabricated:** named N/M levels and first-plus-six deaths are
retained. The source text supplied to these packets omits the relevant diagram
formulas. No verified map identifies those sets with native mini-slabs or the
three Diagram10.6 endpoints. That geometric definition cannot be fixed by
counts or labels inside this skeleton; it remains in RemainingGeometryR3's
blueprint/tower clauses and the map below. R3 does not certify the earlier
unverified vertex-string transcription or invent new geometric equalities.
There is no meaningful old vacuity witness for a missing diagram; no fake
negative test is claimed for this residual obligation.

**F09 PARTLY:** source trace erasure is fixed as above, and H5-to-trace images
refer to exact endpoint maps. H6 products remain OUTPUTS, with actual collared
exchange, shared faces, complete trajectories and interval normalization OPEN.
The frozen CompactTriad has SMOOTH inclusion into W; imposing it on the
post-Whitney Z chunks would incorrectly strengthen the TOPOLOGICAL phase.
R3 therefore retains the earlier topological marked-product PORT for H6 and
explicitly leaves its intrinsic topological-triad/collar certification to the
triad/assembly suppliers. It neither reimplements that interface nor asserts
that the smooth pre-move supplier solves it. R3's exchange_geometry includes
that missing certification; the set-closure formula remains a convention to
justify, not a proved exchange construction.

**New phase defect fixed:** RawMiddleR3 has NO passBasis/passMatching/pass_delta.
Augmented nonsingularity is an output requirement of the raw coefficient phase.
PassNormalizationR3 is a separate later record with the basis change, matching,
delta and chosen post-pass spheres. The reviewer's nonsingular_from_passes proof
against RAW T fails in TracePassRejectedR3. `nonsingular_of_normalizationR3`
is valid only WITH that later record; it is not a producer of nonsingularity or
normalization and is not used to close H3.

**Sign-port limitation explicitly retained:** SignedIntersectionsR2 is used
ONLY as an UNVERIFIED coefficient port with the correct actual K component
indices, hit sets and main-section maps. Reversing its free labels remains
possible; this is not called a certified oriented intersection invariant.
The reviewer explicitly allowed that disposition until an oriented local-sheet
comparison exists. It is part of the DESIGN-OPEN towers meaning. No rejection
of reverseSigns, no orientation theorem, and no geometric nonsingularity is
claimed here. The augmented index correction itself is unchanged.

The previously FIXED F01/F06/F10/F11 are retained: total A includes actual
K_i⁺/K_(i+1)⁻ components; action still requires off-B/geometric delta and standard
transverse charts; the candidate is already a retained OPEN pair with an OPEN
normal disk; H8 is the specialized UNMARKED product. Identity is allowed in an
already-clean configuration, but cannot fix an intersection requiring removal.

## Exact project map

Status vocabulary: **proved** means only the indicated conditional lemma;
**stated on actual objects** means a concrete fixed W/P/tower/map proposition,
not its existence; **DESIGN-OPEN** means a missing geometric definition,
producer, comparison or interface. No row is upgraded by a signature or name.
No newly imported complete triad interface is claimed to have a compiled honest
instance: its frozen full modification is blocked pending the author's repair.
All arrows retain their earlier E/B/T/pass/return/action witnesses. There is
no bare H3→H4 implication, and one local product is not a universal H9 solver.

Scope abbreviations: S=`lead_section10_skeleton`; T=`lead_triad_interface`;
R=`lead_threading_contract`; C=`lead_collar_endpoint`; P=`lead_placement_contract`;
I=`lead_ideal_adapter`; W=`lead_ideal_whole_model`; Q=`compact_block_stage_gluing`
plus `proper_exhaustion_product`; TT=`top_chain_terminal`.

| Node/link | Lean name (namespace R3 unless specified) | Owning scope | Status | Single next action |
|---|---|---|---|---|
| H0 actual Morse realization | `OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition` | actual_original_countable_morse_decomposition | proved | Retain its chosen U and R. |
| H1 improved ends | `H1TargetR3` | S / protected-exchange producer unassigned | DESIGN-OPEN | Construct progressive protected exchanges. |
| H2 blueprint | `H2TargetR3` | S; canonical presentation T | DESIGN-OPEN | Supply repaired actual relative B/X presentations. |
| H3 raw augmented towers/pairing | `H3TargetR3`, `AugmentedNonsingularTargetR3` | S / middle-tower producer unassigned | DESIGN-OPEN | Supply oriented geometric tower/pairing data. |
| Subsequent handle passes | `HandlePassTargetR3` | S; actual handle operations T | DESIGN-OPEN | Realize normalization by actual passes. |
| H4 chosen framed threading/return | `H4TargetR3`, `ThreadingContract.actualReturnObligation` | R; S family wrapper | stated on actual objects | Produce the specified chosen charts and tubes. |
| H5 deferred Whitney action | `H5TargetR3` | S / Whitney producer unassigned | DESIGN-OPEN | Construct the prescribed Whitney motion. |
| H6 exchanged chunk products | `H6TargetR3` | S / cancellation assembly unassigned | DESIGN-OPEN | Construct collared topological exchange products. |
| H7 compact block charts | `H7TargetR3`, `OwnH7TargetR3` | S / Q consumer | stated on actual objects | Normalize actual complete product lines. |
| H8 same-W bare product | `H8TargetR3`, `OwnH8TargetR3` | Q / TT | stated on actual objects | Supply the H7 producer. |
| H9 original conclusion | `H9TargetR3` | TT / final project | stated on actual objects | Discharge the universal Own solver. |
| H0→H1 | — no producer theorem | protected-exchange producer unassigned | DESIGN-OPEN | Prove all five improvements together. |
| Buffer→closed selected controls | `selected_closed_controlR3` | S | proved | Use these exact selected tails. |
| H1→H2 | — no producer theorem | S / blueprint producer unassigned | DESIGN-OPEN | Realize Spec0–5 on selected indices. |
| H2 canonical export | `export_boundary_eqR3` | S; canonical incidence T | proved | Produce an honest supplier export. |
| Canonical exchanged boundary→raw pairing | `ExchangedBoundaryIdentificationTargetR3` | S; canonical side T | DESIGN-OPEN | Prove the six-dimensional same-pairing comparison. |
| H2→H3 | — no producer theorem | S / middle-tower producer unassigned | DESIGN-OPEN | Construct both actual tower systems. |
| H3→handle passes | `HandlePassTargetR3` (no producer theorem) | S / handle-operation producer | DESIGN-OPEN | Construct the pass normalization. |
| Supplied passes→nonsingularity | `nonsingular_of_normalizationR3` | S | proved | Keep this after the pass phase. |
| Genuine row8 placement | `ControlledPlacementTargetR3` = `PlacementContract.controlledSBPlacementTarget` | P | stated on actual objects | Construct model-qualified controlled S–B placement. |
| Placement→retained P | — no projection imported in this snapshot | P | DESIGN-OPEN | Supply the marked retained-placement projection. |
| 3D/root adapter→actual 4D design | — no whole-H comparison declaration | I / W | DESIGN-OPEN | Supply the actual 4D relation comparison. |
| Ideal core→whole Ambient α | — actual §10 supplier not supplied | W | DESIGN-OPEN | Prove whole-Ambient localization. |
| Ambient annulus→literal whole H | — no completed whole-H target imported | owner not identified in supplied packets | DESIGN-OPEN | Construct the type-III/annular/collar completion. |
| Actual design→one common Y | — no completed whole-common-Y bridge | I / geometric design producer | DESIGN-OPEN | Identify the specified whole quotient maps. |
| Actual whole α approximation | — no actual qα supplier | ideal/actual α producer | DESIGN-OPEN | Prove relative whole-H approximation. |
| Actual whole β approximation | — no actual qβ supplier | actual β producer | DESIGN-OPEN | Apply relative shrinking to actual gaps⁺. |
| Relative approximations→aligned a,b | `CollarEndpoint.chooseAlignedApproximants` | C | proved | Supply actual common-Y relative approximations. |
| Aligned a,b→relative standardness | `CollarEndpoint.ofAlignedApproximants`, `CollarEndpoint.commonQuotientConsumerStatement_holds` | C | proved | Supply the actual common-Y input. |
| Supplied transition extension→normalization | `CollarEndpoint.normalization_iff`, `CollarEndpoint.normalizeByExtension` | C | proved | Supply an admissible transition extension. |
| Optional setwise→collar normalization | `FullCollarNormalizationTargetR3`, `ShrunkCollarNormalizationTargetR3` | C | stated on actual objects | Prove the admissible transition extension. |
| Adequate chart→chosen compact chart | `ThreadingContract.modelCollarTransportTarget_holds` | R | proved | Supply the adequate model/collar chart. |
| P + relative standardness→chosen chart | `ThreadingContract.chosenHandleOfRelative` | R | proved | Supply actual P and normalized standardness. |
| Chosen return→same track | `returned_same_trackR3` | R; S adapter | proved | Construct the actual return record. |
| H3 + passes + H4→H5 | — no Whitney producer theorem | S / Whitney producer | DESIGN-OPEN | Realize chart-coordinate motion ambiently. |
| H5→H6 | — no cancellation producer theorem | T / cancellation assembly | DESIGN-OPEN | Cancel the actual moved pairs relatively. |
| H6→H7 | — no marked assembly theorem | S / marked assembly producer | DESIGN-OPEN | Prove seam/itinerary interval normalization. |
| H7→H8 local | `H7_to_H8R3` | Q / S wrapper | proved | Supply actual compact block charts. |
| OwnH7→OwnH8 | `ownH7_to_ownH8R3` | TT / S wrapper | proved | Supply the universal chart solver. |
| OwnH8→H9 | `ownH8_to_H9R3` | TT / S wrapper | proved | Supply the universal product solver. |
| OwnH7→H9 | `ownH7_to_H9R3` | TT / S wrapper | proved | Supply the universal chart solver. |

“No producer theorem” is not an invented Lean constant. Owners described as
unassigned/unidentified report the supplied evidence; they allocate no new work.
The H4 subchain separates the actual 4D/whole-H/common-Y obligations from the
already available root/3D and generic shrinking tools, following threading
review §(d). A setwise pair homeomorphism does NOT imply arbitrary prescribed
collar normalization. The whole-X normalized endpoint is sufficient, stronger
than the minimal compact-chart consumer, and remains an input to the proved
transport. Common-Y and placement snapshots are bounded by the receipt manifest;
new work in those scopes is not silently counted as an imported theorem.
