# OWNER_EDITS_R4 — exact owner obligations (LEAD-CX-H3-R4)

These edits are NOT applied outside this scope. R1–R3 remain historical APIs.
Original theorem INCOMPLETE. All geometry listed here remains OPEN.

## H2: joint export and initial normalization

Replace the separate Nonempty FlowExportR3 / CellularExportR3 obligations by
`Nonempty (H3.JointExportR4 B)` for the SAME BlueprintR21. The forgetful maps are
`JointExportR4.toFlowR3` and `.toCellularR3`. Do not independently choose the two
old exports. Supply the actual Diagram 10.6 support law (F:3607–3609), pairs,
finite signed cross-chunk connecting trajectories of the SAME flow, and the
comparison into `relativeComplexR4 U`, the actual relative singular complex.
The centres use B.Bexport/Xexport and their d/a index equivalences, not new cells.
Connecting trajectories have asymptotic critical endpoints, never finite flow
from a stationary critical point. The completeness and uniqueOrbit fields fix
one sampled representative per unparametrized orbit. Orientation_unit alone is
not an oriented-geometry theorem: prove the exact `identified` field from the
chosen orientations, including the even convention. The parity/sign sanity
checks show consistency, not geometric production (F:3766–3767, 3871–3873).

`PairCompatibilityR4`: rowLift and colLift are coordinate inclusions; prove their
support and evaluation equations. Prove include_d and restrict_d using the
attachment maps of the relative pairs, in BOTH directions. Do not supply an
inverse or assume Excision: `excisionR4` already derives it from these equations
and the existing tail_surj/tail_ker. The support law alone is not used by that
proof because the explicit commuting pair maps are supplied as the stronger
compatibility option. Their derivation from the actual decomposition is OPEN.

`globalD_eq` binds the global differential to inc. `compare_d` is a chain-map
identity in the ACTUAL relative singular complex. It does not itself normalize
characteristic chains or assert quasi-isomorphism. The owner must construct
compare2/3 from the SAME oriented characteristic maps and prove the homology
comparison used for the acyclic/tail fields. A zero map satisfies compare_d and
must NOT be presented as that geometric construction. This is an explicit
remaining producer obligation, not a completed singular/cellular comparison.

Initial convention: retain the whole pair (W,V) as the initial selected region;
export `cellular.initialEmpty : (B.core.raw.Bhandles 0).three = 0`.
F:3518–3521 (trivial whole pair) and F:3614–3621 (B basis) motivate this convention.
Current BlueprintCore.selectedIndex is merely strictly increasing: add the
actual base-region/selection equation and its homology proof. Establish that
this normalization is compatible with the improved sequence. No such producer
has been proved in R4; do not infer it for arbitrary old blueprints. Compiled
consequences: no_B0_threeR4, no_B0_towerR4, B0_tower_countR4, formula0_uniqueR4,
port_removed_zeroR4. No B0 tower request is a live H5 obligation.

## H3 bridge and H4

Retain all OWNER_EDITS_R3 bridge edits BR-1..BR-4 for the minus family. H4 returns
both families and MinusReturned exactly as before. PackageR4.toR3 gives the
unchanged request family, H3dCertificateR3, N, C, X and J. H4Output may continue
to take that R3 projection; there is no extra threading task and no second
formula for the plus copy of a successor B tower.

## H5: H45Target.lean and H45Assembly.lean

In `H45Target.BSide`, delete plus_transport; retain Bmove, whitney,
half_casson/half_whitney, formula0/formula, start0/start, action0/action,
support, level, boundary and offB. Update BSide.ofOneMove/toOneMove/asOneMove
in H45Assembly to use OneMoveActionR4; no conversion back to OneMoveActionR3
is asserted. formula0/start0/action0 are empty by initialEmpty and tower coverage.
The returned charts, supports and minus-coordinate formula are unchanged.

Add to H5Output (or its Whitney action) the H5-owned data
`belts : H3.FinalBeltDataR4 F.flow Pk.a b.Bmove b.whitney`,
`belt_embedding : ∀ i α, Topology.IsEmbedding (belts.belt i α)`, and
`belt_level : ∀ i α, Set.range (belts.belt i α) ⊆ Pk.T.M2 i`.
These last two are genuine geometric owner obligations: a continuous Sphere2
map and AlongFlow alone do not certify an embedded final belt at the level.
The plus field is the honest push of a_j (not Bmove_1 applied to K).
Casson_fixes_a and whitney_fixes_a give phase compatibility; the compiled
plus_source_full_endpointR4 gives the full endpoint fixing a_j.
The minus source is Bmove_1 applied to the RAW B_(i+1) descending sphere;
full_endpointR4 proves it equals Whitney_1(Casson_1(raw d)). Do not apply the
full motion to the already post-Casson d in BSystemR2.

Add the explicitly named obligation
`final_pairing : H3.FinalPairingR4 Pk.X b.Bmove b.whitney x.Xmove belts`.
It equates crossings of the old complex carrier and final sphere for every
augmented column, and supplies standard transverse matched points. This is
OPEN; it is not a consequence of plus/minus AlongFlow alone. The compiled
final_deltaR4 then transfers XSide.delta to the final belts. For unmatched
columns, crossing equality transfers disjointness as well.

Keep the complex calculation as a computational intermediate. Change the
H6-facing movedA to `range (belts.belt i α)` for ALL α. H5Output.portH5 remains
conditional on the port's explicit support/boundary/level/whitney_formula side
conditions. Its old toPort_movedAscending lemma refers to the complex carrier;
rename it to toPort_complexAscending, and add toPort_finalBelt for the NEW
H6-facing field. toPort_movedDescending/removed/added retain their equations.
Do not claim the complex and final carriers equal: FinalPairingR4 equates their
crossings with D, which is exactly what final_deltaR4 consumes.

## H6: BOTH versions

Edit BOTH `lead_h6_one_chunk/source/OneChunkTarget.lean` and
`lead_h2_export_r5/source/H2R5PortOneChunk.lean` (the latter via generator inputs).
Thread the final sphere data from the edited Whitney action through ExchangedChunk.
Replace honest-only ascending_eq by
`∀ j, presentation.beltSphere j = range (belts.belt i (twoIndex j))`.
Keep threeIndex/twoIndex/matching_eq and descending_eq. Change kept to require
membership in `movedDescending I i (threeIndex k) ∩ range (belts.belt i
(N.matching i (threeIndex k)))`. Require the standard transverse point obtained
from final_deltaR4. Every augmented column participates, including both K sides.
Belt embedding and level are supplied by H5, not inferred from an image of K.

Derive removed 0 = empty in BOTH versions from initialEmpty: an element of
removed 0 yields `k : Fin (Bhandles 0).three`; `Fin.cast initialEmpty k` is empty.
The PORT proof is compiled as port_removed_zeroR4. The original module is not
in the fixed H3 environment; apply the identical finite-index elimination there.
Then exchangedCarrier at zero has no removal term. Preserve the successor
addition term and all side markings. No B0 boundary term has been discarded
without the explicit initialEmpty field and its still-open H2 producer.

## Exact H45 compile gate for the owner

Fixed-environment import probe 033-H3ImportsR4 fails: H45Assembly is not in
LEAN_PATH. No environment was edited and no H45 integration success is claimed.
The exact owner-side regression source is `dev/probe/H3OwnerH45CheckR4.lean`.
It imports H45Assembly and H3AssemblyR4, applies H5Output.portH5 with all side
conditions, checks toPort_movedDescending/movedAscending/removed/added, and
transfers the pairing to an H6 kept point. Run it with the owner's authorized
probe wrapper after making the R4 object visible through that owner's approved
environment. Adapt movedAscending to complexAscending when applying the edits
above, then add the finalBelt carrier equality check. All gates must exit 0;
the present missing-module probe is not a successful action-to-H6 check.
