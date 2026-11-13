# REVIEW — LEAD-CL-REVIEW-H6: frozen §10 H6 chunk targets

Reviewer: Claude (Opus 5.5), independent; 2026-11-13. Reviewed: `research/git_claude/lead_h6_one_chunk` at `4c2b522cf`
(frozen hashes match `TARGET_FREEZE.sha256`: TopChunkTarget `de57a7db…`, OneChunkTarget `534d3803…`).
**The original theorem `poincare_4d_topological` remains INCOMPLETE.** Nothing here proves an open target.

## Verdict table

| # | Question | Verdict |
|---|---|---|
| 1 | `cancellationProductTarget` true as stated; leaves C1–C5; is any field of `CancellingPresentation` unsatisfiable? | **PASS.** True as stated (ARGUED). C3's dimension-4 instance COMPILED. No field is unsatisfiable by a genuine cancelling pair (ARGUED); no `False` derivation exists to give. |
| 2 | Honesty and sufficiency of `TopCertificate` | **PASS_WITH_SCOPE.** Honest and not too weak: charts cover every point, and the boundary is pinned to the faces. Downstream (BG/PE/H7) never reads it. It is only the hypothesis of C, and C uses only `lower_manifold`. |
| 3 | `Itinerary`: faithful, or does it assume the conclusion? | **PASS_WITH_SCOPE.** `two_legs`, the bottom marks and the windows are a faithful formulation. `unique` (and `rooted`) are necessary consequences of the bridge's own output (COMPILED). So the global injectivity half of Freedman's "follow the product lines" is assumed, not proved. The author says so openly. `side_eq` and `unique` cannot be checked against the text: Diagram 10.6 is blank in the local source. |
| 4 | `oneChunkExchangeTarget` as open port | **PASS_WITH_SCOPE.** Correctly scoped as an open port. Not vacuous. Not trivially false (ARGUED). Pinning gaps are listed under F4. |

**Overall: PASS_WITH_SCOPE** (no MAJOR, no BLOCKER). The required changes R1–R5 are all to records and documentation. None changes a frozen statement.

## Compiled evidence

- Official module `source/RevH6Check.lean` (sha256 `6ef63ee6…89c2`), receipt `build/RevH6Check-001.json`, exit 0, olean
  sha256 `b118e2dd…930b`. Axioms of both theorems: `[propext, Classical.choice, Quot.sound]`. No sorry/admit/axiom.
  - `revH6_lower_open_image` (Q1/C3): for `Z : RelTriad U` with `c : TopCertificate Z` (any `P` with `T2Space`,
    `ChartedSpace Euclidean4`), a map `f : Euclidean4 → Z.lower` that is continuous and injective on an open `V` and avoids
    the side has open image. Uses only `c.lower_manifold` and
    `DifferentialGeometry.Topology.invariance_of_domain_isOpen_image`. (Probe run 003-RevH6IoD; first attempt.)
  - `revH6_blockCharts_injective`, `revH6_unique_of_bridgeConclusion` (Q3): every `CompactBlockCharts` is globally
    injective (from `overlap` + `incidence`). Hence any `D` satisfying the first two clauses of
    `chunkTrajectoryBridgeTarget` forces exactly the `Itinerary.unique` law for the same `base/start/stop`. (Probe run 005.)
- Probes 002 and 004 printed definitions only (`Handle k = Disk k × Disk (5-k)`, `Foot`, `FreeFace`, `TriadProductR3 = TriadProduct`,
  `CompactBlockCharts`, `CappedCylinder`). There were no failed probes on any topic (004 contained one deliberately unknown `#print` name).

## Findings

### F1 (Q1) — `cancellationProductTarget` is true as stated (ARGUED; C3 COMPILED)
`TopChunkTarget.lean:145-147`, presentation `:82-125`. My leaf-by-leaf reading:
- **C1** (ARGUED, sound). `cell2_base`/`cell3_base` (`:96,:98`) give that a cell meets the collar only in its foot, at
  time 1 and off the side. `crossing_only` (`:118-120`) together with `across_glue` gives three things:
  (a) the non-crossing part of a 3-foot (`acrossCo` interior × D²) lies in the collar top;
  (b) different pairs are disjoint, because `matching` is an equivalence and the cells are jointly embedded;
  (c) the only 2/3 contact is the box `across(D²)×D² ↔ D²×along(D²)`.
  Compact-to-Hausdorff gluing gives the quotient. Point-set only.
- **C2** (ARGUED, true, the bulk of the work). The glued pair is `D²×D³ ∪ D³×D²` along a box. The box is standard
  because of the complementary-disk fields (`:106-115`): `across` and `acrossCo` form two disks glued by the identity
  on S¹, so (S², across(D²)) is standard without Schoenflies. The attaching region is
  `E = S¹×D³ ∪_{S¹×along(D²)} acrossCo(D²)×D² ≅ D⁴`. The pair is a 5-ball with E and its complement as complementary
  4-balls in its boundary, so a lens model `{0 ≤ u ≤ τ}` rel E exists. I checked `upper_eq` (`:121-125`) point class by
  point class against "(top − int E) ∪ (rest of pair boundary)". It agrees: seam points with ‖a‖<1 are removed through
  `cell3 '' openFoot 3`, and the corners S¹×S² and the `‖a‖=1` points stay. Size L, as PROOF_DAG says.
- **C3** (COMPILED, `revH6_lower_open_image`). The lead's decision holds: the dimension-4 instance applies to the
  `lower_manifold` charts of `Z.lower`. PROOF_DAG Risk 1 (`PROOF_DAG.md:97`) and the C3 row ("availability NOT checked",
  size L) are now outdated: C3 is size S.
- **C4** (ARGUED, sound, with one point the DAG should state). The construction is: extend τ by 0 off E, then rescale
  `[0,1+τ(x)] → [0,1]` fibrewise. This needs **no tameness of ∂E inside the lower face**: the foot boundary may be
  wild and the argument still works. Continuity of the extended τ is the pasting lemma on the closed sets `E` and
  `closure(L∖E)`. Their overlap is `frontier E ⊆ E ∖ image(int E) = image(∂E)`, where τ = 0; this inclusion needs only
  C3. The rescaled map is a continuous bijection from a compact space to a Hausdorff space. Each `E_k` is compact and
  off the closed side, so τ vanishes near the side and the side clause survives.
- **C5** (ARGUED, sound). `base_lower` gives `TriadProduct.lower`. `upper_eq` gives `.upper` (through C2's
  identification). `base_side`/`base_side_iff` give `.side`.
- **Satisfiability of `CancellingPresentation`** (ARGUED). The standard smooth-with-corners cancelling pair in
  `L×[0,1]` satisfies every field. In particular `crossing` is the usual "attaching tube = core disk × normal patch of
  the belt sphere". `crossing_only` holds after thinning the matched 2-handle around its cocore and thinning the 3-tube;
  only the belt and attaching spheres need to be fixed sets. No `False` derivation exists, so none is offered.
- Minor: no instance with a nonempty handle family is compiled (`PROOF_DAG.md:104`). Truth rests on C2 as argued above.

### F2 (Q2) — `TopCertificate` is honest; it is a hypothesis only (ARGUED)
`TopChunkTarget.lean:52-72`.
- Not too weak. `manifold` (`:56-57`) has a chart at every point, and its boundary clause pins `Z.boundary` to the
  manifold boundary (boundary invariance). `lower_manifold` and `upper_manifold` chart every off-side point, and
  `edge_manifold` charts every edge point. The three collars and the four neat-corner clauses hold for an honest
  product `L×I` with `side = ∂L×I`: the side collar is (collar of ∂L in L)×I, using Brown's collaring theorem, and the
  `open_image` clauses hold.
- Sufficient downstream, vacuously. `ChunkTrajectoryBridge.lean` never reads `certificate`, and `OneChunkReductions.lean:29`
  only forwards it. BG/PE/H7 consume `TriadProduct` and `Itinerary`. Within branch C only `lower_manifold` is used (C3).
- Scope notes: `closed_embedding` (`:53`) is redundant, because `carrier` is compact in a Hausdorff `W U`. The lower face
  is not certified as a manifold near the edge; nothing needs that. The side-related fields are exercised only vacuously:
  the sole sanity instance has empty side (`OneChunkSanity.lean:251-259`). I argue they are satisfiable, but a compiled
  nonempty-side instance would raise this to evidence.

### F3 (Q3) — `Itinerary` assumes the injectivity half of the conclusion (COMPILED + ARGUED)
`OneChunkTarget.lean:82-104`; SPEC §7.
- Faithful parts. `two_legs` (`:91`), `start = 0 ∨ stop = 1`, together with `window`, `forward`, `backward` and
  `continuation`, is a correct formalization of "never through more than two Z_i's" (F:3902-3904): a line that
  starts at the bottom and stops before 1 continues into a chunk whose leg must end at 1. The bottom marks
  (`rooted`, `start_zero`) and the affine windows are a correct formalization of the interval normalization.
- Assumed part. `unique` (`:103-104`) is global injectivity of the marks. `revH6_unique_of_bridgeConclusion` shows
  that the bridge's own output forces it, and `rooted` likewise follows from the bridge's third clause (ARGUED, a
  one-line consequence of `affineTime_zero`). So the proved `chunkTrajectoryBridgeTarget_holds` does derive
  surjectivity, the homeomorphisms and properness. It does **not** derive "product lines do not collide"; that sits
  in T1e. This is not circular, and the author flags it honestly (`SPEC.md` §7, `PROOF_DAG.md:101`). But it means
  ROWS row 13 must not count the bridge as discharging uniqueness. By the standard of ROWS_STATE line 131, T1e is
  load-bearing.
- Diagram 10.6. The local text (F:3605) has the caption "DIAGRAM 10.6" with no figure. Spec 0 (F:3608: the diagram
  "accurately represents incidence") and Spec 2 (F:3611-3613: regions with vertical sides carry a product) are the
  only printed content. Neither `unique` nor `side_eq` (`OneChunkTarget.lean:165`) can be confirmed or refuted from
  the local text. F:3855-3866 and F:3889-3893 say that only 3-/2-handles of blocks are exchanged and that blocks lie
  inside chunks (F:3594 "blocks B_i ⊂ z_i"). That is consistent with `side_eq` but does not prove it. The status is
  UNVERIFIABLE-LOCALLY, as the author says.

### F4 (Q4) — `oneChunkExchangeTarget` is correctly an open port (ARGUED)
`OneChunkTarget.lean:160-181`.
- Not vacuous. `exchange` pins the carrier to R3's formula. `certificate` then requires that set to be a compact
  5-manifold whose manifold boundary is `lower ∪ side ∪ upper`. `descending_eq` pins the attaching spheres to the
  action's `movedD`. No trivial inhabitant exists for a nondegenerate action.
- Not trivially false. `kept` + `crossing` is consistent with `WhitneyActionR3.delta` (`Section10ActionR3.lean:51-60`):
  the crossing centre `cell2(matching k,(0,along k 0))` lies on the belt sphere, and on `movedA` for honest indices.
  `crossing_only` matches delta's disjointness for unmatched pairs. `matching_eq` is consistent because
  `N.matching i` is an `Equiv`. Getting from delta to tube level (N1) needs the thinning argument of F1 plus local
  standardness at the kept point. That is an upstream obligation, correctly listed.
- Scope gaps (not errors). `triad.lower` and `triad.upper` are not pinned to any R3 face; only their union with the
  side is fixed, via the certificate. K-component belt spheres are unpinned (`:173`, E4). Both must be tied down when
  `SharedSeams` and the `Itinerary` are produced (F2/T1a), or face choices could be made inconsistently across chunks.
- R3 inheritance (ARGUED, low confidence, OCR-limited). R3 removes/adds **B-handle** traces moved by `Bmove`
  (`Section10ActionR3.lean:66-69`), while the cancelling 3-handles are **X** descending spheres moved by `Xmove`. The
  OCR of F:3862 and F:3893 reads the subtracted handles as "{X_i}". This is R3's role assignment, not this package's.
  The lead should reconcile it with the printed text when R3 is next revised.

## Required changes
- **R1** (PROOF_DAG). Mark C3 as available via `DifferentialGeometry.Topology.InvarianceOfDomainManifold`, size S
  (receipt `RevH6Check-001`), and retire Risk 1. In C4, state explicitly that the zero extension of τ needs only C3 and
  the pasting lemma, with no tameness of ∂E in the lower face.
- **R2** (ROWS row 13 / PROOF_DAG T1e). Record that `Itinerary.unique` and `rooted` are consequences of the bridge
  output (`revH6_unique_of_bridgeConclusion`). The proved bridge therefore does not discharge trajectory uniqueness, and
  T1e carries the global content of F:3902-3904.
- **R3** (SPEC §4 / DAG E). List as scope that `ExchangedChunk` leaves `triad.lower`/`triad.upper` and the K-component
  belt spheres unpinned, and name the later obligation that ties them to `SharedSeams`/`Itinerary`.
- **R4** (evidence, recommended before relying on non-vacuity). Compile one sanity instance with nonempty side and
  one instance with one cancelling pair. Today only the empty-side, zero-handle instance exists.
- **R5** (lead, R3). Check the B/X role assignment of `removed`/`added` against the printed exchange formula F:3893.
