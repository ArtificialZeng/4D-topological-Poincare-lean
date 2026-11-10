# Independent review: compact triad interface and §10 skeleton R2

2026-11-11. LEAD-CX-REVIEW-TRIAD-R2. Codex, independent reviewer under Claude's lead.

**The triad presentation excludes both requested honest examples.** In scratch, a `RelativeModification` forces `Z.upper = ∅`; a final 3-handle gives a contradiction even without assuming a nonempty upper face. R2 corrects several first-review defects, but still consumes the independently mutable R1 relative-presentation prototype. The new canonical incidence is not connected to that consumer.

## Evidence convention and scope

**ARGUED is the default for every assessment, verdict, source interpretation, proposed fix and recommendation below.** Only statements expressly labeled **COMPILED** assert successful scratch checking, in the limited form described. File hashes and receipt comparisons are **ARGUED mechanical checks**, not Lean proofs. Failed attempts are explicitly identified and are not passed results. Scratch is not official proof evidence, a dependency-closure rebuild, or evidence that any geometric node exists.

All writes were confined to this review directory; Lean files, runner archives and any scratch objects are under `dev/probe/`. No reviewed file, environment, registry or Git state was changed. No installs, sub-agents, session control, external messages or internet sources were used. The supplied Freedman text was read locally. No research skill workflow was needed beyond the user's explicit review protocol.

Abbreviations, all relative to `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/`:

- **CG**, **PT**, **PP**: `lead_triad_interface/source/CompactTriadGeometry.lean`, `TriadPresentationTarget.lean`, `TriadPresentation.lean`.
- **G2**, **P2**, **C2**, **T2**, **L2**: `lead_section10_skeleton/source/Section10GeometryR2.lean`, `Section10PairingR2.lean`, `Section10ControlR2.lean`, `Section10SkeletonTargetR2.lean`, `Section10SkeletonR2.lean`.
- **G1**: the imported R1 `lead_section10_skeleton/source/Section10Geometry.lean`, consulted only to understand types still used by R2.
- **R1 review**: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md`.
- **F**: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

The R1 review's findings table and design packages 1 and 2 were the acceptance specification. Both `revision2/` reports, validation documents/script, all six R2 modules and `SKELETON_R2.md` were inspected. The validation script was read, not run, because it writes into the reviewed scope.

## Package verdicts

| Package | Verdict (ARGUED) | Decisive reason |
|---|---|---|
| A. `lead_triad_interface` | **BLOCKER** | **COMPILED:** `RelativeModification` implies empty upper face and admits no final 3-handle. Neither a nonempty no-handle product nor a cancelling 2/3 pair can inhabit the full interface. Canonical incidence and the conditional projection remain useful separately. |
| B. `lead_section10_skeleton`, R2 | **MAJOR** | The augmented indexing, buffered control, mandatory action fields and endpoint reuse pass within their conditional scope. However H2 and the exchanged-boundary target still use R1 `Relative23`, whose boundary can be freely replaced; no typed connection to A exists. Trace/return geometry also remains outside the concrete ports. |

The B verdict concerns readiness as a mathematical interface for the next geometric proofs. Its explicitly advertised status as an incomplete conditional schema is honest. The small proved lemmas and H7–H9 reuse are retainable with **PASS_WITH_SCOPE**; there is no claim here that those implications are false or that the authors claimed an unconditional node.

## Disposition of every first-review finding

IDs below follow the order of the eleven rows in the first review's findings table. Status is a semantic **ARGUED** judgment; the last column distinguishes scratch checks from remaining arguments.

| ID | First-review finding | Status | New disposition and verification |
|---|---|---|---|
| F01 | X-only nonsingular pairing forces equal X handle counts | **FIXED** | P2:35–36,107–111 and G2:51–54 use honest X ascenders plus actual K-component types. **COMPILED:** the cardinal equality is augmented; a nonempty plus-component type implies `Xthree ≠ Xtwo`. Geometric signs/nonsingularity existence are still open. |
| F02 | Seven uninterpreted relations prevent H1–H6 certification | **PARTLY** | Concrete action and control obligations were added, but G2:200–220 still contains arbitrary supplier/geometry predicates. Naming a predicate `lead_triad_interface` does not make it that interface. |
| F03 | Faces, handles, matrix and homology generators unrelated | **PARTLY** | A now defines actual pair-map incidence and generator equations. **COMPILED:** its old boundary-update witness is rejected. But A has the consistency blocker, and R2 retains G1:123–140. **COMPILED:** R2 prototype boundary erasure and a forged exchanged-boundary comparison still work. |
| F04 | Deep standardness, framing and same-track return unnamed | **OPEN** | G2:67–88 retains charts/returns but supplies no equation relating their tracks or Whitney framing. G2:210–213 leaves the full contract external. Correctly acknowledged; design package 3 was not implemented in either reviewed package. |
| F05 | H5 loses chosen H4 witness; H6 loses chosen isotopy | **PARTLY** | T2:31–46 retains H and I as indices; movement uses these I maps. Actual chart-to-action and original-handle-to-trace equations remain pending. **COMPILED:** raw B handle traces can still be replaced by empty sets. |
| F06 | Identity GrandIsotopy satisfies all concrete action fields | **FIXED** | G2:144–165 requires off-B and geometric-delta equations with transverse charts. **COMPILED:** the old identity-action constructor is rejected; an initial B intersection cannot remain fixed by a valid action. Identity ambient containers remain valid, and an already-clean configuration may legitimately need no motion. |
| F07 | Interior-tail control described as closed-tail control | **PARTLY** | L2:19–55 fixes the conditional buffered closed-tail lemma and records selection `3n`, preserving parity/cofinality. **COMPILED:** exact typed use and safety replay. Preservation by exchanges is still open, and H2 consumes E.raw without an equation using E.selected. |
| F08 | Seven/fourteen counts do not identify diagram/slab stages | **PARTLY** | G2:32–45 names M1, M8, M2 and separates first death from six more. Their mini-slab identities and Diagram 10.6 endpoint transcription remain absent. No primary scan was supplied; F still omits the relevant graphics. |
| F09 | Carving, exchange, full trajectories and seams unchecked | **PARTLY** | G2:179–195 defines removed/added sets from endpoint images, improving dependence on I. Source traces remain unconstrained, Z is still a raw `RelTriad`, and collared exchanges/marked trajectories/H6→H7 remain open. |
| F10 | Stale description of candidate standardness as a raw/closed target | **FIXED** | `SKELETON_R2.md` §4 and revision2 reports correctly describe the retained open pair, open normal disk and distinct stronger marking target. No redundant closed-to-open repair is proposed. |
| F11 | H8 scope confused with fully relative general theorem | **FIXED** | T2:50–52 and reports explicitly retain the specialized unmarked terminal product. **COMPILED:** all four endpoint implications still type-check with the existing universal/universe binders. |

## Findings by severity and concrete fixes

| Severity | File and line | Finding | Concrete fix |
|---|---|---|---|
| **BLOCKER — inconsistent intended presentation** | CG:133–144; PT:136,139,144 | **COMPILED:** every final 3-handle has a foot/free-face corner that is simultaneously in `Old threeLayer` and `Z.upper`. `middle_sublevel` gives function ≤ cut1 there, while `upper` gives 1 and `cut_order` gives cut1 < 1. With no final 3-handles, `upper_eq` puts every upper point in Old, giving the same contradiction. | Redesign the interface between characteristic handles, regular sublevels and outgoing faces. Include regular product collars/rounding and explicit comparison maps, or compare a handle spine/adjunction to a regular sublevel by a relative deformation equivalence. Do not equate an unrounded full free face with a later constant-level outgoing face while retaining exact old-sublevel equality. Compile a nonempty no-handle product first, then one elementary handle/cancelling pair. |
| **HIGH — canonical supplier not consumed** | G2:204; T2:20–22; P2:118–121; G1:123–140 | H2 still quantifies a raw Blueprint, and the comparison target takes its mutable `Relative23.boundary`. **COMPILED:** given any q, C and matching index equivalences, replacing only C.boundary by the reindexed q-map proves the target. This proves no geometric comparison. | After A is repaired, export a typed presentation/sphere adapter whose boundary is definitionally A.incidence. Replace the P2 comparison's C argument with that tied object, and bind Blueprint's presentation maps/bases to it. If using a temporary legacy export, require the canonical incidence equation in the export type. |
| **HIGH — chosen maps retained but geometric relation absent** | G2:62,67–88,156–165,179–180,210–220 | Indexing solves erasure of the identity of H/I, but not their geometric compatibility. `returned` is unrelated to `chart` by any track equation; `BhandleTrace` can be empty with all raw T fields intact. Mandatory action equations do not refer to the returned chart formula. | Supply the separate framed-return contract on these exact maps, actual trace exports from relative handles and the chart-to-endpoint compatibility. Derive trace images from those maps, rather than treating an unconstrained set as a verified handle. Keep products as outputs of cancellation. |
| **MEDIUM — oriented intersections remain unsigned geometry with free labels** | P2:89–108 | Actual finite hit sets are tied to images/main-section preimages, but ±1 labels are not constrained by orientation or local transverse charts. **COMPILED:** all signs can be reversed while keeping the hits and maps. | Add oriented local-sheet data and a sign comparison, or explicitly keep this as an unverified coefficient port until the geometric supplier provides that comparison. Do not use the raw port as a proved integral intersection invariant. |
| **MEDIUM — normalization included before the declared nonsingularity node** | G2:51–54; T2:26–28 | **COMPILED:** `passBasis`, `passMatching`, `pass_delta` imply `(T.intersections i).Nonsingular` for every T. Thus the explicit nonsingularity conjunct of H3 adds no condition. | Split the raw signed system/nonsingularity output from handle-pass normalization and its geometric realization. Prove nonsingularity using the exchanged-boundary comparison, then construct passes and post-pass spheres. Alternatively document H3 as already including normalized pass data, without suggesting its separate conjunct proves nonsingularity. |
| **MEDIUM — selected control not consumed** | C2:30–44; T2:20–22; G2:204–205 | The buffered selection is stored, but H2 still takes `Blueprint R E.raw`; no field identifies its tails/indices with `E.selected.index`. Existence of selected closed controls does not make arbitrary raw blueprint indices use them. | Export the selected improved-end family, or require explicit index/trace equations in the blueprint adapter and exchange-preservation contract. Keep the proved buffering lemma. |
| **MEDIUM — remaining geometric assembly** | G2:191–195,200–220; revision2/REPORT.md, “What remains DESIGN-OPEN” | The revised predicates remain an unfinished specification: neat improved ends, exact slab incidence, full framed tower coverage, collared exchange and marked seam/trajectory gluing are absent. | Freeze the remaining concrete contracts against actual source maps, one bounded supplier at a time. Do not infer these from local finiteness, products projected from C, or the bound of two chunks. |

The remaining rows are limitations of the raw ports, mostly openly documented. They are not discoveries of an unsafe axiom or of a false proved endpoint implication. The normalization row is a new phase/dependency defect, not an unjustified X-only rank constraint: algebraically it is compatible with a unimodular augmented pairing. No circular theorem has been proved in R2; projecting assumed product or normalization data would remain conditional.

## A. Geometry, homology and instantiability

**ARGUED — compact triad geometry in isolation.** CG:13–14 has the correct real dimension 4+1 and supports two independent boundary coordinates. CG:47–68 requires a smooth corner manifold, smooth inclusion with injective differential into the literal W, intrinsic-boundary coverage, disjoint horizontal faces, chart equations on whole neighborhoods and collars smooth in both directions. These replace the old arbitrary boundary sets with meaningful geometric data. Faces use the correct four-dimensional half-space model. This is a reasonable underlying triad design, not a boundaryless surrogate. I did not construct a standalone `CompactTriad` instance or prove that its fields alone are inconsistent. The chosen side product at CG:69 is only a homeomorphism; if later smooth collar/product transport is required, its smooth compatibility must also be supplied. Separate chosen face collars are not a stated commuting corner-collar system.

**COMPILED — precise full-interface obstruction.** `dev/probe/TriadConsistency.lean`, successful run004, proves:

```lean
no_three_handle (F : RelativeModification R Z D) (j : Fin D.three) : False
no_handles_no_upper (F : RelativeModification R Z D) (h : D.three = 0)
  (x : Z.carrier) (hu : x ∈ Z.upper) : False
modification_upper_empty (F : RelativeModification R Z D) : Z.upper = ∅
```

The explicit corner uses the first unit coordinate vector in `Disk 3` and `Disk 2`; their norms are proved to be 1, with no extra existence hypotheses. `threeLayer.seam` puts its cell image in Old, and `threeLayer.upper_eq` puts the same point in Z.upper. Only ordinary equations/order facts and the standard three axioms are used. No critical-point or homology assumption is needed for this contradiction.

**COMPILED:** the same successful file contains both requested test-case exclusions: `D.two = 1 ∧ D.three = 1` implies False from F; `D.two = 0 ∧ D.three = 0` and nonempty upper imply False. Thus no honest nonempty product example can be supplied for the complete `ActualRelativePresentation`, whose `modification` field includes F. The unsatisfiable combination is specifically **PT.middle_sublevel + PT.upper + PT.cut_order + CG.RelativeLayer.upper_eq/seam**, not an inability to find a tactic or a missing smoothness library. An empty carrier is not an honest replacement example. This does not disprove Freedman's construction.

**ARGUED — why the repair needs geometric thought.** Attaching a closed characteristic handle to a preceding stage gives a topological adjunction with seams. It does not make every point of its free face a later regular level while every seam point stays at/below the old cut. Regular cobordism levels need collar regions and a compatible rounding. The no-handle case additionally needs room between the middle cut and height 1. Simply deleting a contradictory field would destroy the intended comparison; the characteristic model versus regular-sublevel comparison must be specified instead.

**ARGUED — incidence and relative homology are substantially improved.** PT:32–60 defines the actual cell pair maps and incidence as the composite of the three-handle basis, the canonical pair connecting map, the inverse old-image inclusion, the quotient to the two-handle pair and the inverse two-handle basis. PT:44–51 forces each basis vector to be the image of its oriented handle generator. PT:76–78 gives a lift only on cycles, a commuting square and injectivity of the canonical quotient. With fixed filtration/orientations these are not arbitrary maps on unrelated modules. The lift is unique by the supplied square/injectivity. Establishing the bases and lift from attachments remains an actual excision/exactness construction, not an existence theorem in this packet.

**COMPILED:** `S.boundary = 0 ↔ incidence H = 0` is definitional, and `{S with boundary := 0}` is rejected for A's revised record. The replayed audit checks incidence/boundary/class-map methods are definitions rather than mutable record projections. The projection target and `relativeClassLift_unique` pass the safety/type audit. **ARGUED:** these positive algebraic facts do not repair the geometric contradiction or prove agreement with signed transverse intersections, which the SPEC correctly leaves open.

## B. Replayed vacuity witnesses and new R2 limitations

**COMPILED, run011 (successful positive/negative tests), run014 (expected rejection diagnostics):**

| Witness | A, new triad record | R2 skeleton |
|---|---|---|
| Boundary erasure | Structural update is rejected; zero boundary requires the canonical incidence to be zero. | `{Q with boundary := 0}` still constructs the legacy `Relative23` used by Blueprint/P2. Same sphere maps are retained. `forgeBoundary` also proves the P2 comparison after a coefficient-only update. |
| Identity isotopy | No Whitney action is defined in A. | `identityAmbient` is valid. The old empty-support Whitney-action constructor is rejected for missing `offB` and `delta`. The compiled obstruction lemma rules out a stationary B intersection for every valid action. No full clean-configuration identity action instance was constructed here. |
| Equal handle counts | No equality of two/three counts is a field; no honest full instance established because of the obstruction above. | The old `T.pairing.finrank_eq` proof is rejected. The valid consequence is `three = two + (card π₀ Kplus + card π₀ Kminus)`. If the plus-component type is inhabited, the old equality is false, conditionally on T. This is not a construction of T. |

**COMPILED:** `eraseTraces T` replaces all B handle traces by empty sets and remains a `MiddleTowersR2 B`; `reverseSigns q` keeps the hit sets and reverses every sign. Empty `TowerFamily S` is still constructible for every S. These are raw-port diagnostics; the pending `whitney_geometry` predicate could reject them once it has a concrete implementation. An arbitrary permissive predicate cannot remove the mandatory action equations.

**ARGUED — connection to Freedman.** F:3821–3843, printed p.449, uses the total A collection, including pushed K components, before proving integral nonsingularity and making handle passes. F:3863–3874, p.450, identifies that pairing with the six-dimensional exchanged chunk's relative boundary. The new index set correctly reflects the first point. A self-chosen legacy boundary cannot establish the second. F:3875–3904 then needs framed threading, actual return, Whitney action, handle exchange, cancellation and marked product trajectories. R2 labels those constructions open and still needs them.

**COMPILED:** the four R2 final implications type-check unchanged: H7→H8, OwnH7→OwnH8, OwnH8→H9 and OwnH7→H9 at universe u. Their transitive axiom audit passes. **ARGUED:** no H6→H7 adapter or unconditional product is present; same W is preserved, but exact relative Morse provenance is not inferred merely from that ambient type.

## C. What the actual Morse realization supplies

The inspected source is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean:23` and its finite/countable attachment imports. The terminal scope supplied in the brief imports this object. `OriginalRealization U` has original all-stratum Morse data, not an improved relative 2/3 presentation of the B/X pieces.

| Required ingredient | Existing supplier or required construction | Verification |
|---|---|---|
| Literal ambient W, its original smooth structure, function and physical ends | `CappedBoundary.cappedChartedSpace`, `CappedBoundary.isManifold_capped`; `R.function`, `R.data`, baseline equations, retractions/deformations | **ARGUED** source/type inspection; **COMPILED** imported record/type and safety checks. |
| Compact original sublevels and cofinal containment of a compact proposed carrier | `R.data.sublevels`, `R.exhaustion`, `R.exhaustion_eq`; `CompactExhaustion.exists_superset_of_isCompact` | **COMPILED** final `ActualProvenance.lean`: every assumed compact Z is contained in some R.exhaustion n, and exact sublevel equality is reused. |
| Actual original finite-stage points and physical traces | `CountableBufferedAttachments.stages(...).homeo` and `.ends`; `R.point`, `R.ends`, `R.closed_stages` | **COMPILED** exact R.point use in final provenance file; other trace statements **ARGUED** from the source. |
| `RelativeModification.originalIndex/toOriginal/same_point` after a compact carrier exists | Choose n by exhaustion; map the carrier into `{g ≤ level n}`; compose with the inverse original stage homeomorphism; use R.point | **ARGUED** explicit construction from existing inputs. A direct scratch adapter failed to elaborate; it is not reported as compiled. Only its containment and same-point ingredients were successfully compiled. These failures do not show this field mathematically impossible. |
| Original attaching adjunctions and seams | `CommonFiniteData.attachingAt_original_point`, `.stage_seam`, `.stages_succ_lower`, `.stages_succ_cell`, `.homeomorph_ends` in `actual_finite_common_critical_attachments/CommonFiniteIteration.lean:36–96` | **ARGUED** source inspection. These compare original cut cells and physical traces, not intrinsic outgoing faces of a modified relative triad. |
| Compact B/X carriers; lower/upper/side face labels; corner atlas and collars | **NEW:** improved-tail/slab construction, intrinsic-face/rounding theorem and compact-triad producer | **ARGUED:** absent from R. A raw original g-band is not automatically the parity-labeled relative triad of F:3564–3618. |
| Initial collar, pure 2/3 attachment filtration and actual middle | **NEW:** relative handle normalization/modification and intrinsic outgoing-face bridge, preserving actual points/physical boundaries | **ARGUED:** the original inputs allow all strata/indices. Restricting their critical list does not produce this data. The currently frozen exact-sublevel formulation must first be repaired. |
| Marked belt/attaching tubes, smooth coordinate comparisons | **NEW:** same-cell marking/normal-tube construction on the repaired middle | **ARGUED:** A states equations but R does not supply their witnesses. |
| Oriented handle bases, cycle-class lift, signed intersection comparison | **NEW:** attachment excision and pair/triple exactness comparison, plus oriented local-intersection theorem | **ARGUED:** relative singular maps exist, but the required basis/lift/comparison producers do not. |
| Allowed relative modification and protection | **NEW:** actual controlled modification/handle-operation construction | **ARGUED:** PT's continuous comparison with an arbitrarily selectable protected set is only modest function provenance, as SPEC explicitly admits. It does not certify allowed moves or a proper global modification. |

Consequently **the interface does not currently apply to the actual B/X slabs**. There are both missing constructions and the independently compiled inconsistency. No theorem from R supplies those slabs merely by restriction. The same-point finite-stage comparison is the easy reusable provenance portion, not a substitute for the intrinsic-face construction.

## D. Three next bounded tasks, in order

These are **ARGUED recommendations requested by the brief**, not dispatches or a change of leadership/priority. Each is a finite design/conditional-bridge task with existing inputs; none promises the deep existence results.

1. **Repair and instantiate one relative triad/filtration.** Inputs: the frozen A definitions, standard disks/adjunction API, existing original sublevels/finite-stage homeomorphisms and the compiled obstruction in this review. Separate characteristic attachments from regular outgoing levels using explicit collar/rounding comparisons. Deliver a revised target and a nonempty no-handle product instance, then an elementary-handle or cancelling-pair consistency instance before freezing. Retain canonical incidence and generator equations. This task does not construct the improved B/X family from R.
2. **Connect the repaired canonical presentation to R2's augmented comparison.** Inputs: A's incidence/pair maps, R2's actual K-component index types and XSystem maps, and the existing original finite-stage point equations. Export one typed sphere/presentation bridge carrying actual carrier, handle labels, marked maps and canonical boundary; replace the P2 legacy comparison port. State the six-dimensional exchanged-boundary equality as an explicit open theorem on that tied presentation. Separate raw pairing/nonsingularity from pass normalization. Deliver the coordinate/reindexing lemma and tests rejecting boundary forgery; do not manufacture the geometric comparison or nonsingularity proof.
3. **Complete one marked framed-return/trace compatibility contract.** Inputs: existing `TowerIn`, `HandleThrough`, `handleThrough_of_modelTowerStandard`, and G2's chosen chart/returned/action ports. Require the actual Whitney framing/attaching collar, one nonsingular tube with equations on these exact endpoints, and actual B handle-trace export into the action. Give only conditional transport from a supplied adequate model chart/track. Keep controlled reembedding and actual open Casson-pair standardness as separate unproved inputs; no Whitney move, cancellation or infinite gluing is claimed. Coordinate with the separate threading-contract author through the lead, without duplicating their file edits.

## Verification and reproducibility

Every Lean invocation was exactly `python3 dev/probe/run.py dev/probe/<file>.lean [<file>.olean]` from this directory. Output objects, when requested, went to `dev/probe/objs/`. The runner archives the source and log for every attempt, enforces 240 seconds/8 GiB per process and uses the supplied official Lean4.35.0 with `autoImplicit=false`. No watchdog kill occurred. All failed attempts are preserved below; no failed file or auto-generated sorry from an error is counted as passed.

**COMPILED:** successful run004 proves the consistency obstruction with only `propext`, `Classical.choice`, `Quot.sound`. Successful run011 covers the replayed witnesses, forged legacy boundary, augmented cardinal formula, sign/trace diagnostics, normalization consequence and endpoint types. Run006 replays both authors' throwing audits in scratch: **332 triad-owned declarations** (159 geometry,167 target,6 presentation), exact frozen projection type and derived-map checks; **383 R2-owned declarations**, node/type/dependency checks and exclusion of the obsolete R1 MiddleTowers. All pass the owned safety and standard-three-axioms checks. The audit checks imported declarations, not a clean rebuild of the source/dependency closure.

**ARGUED mechanical checks:** all ten reviewed module source/snapshot/object/log/environment hashes match their latest successful author receipts. The 45 entries of R2's R1 preservation manifest match. This binds the inspected source to the imported objects. Initial `shasum -a 256 -c TARGET_FREEZE.sha256` passed for both frozen A files; the end-of-review recheck is recorded below. No other scope's validation script was executed.

### Current scratch files

| File | sha256 | Last exit | Meaning |
|---|---|---:|---|
| `dev/probe/ActualProvenance.lean` | `2d88f8c3e21ba38f3fd696e32e6b606065188e3a9d2825c398a6aa2580ec17ab` | 0 | PASS: existing compact-containment, stage point/sublevel equations and buffered-control inputs only. |
| `dev/probe/Inspect.lean` | `3c60d6d24b3b3028f34a0c32e94365f9f7a28cc7ca78e2e08f99094bad390335` | 1 | Lookup/type inspection; three unavailable helper names. Not a passed file. |
| `dev/probe/RejectedAttempts.lean` | `a0757373e1e88a5c303f10e56017bca9d8cc95a5aa361145a4468490689576e0` | 1 | EXPECTED FAIL: triad boundary update, old rank proof and raw identity action rejected. |
| `dev/probe/ReviewSafety.lean` | `a9c12f495c3d0b83b8bc49ea3bd901fd3effa85f7ab78abd307206b39ce48a99` | 0 | PASS: both throwing safety/type audits replayed (332 A / 383 R2). |
| `dev/probe/TriadConsistency.lean` | `2d352613a468c47eb175d51fb9732403862c62f2025cdcf17cd2c9936daecb47` | 0 | PASS: full upper-empty obstruction and both requested example exclusions. |
| `dev/probe/VacuityChecks.lean` | `9e8be1bff3e8552c5d3692ef6680df769ce10e7c647587988db85f8375f2c8aa` | 0 | PASS: final witnesses including forged boundary, erased traces and augmented-count inequality. |

### All archived attempts

Snapshot hashes below identify exactly the compiled attempt, including superseded failures. Logs are alongside each snapshot in `dev/probe/runs/<run>/log.txt`.

| Run | Snapshot sha256 | Exit | Disposition |
|---|---|---:|---|
| `001-Inspect` | `3c60d6d24b3b3028f34a0c32e94365f9f7a28cc7ca78e2e08f99094bad390335` | 1 | Lookup/type inspection; three unavailable helper names. Not a passed file. |
| `002-TriadConsistency` | `62a918daec936c52a9f0c9cd7acdac105822676c27c6b44d298826d47802b9d9` | 1 | Obstruction attempt; nonexistent Set lemma in the final empty-set proof. Not passed. |
| `003-VacuityChecks` | `f2c0d863064a2a4b8bc47927cbef1a09c14f9713cf416facd3dfaf1507ad6659` | 1 | Witness attempt; syntax error in compound negative test. Not passed. |
| `004-TriadConsistency` | `2d352613a468c47eb175d51fb9732403862c62f2025cdcf17cd2c9936daecb47` | 0 | PASS: full upper-empty obstruction and both requested example exclusions. |
| `005-VacuityChecks` | `3696054578bf4d60533e9f50ae6916315851e2d1611261813aed8350829c9e7c` | 0 | PASS: initial witness checks, sign reversal, normalization consequence and endpoints. |
| `006-ReviewSafety` | `a9c12f495c3d0b83b8bc49ea3bd901fd3effa85f7ab78abd307206b39ce48a99` | 0 | PASS: both throwing safety/type audits replayed (332 A / 383 R2). |
| `007-ActualProvenance` | `6ac9edee47936c9098dd297ca009654e886bb9cb7d216ec79d08d577abab6bac` | 1 | Adapter attempt; unavailable Homeomorph helper and existential syntax. Not passed. |
| `008-ActualProvenance` | `d8d27cdbd163a10e9dd8cdc22a9bc06a52739abffd2798c1baab91f824187369` | 1 | Adapter attempt; unknown free-variable elaboration error. Not passed. |
| `009-VacuityChecks` | `3fb8767f8bd61e532d8268e9260a5cba885ef4568d4193604721603310c40d9b` | 1 | Expanded witness attempt; forged-boundary simplification unfinished. Not passed. |
| `010-ActualProvenance` | `9854b444b32d3a60f92817a271290aa7405975726ec2a8ccb9caacdd2a60e6cc` | 1 | Adapter attempt; unknown free-variable elaboration error. Not passed. |
| `011-VacuityChecks` | `9e8be1bff3e8552c5d3692ef6680df769ce10e7c647587988db85f8375f2c8aa` | 0 | PASS: final witnesses including forged boundary, erased traces and augmented-count inequality. |
| `012-ActualProvenance` | `6c88f4c47c10fb607188494991b0a91fc36c699d83f51197f2046ed1f3a20a7f` | 1 | Adapter attempt; unknown free-variable elaboration error. Not passed. |
| `013-ActualProvenance` | `2d88f8c3e21ba38f3fd696e32e6b606065188e3a9d2825c398a6aa2580ec17ab` | 0 | PASS: existing compact-containment, stage point/sublevel equations and buffered-control inputs only. |
| `014-RejectedAttempts` | `a0757373e1e88a5c303f10e56017bca9d8cc95a5aa361145a4468490689576e0` | 1 | EXPECTED FAIL: triad boundary update, old rank proof and raw identity action rejected. |

### Reviewed source fingerprints

All hashes are SHA-256. Source/receipt binding was checked read-only as described above.

| Input | sha256 |
|---|---|
| `../lead_triad_interface/SPEC.md` | `de5d7684399fedd1111af43505fbc46134878346ced8725ce1d215a38909d26b` |
| `../lead_triad_interface/TARGET_FREEZE.sha256` | `f8f040cbedace81b75a1667aa5ae7784f035b9be9c2b06b1eab5149ae1e77278` |
| `../lead_triad_interface/source/AuditTriadPresentation.lean` | `235e053514a0a5f98ef80fd58e9c2e24b5076cea7a7bfc37fa2b8a54a64a8037` |
| `../lead_triad_interface/source/CompactTriadGeometry.lean` | `56e3ae9c3aaa68b97306d9bc326f1c77fbe7f73597e07076c20856778c3f883a` |
| `../lead_triad_interface/source/TriadPresentation.lean` | `3f9507b1cefd166a31138f03f14c4f8c46b91d86425ea56d12d005335313c769` |
| `../lead_triad_interface/source/TriadPresentationTarget.lean` | `9947fdcc58afb409d968be846fafbc5150c9f6dfd461b1f78150398e85e2865b` |
| `../lead_section10_skeleton/source/Section10ControlR2.lean` | `4f1519c371a5c28ba1f53eaac2819a5e028ba0c92650c24edf020e62cb4b3e4f` |
| `../lead_section10_skeleton/source/Section10GeometryR2.lean` | `d0fc8ec7f12c6bca2c327c6afd4ba02e5c49054e7ef4b5c252ed955225c1da58` |
| `../lead_section10_skeleton/source/Section10PairingR2.lean` | `1e12157dca03f00fbb0a40d76feb77b4bbc50caf085bf11d417b099c98a5be7e` |
| `../lead_section10_skeleton/source/Section10SkeletonAuditR2.lean` | `b96fd766f82df371aeb2a884ea050c3baec8de7d2dbaf2c95f5ada1205d8f24a` |
| `../lead_section10_skeleton/source/Section10SkeletonR2.lean` | `a0e0281e18bf1cbc4201ac3f95314ce65c20f487d52c3a9912e6f06bed73f165` |
| `../lead_section10_skeleton/source/Section10SkeletonTargetR2.lean` | `fcb2d47944d51637063f44b6917a74d736cfd0bd75f02932f38760ca99008df5` |
| `../lead_section10_skeleton/SKELETON_R2.md` | `b9de517774bc9977d8bb3e3f493f462198b41ec019371af2b646d00fe2297df2` |
| `../lead_section10_skeleton/revision2/HANDOFF.md` | `6b723aeb49d262818a014751ce46bb9da7672ca5a4e6a8feccdd1d4a5bf2635d` |
| `../lead_section10_skeleton/revision2/R1_PRESERVATION.json` | `02b5eda97fe99c6d623163cf4908aa212f14c0a8d0f4abf9b64e096805112922` |
| `../lead_section10_skeleton/revision2/REPORT.md` | `c9d4ec0b1c90c2d562047ef3f84437b37612eae7183f574ccaefd919561e73db` |
| `../lead_section10_skeleton/revision2/VALIDATION_R2.json` | `84933beb560fbc1d43ef2ae37b611012b802dd9222e93ed6134f0dc86a37a1dc` |
| `../lead_section10_skeleton/revision2/validate.py` | `76f7fea9beefbf764df7f27fa77d9302b61611e4da7e254c0e19806d0e73fa2d` |
| `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md` | `6effdb5ffddd4884d63e3639bd4ce6eef6f9289ca0fc8fcc51836326994b581f` |
| `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` | `c193ad29becf7f8e5b9976b27db82086e5653db5fd7cf5ac55f31d8f0de875cf` |

**ARGUED mechanical check — final freeze:** `shasum -a 256 -c TARGET_FREEZE.sha256` returned exit 0 again for `source/CompactTriadGeometry.lean` and `source/TriadPresentationTarget.lean`. Both equal the initial frozen values (`56e3ae9c…c3f883a` and `9947fdcc…e2865b`). The reviewed freeze and files were not edited.

No geometric H1–H6 producer, actual compact B/X presentation, Casson standardness, Whitney move, cancellation, H6→H7 gluing or unconditional original conclusion is certified by this review.
