# Independent review of §10 skeleton revision 3

2026-11-13. LEAD-CX-REVIEW-SKELETON-R3. Codex, independent reviewer under Claude's lead.

**Verdict: PASS_WITH_SCOPE.** The R2 MAJOR concerning independently replaceable boundary coefficients is **FIXED in R3's typed consumer**. The requested boundary, identity-action and trace-erasure templates fail with the intended type diagnostics. This accepts R3 as a conditional statement/adapter packet, not as a finalized geometric specification or a producer of any H1–H6 node. Its placement alias is still revision 1 and must migrate to the separately frozen, under-review placement R2. The corrected node/link table is in [MAP.md](MAP.md).

## Evidence labels and boundaries

Every semantic conclusion, status, mathematical source comparison, proposed correction, ownership statement and size estimate below is **ARGUED**, unless expressly labeled **COMPILED**. Mechanical file/receipt/commit checks are also **ARGUED mechanical checks**, not Lean theorems. **COMPILED** means the stated scratch check ran through this scope's authorized runner. It does not mean an official proof receipt, a fresh rebuild of imported sources, geometric existence, or independent acceptance of the placement R2 package.

Writes were confined to `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3`. No reviewed files, environment/configuration, toolchain or Git state were changed; no installs, network, sub-agents or dispatch occurred. Git was used read-only (`log`, `ls-tree`, `cat-file`) to check the earlier revisions against their commits. No reviewed target was proved. `poincare_4d_topological` remains INCOMPLETE. Handoff and created-file SHA-256 inventory are in `HANDOFF.md`.

Abbreviations under `lead_section10_skeleton/source/`: **C3**=`Section10CanonicalR3.lean`, **P3**=`Section10PhasesR3.lean`, **A3**=`Section10ActionR3.lean`, **T3**=`Section10SkeletonTargetR3.lean`, **L3**=`Section10SkeletonR3.lean`, **S3**=`Section10SupplierImportsR3.lean`. **R3** abbreviates their namespace `Poincare4D.Section10SkeletonR3`. External threading/collar/placement scopes are in `codex-3/research/git_codex/`. The first review and the R2 review were read against the supplied local Freedman text; source anchors below are text-file line numbers and printed pages.

## 1. Finding dispositions

| Finding | R3 disposition (ARGUED) | What is fixed, and what remains |
|---|---|---|
| **R2 MAJOR: canonical supplier not consumed; exchanged boundary freely forgeable** | **FIXED** | C3:42–61 requires the canonical carrier/face/middle/maps and incidence equation; C3:90–98 reads the canonical derived boundary. Every B/X presentation has this export at C3:73–74. **COMPILED:** old proof reuse/forgery fails. Actual six-dimensional comparison/existence remains open. |
| F01 X-only pairing/equal X handle counts | **FIXED** | P3:45–47 retains the augmented X + actual K-component index type from R2; P3:54–68 separates nonsingularity from passes. No Xthree=Xtwo constraint reappears. **COMPILED:** safety/type and raw/pass-dependency checks. |
| F02 uninterpreted geometric relations | **PARTLY** | Canonical and threading ports are now typed. T3:21–36 still contains six DESIGN-OPEN relations for protected exchanges, blueprint, oriented tower geometry, actual passes, formula origin and topological exchange. Their names do not certify their meaning. |
| F03 relative triads/handles/incidence/homology unrelated | **PARTLY** | Canonical incidence and marked tubes are tied through C3:42–57. Actual relative B/X construction, relative Morse provenance and B-class-to-tail basis comparison remain absent. The external full triad modification's previously compiled BLOCKER is not repaired by R3; R3 does not consume those blocked records. |
| F04 standardness, framing and return unnamed | **PARTLY** | P3:72–86 imports actual framed towers, chosen handles, same-track tubes and returned endpoints. This fixes the unnamed return-port defect. The placement/actual standardness/return producers remain open; the placement alias is outdated. No standardness is inferred from model transport. |
| F05 lost chosen H/I/maps | **PARTLY** | A3:47–50 enforces all-time coordinate action on the very returned charts; A3:67–70 moves the canonical source traces. **COMPILED:** unrelated return replacement fails; each trace label has nonempty image. Whitney formula meaning, post-pass tower attachment and collared exchange remain open. |
| F06 vacuous raw identity action | **FIXED** | Mandatory coordinate/offB/delta fields remain. **COMPILED:** the old identity constructor is rejected; an initial B intersection cannot stay fixed under a valid action. A genuine already-clean no-op remains allowed. |
| F07 closed-tail control and protected reindexing | **PARTLY** | C3:75–77 and L3:25–33 now identify blueprint tail indices with the stored selected sequence. **COMPILED:** exact selected-tail/control uses. Actual exchange preservation remains open. A further `selectedIndex` is only strictly increasing; alternating end/parity compatibility still belongs to actual blueprint geometry. |
| F08 diagram endpoints and mini-slab identities | **PARTLY** | Named N/M levels and first-plus-six deaths are retained. No verified Diagram10.6 transcription or native mini-slab identifications have been added. Counts are not those identities. |
| F09 exchange, topological chunks and marked gluing | **PARTLY** | Independent trace erasure is fixed. A3:73–91 correctly avoids imposing smooth inclusion on post-Whitney chunks. Intrinsic topological triads/collars, actual exchange/cancellation, shared faces and complete trajectory/time normalization remain DESIGN-OPEN. |
| F10 stale open/closed candidate description | **FIXED** | R3's map retains the corrected open retained pair/open normal disk scope and distinct full collar requirements. No stale replacement target is reinstated. |
| F11 H8 mistaken for fully relative general theorem | **FIXED** | T3:72–79 retains the specialized unmarked product and original universal/universe binders. **COMPILED:** all four endpoint implications still type-check. |

The F04 status differs from R3's conservative “OPEN” prose only in granularity: its **concrete return interface is now fixed**, while the deep producers stay open. F05/F09 remain PARTLY for geometric compatibility and assembly, even though their specific independent-erasure defects are fixed.

### Independent adversarial replay

**COMPILED:** `ReviewChecks.lean` run002 exits 0; `RejectedR3.lean` run004 exits 1 as intended. The negative file has semantic type/field diagnostics, not a syntax-only failure.

| Attempt | Actual result and limit |
|---|---|
| Set legacy Q.boundary to zero and retain the old export proof | Rejected: `C.incidence_eq` proves the original boundary equation, not the zero-updated one. The raw R1 `Relative23` alone is still mutable; R3's export is what prevents independent substitution. |
| Reuse the old final `change`/`simp` proof of arbitrary exchanged-boundary equality | Rejected: C.boundary is reindexed canonical incidence and is not definitionally q.intersectionMap. No universal claim that zero incidence is impossible is made. A new valid proof of a canonical zero map would be legitimate. |
| `{T with BhandleTrace := fun _ _ => ∅}` | Rejected: RawMiddleR3 has no such field. `BlueprintR3.BhandleTrace` is a range of the actual canonical three-layer cell map; nonemptiness per supplied handle label is checked. If there are no labels, a union of traces may of course be empty. |
| Identity ambient homeomorphisms and empty supports as a Whitney action | Rejected for missing `Bcoordinate_action`, `Xcoordinate_action`, `offB`, `delta`. The positive file separately checks the semantic obstruction using `action_moves_intersectionR3`; this is more than a constructor test. Identity ambient containers themselves remain valid. |
| Derive raw nonsingularity from T.pass_delta | Rejected: that raw projection no longer exists. `nonsingular_of_normalizationR3` explicitly requires the later N record. |
| Replace an imported returned chart by an unrelated f, keeping the old proofs | Positive negative-guard check rejects it: transport/framing proofs no longer fit. This does not forbid a geometrically valid new return with new proofs. |

R3 does not fix the free orientation-sign port; its own documents explicitly call it UNVERIFIED. I did not claim that reverseSigns must now fail. The same distinction applies to arbitrary still-pending geometry predicates: they do not become valid through names or passing guards.

## 2. Supplier imports: correct frozen bindings, obsolete placement version

**COMPILED, run002:** module ownership is exactly `ThreadingChartTarget` for `ChosenHandle`, `ThreadingReturnTarget` for `ReturnedHandle`, `CollarEndpoint` for `ofCommonQuotient`, and **`ControlledSBPlacementTarget`** for `PlacementContract.controlledSBPlacementTarget`. `ControlledPlacementTargetR3` is definitionally that **revision-1** target. The environment has **no `ControlledSBPlacementTargetR2` module**. No placement R2 object was staged or imported during this review.

**COMPILED, run005:** importing only `Section10SkeletonR3` does not expose the collar endpoint or placement alias. They reside in the separate `Section10SupplierImportsR3` module. This is a correct ancillary import module, but it is not a typed placement-to-H4 producer and does not enter H4 merely because it is built alongside the skeleton.

**ARGUED:** the frozen threading adoption is faithful at the port level. P3:84–86 contains the supplier's `ChosenHandle`, `SameTrackTube` and `ReturnedHandle`, with the actual source/destination frames and chosen maps as indices. The source/target tower equations are P3:92–95. The imported returned record enforces `transport_eq`, tower containment and `exact_return_frame`; L3:54–60 uses the supplier's literal same-track theorem. H2/H3 still owe the sheet-to-Whitney-framing and modified-Morse comparisons, which those generic contracts explicitly do not produce.

**ARGUED:** S3:20–27 exactly aliases the full and shrunk per-placement collar-extension obligations. `chooseAlignedApproximants`, `ofAlignedApproximants`, `ofCommonQuotient` and `normalization_iff` are correctly available from the frozen collar supplier. They require actual same-Y quotient/relative-approximation data or an admissible transition extension. A shrunk window is not the original full prescribed collar; a setwise pair theorem does not supply arbitrary collar normalization. **COMPILED:** these exact supplier types and owned bindings pass the replay.

**ARGUED mechanical checks:** all 11 staged supplier objects match their receipt-bound immutable snapshots. The current upstream **PlacementGeometry** source differs from the old snapshot, while its staged object still matches that old accepted receipt. The old geometry must therefore be read from `build/PlacementGeometry-001.source.lean.txt`, not silently identified with current upstream WIP. This discrepancy is recorded in `dev/probe/INPUT_CHECKS.json`; it is not a corruption of the frozen staged object. All frozen threading/collar targets and placement R2 target hashes were checked read-only.

### What must switch to placement R2

The current old target bundles infinite-Q assumptions, raw model/collar comparisons and ambient-frontier equations in one output (`lead_placement_contract/build/ControlledSBPlacementTarget-001.source.lean.txt:25–94`). Placement R2 deliberately replaces that design with a finite visible geometric input and three separate target families. It is **under review**, so this is a migration specification, not its independent acceptance.

| Current R3 map/consumer | Required R2 names and changed meaning (ARGUED source inspection) |
|---|---|
| “Genuine row8 placement” / `ControlledPlacementTargetR3` | Separate `PlacementContractR2.sourceTheorem51Target` (source K inside Stage Q 5), `rawModelComparisonTarget S`, and `collarLiftTarget C S`; retain the combined `controlledSBPlacementTargetR2` only as the explicit uniform-consumer target. |
| Input realization from actual H3 towers | Use `GeometricTower Q 5` / `SixStageGeometry F`, including finite calibration/spines and selected smooth-stage compatibility. The actual input-realization/reduction producer remains open. Do not retain the old universal original-Q extension hypothesis by accident. |
| Placement→retained P, formerly “no projection imported” | Adopt `PlacementContractR2.ControlledSBPlacement.toPlacement`, `.toPlacement_intoTower`, `.toPlacement_attaching_model` from `PlacementProjectionR2`. They exist as author-compiled conditional constructions. They preserve the SAME selected source/raw/lift output. |
| Combination of source/raw/collar outputs | Use `assemblePlacement` or the exact quantified `controlledSBPlacement_of_three`; neither produces the geometric suppliers. Do not reselect independent source outputs for the raw/collar proofs. |
| H4 request/placement supplier and its map entries | Route its per-request row8 data through that R2 projection into the existing `ThreadingContract.OpenCassonPlacement`; then supply relative standardness and return tubes separately. The generic `ReturnedChartR3`, TC chart/return types and collar endpoint types do not need redesign merely to change the placement version. |

Only importing the combined R2 name would miss the source-versus-adapter separation. Conversely, importing the R2 statement would not close row8, actual whole-H α/β recognition, collar extension or H4. Those remain explicit missing suppliers in MAP.md.

## 3. Map corrections and remaining design issues

[MAP.md](MAP.md) gives every main node/link, the small conditional links and the H4 placement/recognition branch, with names, ownership scope, status and next action. It corrects the following points in `SKELETON_R3.md`:

1. **Placement chronology and scope.** The Nov11 frozen snapshot does import R1 and correctly omitted an unaligned projection then. As a Nov13 project map, it must name the frozen placement R2 source/raw/collar split and existing conditional projection, subject to that review. An ancillary import alias is not a geometric producer.
2. **A missing J producer.** `H4TargetR3 J` assumes a `RequestFamilyR3 T`: actual source/destination framed towers, a selected relative height/field/local flow, protected sets and radii. H4 only returns the chart/tube/return family for those requests. The map must list the construction of J and its actual Whitney/Morse provenance before H4; it is not supplied by bare H3 nonsingularity.
3. **Post-pass X tower certification.** Freedman F:3841–3853, pp.449–450, normalizes the integral D/A pairing by handle passes before certifying the X Whitney towers for the new D collection. R3 separates raw coefficients and passes algebraically, but RawMiddleR3 still stores XT before N exists. **COMPILED, run005:** `RemainingGeometryR3.towers` and `RequestFamilyR3` have no N index. They cannot by themselves express attachment/coverage with respect to N.descending. An additional N-indexed comparison/certification is required; `RemainingGeometryR3.passes` could be expanded explicitly to carry it, or a post-pass tower port should be introduced. This is a definition-order/meaning gap, not a proof that the raw family containers are inconsistent.
4. **Honest status of the canonical triad subset.** R3 avoids the previously blocked full `RelativeModification`/`ActualRelativePresentation`; the safety/dependency replay checks that avoidance. Its useful canonical filtration/marks have not been supplied for the actual slabs. No honest full-triad instance is asserted here, and no projection is counted as producing one. H2's actual relative-Morse and class-to-tail comparison must remain DESIGN-OPEN.
5. **Retain the whole-H/common-Y and topological assembly gaps.** A root/end quotient or whole Ambient is not the literal full standard handle. Both actual quotient maps/relative approximation theorems must use the same Y and attaching collar. H6 is topological after the move; generic compact products and the two-chunk bound do not supply shared seams, complete trajectories or a normalized interval coordinate for H7. R3 accurately leaves these links open.

No false closed H1–H6 theorem, circular proof of product existence, or extra X-only rank equality was found. RemainingGeometryR3 is still a schema, not a final geometric contract. `PrescribedMotionR3` only fixes its start in concrete fields; the actual Whitney formula remains in a pending relation. This is an honest open boundary, not a certified arbitrary-motion theorem.

## 4. Three bounded next tasks, in order

These are **ARGUED recommendations to Claude**, not dispatches. Sizes are rough implementation classes: S ≤300, M ≤1500 substantive Lean lines; L means a deep geometric producer beyond that scale. No size claim is a proof-time guarantee.

1. **Migrate and type-check the placement-R2 branch after its independent disposition — S.** Inputs already exist: frozen `ControlledSBPlacementTargetR2`, `PlacementProjectionR2`, the current TC placement/chart types and CE endpoint types. Update the ancillary imports/map and state the per-request source/raw/lift-to-P diagram on one fixed source output. Validate exact quantifiers and marks; do not prove row8 or assume a lift for every unrelated source embedding.
2. **Repair/test the one-triad regular-level/attachment contract — M for the finite design and honest test instance; actual B/X-family production is L and separate.** Inputs: the frozen compact-triad/canonical homology API, existing standard disks and adjunctions, actual original sublevels/stage-point equations, and this review's predecessor obstruction. Resolve regular collars/rounding versus full characteristic free-face equations, compile a nonempty no-handle example and an elementary/cancelling-handle consistency test, and retain the canonical export. This repairs the external prerequisite without claiming an actual improved blueprint.
3. **Freeze an N-indexed post-pass tower/request bridge — M, statements and elementary transport only.** Inputs: `RawMiddleR3`, supplied `PassNormalizationR3` and its descending maps, actual augmented A maps, `ActualFramedTower`/`SameTrackTube` types, and the per-output placement-R2 projection. Specify exactly which passed D/A intersections the towers pair, their Whitney framing and their source/destination requests, with the modified-Morse comparison exposed. This makes the H3c→H3d→J→H4 dependency usable. Do not prove Whitney tower existence, actual return, standardness, cancellation or marked infinite assembly in this bounded contract task.

H1 protected exchanges and the literal-H/actual common-Y α/β producers remain independent deep gaps; the three bounded interface tasks do not close them or the original theorem.

## Verification record

**ARGUED mechanical checks:** all 104 entries of `revision3/PRESERVATION.json` match. Independent read-only comparisons also match all **45** tracked scope files at R1 commit `a43a6b24f` and all **104** at R2 commit `b680846f9`; see `dev/probe/COMMIT_CHECKS.json`. All seven R3 latest accepted source/snapshot/object/log/environment bindings match their author receipts. The validation scripts in reviewed scopes were read, not executed, because they write there.

**COMPILED:** run003 replays the author's throwing all-owned audit against the receipt-bound imports: **336 R3-owned declarations**, 12 target/solver statements, safe implementations, only `propext`, `Classical.choice`, `Quot.sound` transitively, correct canonical/supplier dependencies and no consumption of blocked full triad or obsolete R2 return/normalization stand-ins. This is an imported-declaration audit, not a source/dependency-closure rebuild. The positive tests check the four endpoint implications and imported return/collar bindings; no geometric existence follows.

All Lean commands used `python3 dev/probe/run.py dev/probe/<file>.lean [<file>.olean]`. No official review builds were necessary, so there are **no new official receipts and zero failed official builds**. The official source receipts checked are the author's receipts in the read-only package. Runner caps remain 240 seconds/8 GiB. No watchdog kill, syntax-only negative replay or strike-out occurred. There is one failed probe, `RejectedR3`, **expected** and counted as one against its per-module limit. Harmless unused-variable warnings occur in negative guards.

### Scratch sources and archived exits

| Run / source | SHA-256 of archived source | Exit | Scope |
|---|---|---:|---|
| `001-Imp` / `Imp.lean` | `f92b88de9e03ae77792618f266c4e91703b9f5e65a4df482ff30d426d073c538` | 0 | Pre-existing lead import probe; not a new reviewer result. |
| `002-ReviewChecks` / `ReviewChecks.lean` | `ea510c68897624ccf1be610314941a44f87c8892db0d2bdec67e98060e168cd8` | 0 | PASS: canonical/export guards, trace/control checks, return guard, endpoint types and supplier ownership. |
| `003-ReviewSafety` / `ReviewSafety.lean` | `df9fbe3bc98e801c3ce074b3fa7934073e1375f819f29481f9787c0385d13a5f` | 0 | PASS: 336-owned throwing safety/dependency replay. |
| `004-RejectedR3` / `RejectedR3.lean` | `076a9f0f29adc427d982683e014be7f14261298eb2066574500134dbae4c2357` | 1 | EXPECTED FAIL: canonical erasure/forgery, trace erasure, raw-pass shortcut and identity-action templates. |
| `005-DependencyShape` / `DependencyShape.lean` | `d615dd2069a981eeaab4ec894e63f0e18c58ef3a1895c0d5db934c7043e3d35d` | 0 | PASS: main-only import exclusions and absence of post-pass N index in tower/request ports. |

The four reviewer-created current `.lean` files match their archived snapshots. Sources and logs are under `dev/probe/`; detailed created-file hashes, failed-probe counts and handoff status are in HANDOFF.md.

### Reviewed module fingerprints

| Module | Source SHA-256 | Author receipt | Exit |
|---|---|---|---:|
| `Section10CanonicalR3` | `866178830d0006f4c0b4fb67a3eda2dae24298bc89d8acab25b8d531aff2567b` | `Section10CanonicalR3-002.json` | 0 |
| `Section10PhasesR3` | `22dd91ada8f7124a918ad6c2e8cff0e91a434cfb0fa122877073a206c505852a` | `Section10PhasesR3-001.json` | 0 |
| `Section10ActionR3` | `9c0155d9d2c45e607da28fdf3cfc860f57982798488ac54ee08115f6baf39e02` | `Section10ActionR3-002.json` | 0 |
| `Section10SkeletonTargetR3` | `247214c5878165a0a379b64044278aee4e916e79498c545a3f74248283ae11d0` | `Section10SkeletonTargetR3-002.json` | 0 |
| `Section10SkeletonR3` | `e8d10d8d3191080486b4508b5eb8e18944ac0190cecc6981c578616cde7d32d5` | `Section10SkeletonR3-002.json` | 0 |
| `Section10SupplierImportsR3` | `272fa01c82973111260088f927a3cbbc12d3a41154e48f9f1d88450c15bccfa9` | `Section10SupplierImportsR3-002.json` | 0 |
| `Section10SkeletonAuditR3` | `df9fbe3bc98e801c3ce074b3fa7934073e1375f819f29481f9787c0385d13a5f` | `Section10SkeletonAuditR3-002.json` | 0 |

**ARGUED mechanical final check:** preservation, R1/R2 commit-byte comparisons, seven R3 artifact bindings, eleven staged supplier bindings, and all seven frozen threading/collar/placement-R2 target-file hashes pass again. The old upstream PlacementGeometry source mismatch remains explicitly snapshot-bound; no reviewed or frozen file was edited.
