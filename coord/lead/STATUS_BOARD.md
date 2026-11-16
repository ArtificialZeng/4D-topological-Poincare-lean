# Status board of the lead (round 15, RESTARTED 2026-11-16 08:45 +08)

**ACTIVE again.** The human restarted the project on 2026-11-16 ("继续带着你的多个agent完全全盘…"), with one new rule: the lead stays
lead-only, but may do a task hands-on after TWO worker submissions of that task failed or were unsatisfactory. Reporting uses the fixed
16-row ledger of `coord/resumptions/20261114-checkpoint/CHECKPOINT.md` §4 only. The original theorem is INCOMPLETE.

## Round 15 (depth first: close the near-closed chains, register every open obligation, spike the decisive unknowns)
| Task | Worker (thread) | Goal | Unsatisfactory submissions so far |
|---|---|---|---|
| `LEAD-CX-HNF-COORDS` PROMPT2 | codex-3 (`01a1d608…`) | `hnf_coordinatesTarget_holds`, then `handleNormalFormTarget_holds` and the unconditional H1 handle chain (`handleNeatTargetR2_holds`) | 0 (interrupted once by the lead) |
| `LEAD-CX-PCOLL-A2` PROMPT8 | codex-4 (`01a1d54a…`) | A2 `FundamentalInjectivityProduced`, `EmbProduced` | 2 (continuation 4 partial; continuation 5 refuted the lead's route) |
| `LEAD-CX-PCOLL-A2-TS` PROMPT3 | codex-desk (`01a1d5c7…`) | A2 `SmoothNegProduced` (endpoints by formula coincidence under the cutoff, integers by periodicity) | 2 (both partial) |
| `LEAD-CX-STAGE-BASE-A5` PROMPT9 | codex-2 (`01a1d4da…`) | three boundary case targets via the existing `*_compat` shape lemmas of `lead_stage_base_blocks`, then `smoothStage_of_A2certified` | 3 (continuations 6, 7, 8) |
| `LEAD-CX-GP-DESIGN` PROMPT3 | codex (`01a1d5e5…`) | supported general position (`GPLSupported`, `supportedAvoidanceTarget`) | 1 |
| `LEAD-CX-REGISTER` | Codex in `claude-q` | register of ALL open obligations per ledger row (`lead_obligation_register`: `OBLIGATIONS.md`, `CRITICAL_PATH.md`) | 0 |
| `LEAD-CX-H2-B2-SPIKE` | codex | feasibility verdict on H2 leaf B2 (2/3-handle body structure by handle trading) | 0 |
The lead may take over A2 injectivity/embedding, A2 smoothness and the A5 boundary cases if this round's submissions fail again.

### Round 15 log (2026-11-16, local morning)
- **H1 handle model CLOSED** (AcceptH1HandleChain `4b04c508b5`): `handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode`, no
  hypotheses (type and axioms checked by the lead). H1 now needs only `i2GeometryW`, `i3GeometryW`, `i4GeometryWR21`, `i5GeometryW`,
  `stagesMeetFrontier` (`improveTargets_of_splitR21`). Dispatched: `LEAD-CX-H1-I2` (codex-3): status theorem and I2.
- **General position**: `supportedAvoidanceTarget_holds`, `loopAvoidanceTarget_holds` at exact frozen types (AcceptGPLSupported
  `94aec54b66`); last frozen statement `diskTransversalityTarget` dispatched (PROMPT4, route given).
- **H2 C2 algebra PROVED** (AcceptH2C2Algebra `1cec86a038`): `columnReductionTarget_holds`, `kernelBasisTarget_holds` (integer column
  reduction by slides/negations/swaps; kernel basis). Geometric half of C2 open.
- **H2 B2 spike verdict** (codex `b23e93e48d`, documents): NO-GO with the current libraries; eight missing producers B2S1–B2S8,
  7,100–14,100 new lines (plus B3 800–1,600; D1 not included). Lead decision: the library is funded; continuation 2 freezes the eight
  statements and proves B2S4 (local birth of a (2,3) pair) and the Euclidean core of B2S5 first. Environment item: an inventory closure
  hits the unknown constant `Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws` (dangling legacy dependency; to be located).
- **A2 smoothness**: third unsatisfactory submission — the worker REFUTED the lead's premise (`produced_shell_noncoincidence`,
  AcceptPCollA2ShellRefutation `b4c2b8b031`). Lead read the definitions; continuation 4 uses `jLocalR2` on both sides of the box edge
  (`jLocalR2_far`, flat cutoff). Next failure: the lead takes it over.
- New: `LEAD-CX-ROW4-B7A` (codex-3): row-4 leaf B7a, tree and topological half.
- DeepSeek: idle by decision (no scaffolded 40–70-line Mathlib leaf; every brief now asks the worker to list such sub-lemmas).
- **Register of open obligations** (`claude-q/research/git_codex/lead_obligation_register`, commit `aaa2297461`; `OBLIGATIONS.md`,
  `CRITICAL_PATH.md`, `SUMMARY.md`, `obligations.json`): 262 entries — 49 PROVED, 22 CONDITIONAL, 112 FROZEN-OPEN, 41 DESIGN-OPEN,
  21 NOT STATED IN LEAN, 17 UNKNOWN (evidence not found; rows 2, 5, 6, 7 among them). Per ledger row (proved/conditional/frozen-open/
  design-open/not stated/unknown): row 8: 14/5/30/11/5/1; row 10: 10/2/11/5/2/1; rows 15: 20/2/22/6/10/7; row 16: 0/9/44/16/4/1.
  Counts include parents and adapters. Future reports quote these counts next to the 16-row ledger.
- **General-position layer complete at chart level** (AcceptGPLDisk `94d59bdb6f`): `diskTransversalityTarget_holds`; all five frozen GPL
  statements proved. Continuation 5: the global statement over `R34IntersectionDefs`. DeepSeek `DS-LEAD-006` (deepseek-5): the bridge
  lemma `finiteIntersections_of_finite_incidence` proposed by the worker.
- **A2 injectivity/embedding**: third unsatisfactory submission (AcceptPCollA2Readout8 `3ece7b4dbf`, partial). Lead found the library
  facts the worker lacked (`FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion`/`_localInclusion`; the junction certificate is
  two-sided) and split the task: injectivity (codex-4, PROMPT9, last brief before a lead takeover), embedding from injectivity via
  continuity + invariance of domain with boundary (`LEAD-CX-PCOLL-A2-EMB`, codex-desk).
No Claude CLI lane (no API key on the machine). DeepSeek: no scaffolded leaf at the moment.

- **Round 15, midday** (2026-11-16 ~10:10 +08): A5 down to ONE residual `LocalEndpointTargetR4` (AcceptStageBaseA5R4f `a7a0d85ff9`:
  cone, outside and strict local cases proved; continuation 11 on the two endpoint phases). A2: embedding reduced to injectivity +
  `ContinuousProduced` by half-space invariance of domain (AcceptPCollA2Emb `867bca7b00`); injectivity's fourth submission closed two
  more families (AcceptPCollA2Cases9 `91675d019c`), the four named remaining cases are SPLIT: `OutsideGammaInjective`
  (`LEAD-CX-A2-GAMMA`, claude-q worktree), `ConeLocalRemainingCase` (`LEAD-CX-A2-CONELOCAL`, junction thread), `core_other` + `cone_far`
  (codex-4). The lead chose the split over a personal takeover (four independent named Props).
- H1 I2 reduced to `ArcSiteLeaf`, `NetworkLeaf`, `GraphReplacementLeaf` (AcceptH1I2Reduction `c5c8616aae`); split: network + graph
  (codex-3), general smooth embedded arc lemma + `ArcSiteLeaf` (`LEAD-CX-H1-ARC`, codex). Row 4 B7a topological half PROVED
  (AcceptRow4B7a `fc94f2bea1`; needs only `SubTowerSmoothInput`). GP global statement frozen, C¹ stability proved (`ff424d54dc`).
- H2 B2 programme: B2S1–B2S8 FROZEN, `b2_of_leaves`, cubic model facts (AcceptH2B2Programme `4c37135ae0`); continuation 3: birth
  producer with a product cutoff. Environment item: module-name collision `RadiusTarget` in the unified environment (one inventory theorem,
  `relativeCancellationAssemblyTarget_holds`, reaches an unknown constant there); excluded from new work, repair pending.
- DeepSeek: `DS-LEAD-006` PROVED (AcceptDSFiniteIncidence `85f5014dbe`); `DS-LEAD-007`…`011` running (five B2 helper Props from
  `B2SWorkerTargets`, scaffolded by the lead, on deepseek, -2, -3, -4, -6).

---
(Below: the board as of the 2026-11-14 checkpoint.)

**STOPPED at checkpoint 20261113T175842Z on the human's instruction. Nothing is running.** Restart guide, ledger, queue and thread
ids: `coord/resumptions/20261114-checkpoint/CHECKPOINT.md`. The "Running" tables below describe the state BEFORE the stop; five runs
were interrupted and their officially built modules were gated (see the checkpoint file §3).

Mode: lead-only; workers prove (`coord/lead/WORKER_CAPABILITIES.md`). The original theorem is INCOMPLETE.
Integrated: `integration 48262886cf` (round 14). Cross-chain base environment:
`claude-q/…/lead_unified_environment_r3/environment/unified_r3.json` (R2 was ill-typed: stale `PlacementGeometry`; R3 kernel-re-checked).

## Critical path and where each node stands
| Node | State | Next |
|---|---|---|
| §10 H1 (improved ends) | frozen + reviewed; proved: assembly, neat level, I1, HA1, HA2a, HA2b; handle model R2.1 frozen; HA0 supplier 1 (compact level collars) PROVED; supplier 2 reduced to T1–T4 (assembly proved) | T1/T2a/T2b (codex), T3/T4 (codex-3); I2–I5 geometry (XL); `stagesMeetFrontier R` open; improvement-4 corner risk open |
| §10 H2 (blueprint export) | R5.1 export frozen + reviewed (rev. 2.1; carved-slab convention) | producer leaves; owner edits from H3 R3 (flow export with `EvenConvention`, oriented signs) |
| §10 H3 | R2 frozen (`h3_assemblyR2` accepted); re-review MAJOR, narrower | revision 3 RUNNING (Fable): flow export interface, re-frozen `exchangedChainTarget`, disjointness, one Whitney move per tower |
| §10 H4–H5 | DESIGN-OPEN; scope `claude-q/…/lead_h45_design` prepared | design after H3 R3 (needs the one-move-per-tower decision) |
| §10 H6 | cancellation PROVED (`cancellationProductTarget_holds`); bridge H6→H7 proved | branch E (exchange) needs H1–H5; T1e uniqueness open |
| Triad contract | R5.1 (sided, corner-relaxed) frozen + reviewed; R3/R4 superseded with compiled obstructions | cancelling-pair instance on R5.1 (owed, H2 B3a) |
| Theorem 5.1 rows 3–4 | rev. 2 frozen + reviewed; row-3 rev.-1 targets and transfers PROVED | row 4 design RUNNING (Fable, `lead_row4_design`) |
| SmoothStage | reduction + single-seam rounding PROVED; A0, A1, A4 PROVED; StageBase from A1 built | parent collar A2 (codex-4, continuation 3), junction (codex-desk), A5 certified base (codex-2) |
| β side | capped layers PROVED; interior conditions ⇔ 2 fields | actual Φ(S(T)) presentation; sphere control from actual α |
| α/β association | contract frozen PARTIAL | needs actual source placements (Theorem 5.1) |

## Accepted in round 14 (lead gates in `claude/research/git_claude/lead_accept/`)
| Result | Scope (worker commit) | Gate | Scope of the claim |
|---|---|---|---|
| `hcCompactLevelCollarsTarget_holds`, `ha_levelFieldTarget_holds`, S1-L, S1-G (H1 supplier 1) | `codex-3/…/lead_h1_level_field` (`844e08fc8`) | AcceptH1LevelField (`e974c2a51`) | unconditional for the frozen targets |
| parent collar A2 continuation 2: uniform junction statement FROZEN, piece map with all pinned formulas, local polar embedding/smoothness | `codex-4/…/lead_parent_collar_a2` (`21c7c4e59`) | AcceptPCollA2Uniform (`c8ef0ba17`) | conditional on `UniformAssemblyAvailable`, which is very likely FALSE for the negative sign (η₀ ≤ 1/32 too large, review F2); superseded by continuation 3 |
| H3 re-review (Opus 5.5) | `claude-q/…/lead_review_h3` (`12b5d6baf`) | AcceptH3ReviewR2 (`3d04d81a0`) | MAJOR, narrower; RR1–RR5 |
| `junctionUniformTarget_holds`, `pcollA3JunctionTargetR2_holds` (exact types) | `codex-desk/…/lead_parent_collar_junction` (`8a3a62016`) | AcceptPCollJunctionUniform (`f3be5c5ee`) | unconditional; η₀ only existential |
| SmoothStage A5 R3: certified base, child family, `smoothStage_of_A2_junction_and_parent` | `codex-2/…/lead_stage_base_assembly` (`acdc76bc5`) | AcceptStageBaseA5R3 (`99e7db8ac`) | conditional on `ParentCompatibilityTargetR3` (wrong target: arbitrary collar; replaced by R4 over certified collars) |
| H1 T1 `ha_flowRegularityTarget_holds` (type checked by the lead) | `codex/…/lead_h1_tube_parts` (`feb710da1`) | AcceptH1TubeT1 (`bb62398b2`) | unconditional; T2a/T2b open |
| H3 revision 3: `H3StatementR3` frozen, `h3_assemblyR3` | `claude-q/…/lead_h3_design` (`f318f7a81b`) | AcceptH3DesignR3 (`a95f0d0f36`) | design; under round-3 review |

Correction: the parent-collar R2 review recorded in `ab905c7de` as MAJOR was a **BLOCKER** (commit message wrong; history not rewritten).

## Lead decisions of round 14
- Parent collar: new frozen `junctionSmallTarget` (`∀ η₁ > 0, ∃ η₀ ≤ η₁ …`, otherwise the uniform junction body) so the consumer can force
  `η₀ < 0.0092` (negative sign); the junction worker proves it next; A2 proves `junctionSmallTarget → pcollA2TargetR2`.
- H3 RR1: the flow is not H3's free data: H3 freezes an interface `FlowExportR3` (gradient-like global flow with `EvenConvention`), H2 supplies it.
- H3 RR4a: ONE Whitney move per tower of `N¹_{i+1}`, performed by the K⁻_{i+1}-returned handle (F:3886; matches H6 `movedAscending`); the
  K⁺ track by flow transport of the same isotopy. RR4b: `Bmove` = Casson on `[0, 1/2]`, Whitney on `[1/2, 1]`; coordinate action on the
  Whitney part only. The author may override with F: lines and a compiled check, never with two formulas on one pair.

## Running
| Task | Worker | Content |
|---|---|---|
| `LEAD-CX-PCOLL-A2` PROMPT4 | Codex codex-4 | `junctionSmallTarget` (FROZEN, `PCA2JunctionSmall`), cone membership, six residual fields |
| `LEAD-CX-PCOLL-JUNCTION` PROMPT4 | Codex codex-desk | `junctionSmallTarget_holds` (frozen object staged by the lead) |
| `LEAD-CX-STAGE-BASE-A5` PROMPT6 | Codex codex-2 | `ParentCompatibilityTargetR4` split into probed modules (R4 freeze and certified assembly accepted, `AcceptStageBaseA5R4` `9777f2237`) |
| `DS-LEAD-004`, `DS-LEAD-005` | DeepSeek dsh (deepseek-5, deepseek-6) | row-4 helpers d2 (path-connectedness along a homotopy equivalence), d1 (π₁ bijection) |
| `LEAD-CX-H1-TUBEPARTS` PROMPT2 | Codex codex | H1 T2a centre chart, T2b radial field (level-field objects added to its path) |
| `LEAD-CX-H1-TUBEADAPT` | Codex codex-3 | H1 T3 shrink tube, T4 adaptation |

**Claude CLI lane PAUSED (2026-11-14 00:27 +08):** the API key's account returned "Your credit balance is too low" (verified by a 1-token
direct request). Stopped mid-run: `LEAD-CL-REVIEW-H3` PROMPT3 (no `REVIEW_R3.md` written) and `LEAD-CL-H45-DESIGN` (drafts
`H45Target.lean` probe-clean, `H45Assembly.lean`, `H45Sanity.lean`; nothing official or frozen). Both wait for credit or a free Codex
worker. The machine login is NOT used (user rule). Row 4 design finished before the outage: accepted `AcceptRow4Design` (`57a395dfb`).

Parent-collar chain after these: A2 proves `pcollA2CertifiedTargetR2` from `junctionSmallTarget`; then `smoothStage_of_A2certified` closes
SmoothStage. Lead decision (round 14, later): `ParentCompatibilityTargetR3` replaced by `ParentCompatibilityTargetR4` over junction-certified
collars (an arbitrary `ParentCollarR2` has its own η₀ and a Lipschitz-1/4 profile the junction certificate does not cover).

### Round 14, later (2026-11-14 01:00 +08)
Accepted: `junctionSmallTarget_holds` (AcceptPCollJunctionSmall `e95c49c54`, exact type), A2 continuation 3 partial (AcceptPCollA2Small
`cfa98fe25`: cone membership, boundary, off_outer; four `…Produced` predicates open), DeepSeek helpers d2/d1 (AcceptDSHomotopyPathConnected
`e33d73079`, AcceptDSHomotopyPi1 `c4ef71be6`), row 4 design (`57a395dfb`), A5 R4 partial (`9777f2237`).
Running (7 Codex processes, Claude CLI paused for credit): codex-4 A2 certified output + injectivity + embedding (`LEAD-CX-PCOLL-A2` PROMPT5);
codex-desk off-tubes + negative-depth smoothness (`LEAD-CX-PCOLL-A2-TS`, own scope importing A2 objects); codex-2 parent compatibility R4
(PROMPT6); codex T2a/T2b (PROMPT2) and the Codex review of H3 R3 (`LEAD-CX-REVIEW-H3R3`); codex-3 T3/T4; claude-q worktree: Codex finishes
the H4/H5 design from the interrupted Fable draft (`LEAD-CX-H45-DESIGN`).
SmoothStage closes when: the four A2 predicates + `ParentCompatibilityTargetR4` are proved (then `smoothStage_of_A2certified` with
`junctionSmallTarget_holds`).

### Round 14, later still (2026-11-14 01:40 +08)
- H1: T3/T4 PROVED (AcceptH1TubeT34 `fe9691b5d3`); with T1, T2a/T2b, S1 and HA1/HA2a/HA2b every handle supplier except HA0c (normal form,
  codex) is proved; codex-3 composes HA0a/HA0b unconditionally and the chain conditional only on HA0c (`lead_h1_handle_assembly`).
- H3: revision 4 accepted (`f25e774061`); round-4 review PASS_WITH_SCOPE (AcceptH3ReviewR4 `504e02145f`), no further H3 refreeze needed.
  Owner migrations RR4-3..5 (H4/H5, both H6 versions, regression gate) running (`LEAD-CX-H456-MIGRATE`, codex-3); RR4-1/2 (H2 initial
  producer, geometric joint export) queued with the H2 producer leaves.
- H4/H5 design accepted (`22dd83191`); parent collar A2 certified output accepted (`c984ae9311`), injectivity/embedding via a readout map
  (codex-4); A8 cylinder sphere PROVED (`91323c975c`); general-position layer design running (codex).

## Gate rules added this round
`--expect NAME TYPE` (exact type + closure walk), `--root NAME` (closure walk of a conditional lemma), `--superseded=M` (renamed module),
`--exclude=M` (abandoned failed module, not imported elsewhere), forbidden tokens searched in code only, non-receipt JSON skipped.
H1 handle C3 rule: the weak geometry forms `iℓGeometryW` are accepted only together with closed HA0–HA2b.

## Accepted in round 12 (lead gates in `claude/research/git_claude/lead_accept/`)
| Result | Scope (worker commit) | Gate | Scope of the claim |
|---|---|---|---|
| Theorem 5.1 row 3 (rev. 1): `row3OutputTarget_holds`, `row3SecondMeridianNullTarget_holds`, `row3LowSpinePi1Target_holds` | `codex-desk/…/lead_rows34_row3` (`db2185bb6`) | AcceptRow3Output | frozen rev.-1 targets under `LowNonterminal T 2`; rev.-2 algebraic dual NOT proved |
| `torusOffTarget_holds` | `codex-4/…/lead_review_rows34` (`0ac522e25`) | AcceptRows34Review | every tree |
| rows 3-4 leaves A1, A2 (no terminal vertices), A8, B1 | `codex-desk/…/lead_rows34_leaves` (`19d1d77e2`) | AcceptRows34Leaves | lemmas |
| `smoothStage_of_seams` (base + rounded seams ⇒ `SmoothStage`) | `claude-q/…/lead_smooth_stage` (`49a7998c4`, Fable 5.2) | AcceptSmoothStageReduction | `stageBaseTarget`, `singleSeamRoundingTarget` OPEN |
| `chunkTrajectoryBridgeTarget_holds`, `h6ToH7Target_holds` | `claude-q/…/lead_h6_one_chunk` (`4c2b522cf`, Fable 5.2) | AcceptH6OneChunk | antecedent `Itinerary` unconstructed; H6 targets OPEN |
| `cappedLayers_holds`, `actualBetaRecognitionFromControl_holds` | `claude-q/…/lead_beta_capped_layers` (`483ec2c6e`, Opus 5.5) | AcceptBetaCappedLayers | three hypotheses: sphere control (needs actual α), interior conditions, metric model |
| β interior conditions ⇔ `BetaInteriorGeometry` (2 fields) | `codex-4/…/lead_beta_interior_conditions` (`1f568a374`) | AcceptBetaInterior | the 2 fields OPEN for actual β |
| `compactCarrierStageTarget_holds` | `codex/…/lead_compact_carrier_stage` (`d5d855b47`) | AcceptCompactCarrierStage | point-set adapter |
| triad contract R4 (corner-relaxed), no-handle instance | `codex-3/…/lead_triad_contract_r4` (`684b53d49`) | AcceptTriadR4 | §10 adapter missing; old export needs corner tangents |
| cap finger R1 case B `pairPreparation_of_label` | `codex-2/…/lead_cap_finger_r12` (`8c588f465`) | AcceptCapFingerR12 | conditional; line PARKED (no consumer) |

Frozen/reviewed: rows 3-4 rev. 1 (review MAJOR) → rev. 2 (`codex-2 370a4a596`, review PASS_WITH_SCOPE `codex 9a0447bfc`);
SmoothStage targets (review PASS_WITH_SCOPE, plan MAJOR, `codex-4 1dfa5d2c1`); triad R3 review MAJOR for §10 (`codex-desk d62497040`).
Obstructions: triad R3 corner obstruction (`codex-3 b9529a91a`, compiled); R4 pair attempt parked (`54e0f585d`).

## Running
| Task | Worker | Content |
|---|---|---|
| `LEAD-CL-REVIEW-H6` | Claude CLI Opus 5.5 | independent review of the H6 chunk targets |
| `LEAD-CL-H6-CHUNK` PROMPT3 | Claude CLI Fable 5.2 (resumed session) | §10 H2 export rebased on triad R4 (`lead_section10_export_r4`) |
| `LEAD-CX-SMOOTH-LEAVES` | Codex codex-2 | SmoothStage leaves S1, S2, A0, S6 (S2 domain correction from the review pending) |
| `LEAD-CX-STAGE-BASE-A14` | Codex codex-4 | `stageBaseTarget` leaves A4, A1 (statements first) |
| `LEAD-CX-ROW3-R2` | Codex codex-desk | row 3 on rev. 2: four transfers, `torusTransverseOnceTarget` |
| `LEAD-CX-UNIFY-ENV-R2` | Codex codex-3 | unified environment rev. 2 with cross-chain imports and closure sweep |

## Next (not dispatched)
Row 3 algebraic dual (rev. 2) after the transverse geometry; row 4 B-chain (Lemma 3.1 on the corrected carrier, B4/B5: DESIGN-OPEN);
rows 5-6; SmoothStage A2/A3 (parent collar past the rim: DESIGN-OPEN) and S3-S5; H6 branch C proofs after its review (C3 via
`DifferentialGeometry.Topology.InvarianceOfDomainManifold`); H1 protected exchanges; actual β presentation Φ(S(T)) and α/β
association (after actual source placements).

## Accepted in round 11 (lead gates in `claude/research/git_claude/lead_accept/`)
| Result | Scope (worker commit) | Gate | Scope of the claim |
|---|---|---|---|
| `weakOpenAway_holds` | `deepseek-4/…/DS-LEAD-003-weak-open-away` (`c5c13e0bb`) | AcceptWeakOpenAway | Mathlib level |
| α for every design code: `treePathDesignOf_holds`, `actualAlphaDesignQuotient_holds`, `actualAlphaRecognition_holds` | `codex-2/…/lead_actual_alpha_proofs` (`b30c5d9fb`) | AcceptActualAlphaProofs | the actual association T → S(T) is NOT supplied |
| β sphere bridge | `codex-2/…/lead_beta_sphere_bridge` (`f31034b0f`) | AcceptBetaSphereBridge | conditional on a compact core / regular tail |
| `betaLocalization_holds` | `codex-2/…/lead_beta_general_localization` (`11585980a`) | AcceptBetaLocalization | conditional; cofinal marked-cut / capped-layer producer OPEN |
| finite spines; `spinesR3Target_holds` (row 2, topological) | `codex-4/…/lead_finite_spines` (`fe73ab8c5`), `…/lead_spines_r3_wrapper` (`a824385ce`) | AcceptFiniteSpines, AcceptSpinesR3 | finite stages |
| row 7 corrected topological adapters | `codex-4/…/lead_corrected_presentation` (`8049398c7`) | AcceptCorrectedPresentation | bounded topological part |
| row 8 `localCollarTarget_holds` | `codex-4/…/lead_row8_local_collar` (`f59ba820f`) | AcceptRow8LocalCollar | conditional on a supplied rounded root chart |
| row 1 `prefixComparisonTarget_holds` | `codex-desk/…/lead_corrected_prefix_comparison` (`832ba1fe8`) | AcceptPrefixComparison | frozen target not independently reviewed |
| cap finger initial state; joint data (R3 on the SAME D; selected correction; thickened preparation) | `codex-desk/…/actual_original_cap_finger_initial_state` (`b1bc55049`), `…/actual_original_cap_finger_joint_data` (`f86f03bb8`) | AcceptCapFingerInitialState, AcceptCapFingerJointData | R1 pair preparation and R2 literal-d mixed packet OPEN |
| one-triad contract R3: no-handle instance, boundary 0, local incidence 1 | `codex-4/…/lead_triad_contract_r3` (`a5b342239`) | AcceptTriadR3 (with exact-type `--expect` checks) | cancelling-pair instance OPEN; contract review RUNNING |

Frozen/reviewed, not proofs: placement R3 (`codex-3 814ac15bd`) and its review PASS_WITH_SCOPE (`40acdaa24`); skeleton R3 review
(`codex-4 0ac34ed41`); α/β joint review (`17d523a42`); β design (`claude-q c9c6294d4`); joint association contract PARTIAL
(`claude-q 925f12ee7`, producer blocked on actual Theorem 5.1 source placements); request bridge (`codex-4 6efd712f4`); unified
environment + integrity repair + sweep (`bbb43cebf`, `c4188ed83`, `6a82fa147`).

## Running (round 12)
| Task | Worker | Scope | Content |
|---|---|---|---|
| `LEAD-CL-THM51-R34` | Claude CLI, Fable 5.2 | `claude-q/…/lead_thm51_rows34` | design of Theorem 5.1 rows 3–4 (complement/dual, internal moves 6→7) |
| `LEAD-CL-BETA-CUTS` | Claude CLI, Opus 5.5 | `claude-q/…/lead_beta_capped_layers` | β: cofinal compatible marked cuts / capped layers |
| `LEAD-CX-CAPFINGER-R12` | Codex | `codex-2/…/lead_cap_finger_r12` | R1 by cases (empty residual index / existing label); R2 prepared-lens decision and freeze only |
| `LEAD-CX-ROW2-SEAM` | Codex | `codex-4/…/lead_row2_seam_rounding` | single-seam rounding statement, phase 1 (freeze only) |
| `LEAD-CX-TRIAD-PAIR` | Codex | `codex-3/…/lead_triad_one_pair` | cancelling 2/3-pair `OneTriad` instance |
| `LEAD-CX-REVIEW-TRIAD-R3` | Codex | `codex-desk/…/lead_review_triad_r3` | independent review of the frozen triad contract R3 |

## Next (not dispatched)
Rows 3–6 of Theorem 5.1 after the Fable design; `controlledIteration_to_SourcePlacement`; `geometricInputRealization`; row 2
smooth multistage realization after the seam statement is reviewed; raw comparisons (only for legacy consumers); the joint
association geometric producer (after actual source placements); §10 H1–H6 design; H1 protected exchanges.

## Older entries (checkpoint board)

## Theorem 8.1 for the ideal design: frozen model, reviewed, obligations
Model and statements: `codex-2/…/lead_ideal_handle_model` (`943ecd915`); review PASS_WITH_SCOPE, no major defect
(`agent/codex 23864cea9`). `idealTheorem81Target` follows from the proved Ambient statements, Step 3 and eight
obligations. Seven are proved and accepted by the lead's gates (`claude/research/git_claude/lead_accept/`):
| Obligation | Worker scope and commit | Lead gate |
|---|---|---|
| `ambientManifoldTarget` | `deepseek-3/…/DS-LEAD-002-ambient-manifold` (`e49f812be`, DeepSeek harness) | `AcceptAmbientManifold` |
| `typeIIIFlatTarget` | `codex-4/…/lead_handle_flat_cell` (`5e899525d`) | `AcceptHandleFlatCell` |
| `annularSaturationTarget` | `codex/…/lead_handle_saturation` (`0e49c246d`) | `AcceptHandleSaturation` |
| `handleQuotientTopologyTarget` | `codex-2/…/lead_handle_quotient_topology` (`15469b198`) | `AcceptHandleQuotientTopology` |
| `majorantTransportTarget`, `annularCollarGluingTarget` | `codex-2/…/lead_handle_majorant_gluing` (`4a1596ae8`) | `AcceptHandleMajorantGluing` |
| `singleFlatCellCompletionTarget` | `codex-desk/…/lead_handle_cell_completion` (`4c0fe608a`) | `AcceptHandleCellCompletion` |

NOT provable as frozen: `majorantOpenRestrictionTarget` is equivalent (proved, `agent/codex 26346a715`) to the general
majorant shrinking principle (Freedman 7.3) for arbitrary proper quotient maps of 4-manifolds, which needs a
deformation theorem the project does not have. Lead decision: replace its one use (the Ambient quotient restricted
to the annular domain) by an application-specific statement `annularMajorantTarget` and a revised reduction
`idealTheorem81ReductionR2Target`; both are FROZEN in `codex/…/lead_handle_annular_majorant` (`38a62a8e0`), UNPROVED and UNREVIEWED; next: independent review,
then proofs. RISK: elements may accumulate at the frontier of the annular domain.

## Design (statements only)
| Task | Scope | State |
|---|---|---|
| Compact triad interface | `codex-4/…/lead_triad_interface` | revision 1 REJECTED by review; revision 2 BLOCKED (`b1f7873cc`: honest instances not constructed); PARKED by the lead |
| §10 skeleton | `codex-4/…/lead_section10_skeleton` | revision 3 committed (`e4f944f96`), not re-reviewed; H1–H6 DESIGN-OPEN |
| Threading contract and `CONSUMER_OF_ROWS_8_10.md` | `codex-3/…/lead_threading_contract` (`9a2fe1edd`) | reviewed (`c6c9b60be`) |
| Relative-collar endpoint, `ofCommonQuotient` adapter (proved, elementary) | `codex-3/…/lead_collar_endpoint` (`c37ecd26b`) | reviewed (`agent/codex-2 d93745dad`): interfaces PASS_WITH_SCOPE, adapters PASS |
| Theorem 5.1 placement contract, `ROW8_STATE.md` | `codex-3/…/lead_placement_contract` (`07ffa4285`) | reviewed (same record): **BLOCKER** (frontier taken in an ambient with boundary) and two MAJOR findings; the projection PASS; must be revised and re-frozen |

## Known gaps without an owner (do not report as planned work)
- The heightwise branch comparison between the ideal 4D design and the actual Casson design (adapter review,
  finding 1); the β side (row 8: controlled reembedding, `OpenCassonPlacement`, `ControlledSBPlacement`).
- `RelativeOpenStandard P` (row 10's final consumer: the open Casson space is the standard open handle relative to
  the prescribed collar): the chain from the α/β approximation statements to it is being written by the threading
  review.
- H1–H6 of §10 as theorems (improved ends, blueprint, Whitney towers, deferred Whitney isotopy, chunk products);
  block charts onto the marked product `P × unitInterval`; the initial state of the cap finger iteration.

Briefs: `TASK.md` in each scope; dispatch logs and follow-ups:
`claude/research/git_claude/top_down_skeleton/dispatch/<task>/`. Resume a session with its thread id (first line of
its `events.jsonl`): `codex exec resume --dangerously-bypass-approvals-and-sandbox -m gpt-6.1-sol -c 'model_reasoning_effort="ultra"' --json -o … <thread> - < PROMPT.md`.

### Round 15, afternoon log (2026-11-16, lead)
- Accepted: AcceptPCollA2SmoothNeg (6337cf3590), AcceptH1ArcEuclid (5f92a04f92), AcceptDSBirthOrbit (0754aa1e49, DS-LEAD-010 second
  attempt), AcceptH1I2Graph (3bdfbc7f3c: `graphReplacementLeaf_holds`, `componentTransferLeaf_holds_unconditional`),
  AcceptPCollA2Glue (c453e8274c: certified A2 target depends only on `core_other`, `cone_local`, `cone_far`),
  AcceptH1Frontier (d5594e31d2: `stagesMeetFrontier_of_sides`, CONDITIONAL on `SideNonContainment R`).
- Running: LEAD-CX-PCOLL-A2 PROMPT10 (core_other, cone_far), LEAD-CX-A2-CONELOCAL, LEAD-CX-STAGE-BASE-A5 PROMPT11,
  LEAD-CX-GP-DESIGN PROMPT6, LEAD-CX-H2-B2-SPIKE PROMPT3, LEAD-CX-H1-ARC PROMPT2 (manifold transport, lead route: one seed, ambient
  moves, one junction), LEAD-CX-H1-I2 PROMPT3 (`NetInjectiveRouting R`), LEAD-CX-H1-FRONTIER PROMPT3 (`SideNonContainment R`),
  LEAD-CX-REGISTER PROMPT2 (true leaf count: decomposition evidence for the 79 undecomposed entries).
- LEAD-CX-H1-FRONTIER died once with Codex "Bad Request" (not counted as a failed submission); resumed on the same thread.
- Schedule written on the human's request: `coord/lead/SCHEDULE.md` (e4f80a727d): 191 open register entries, about 507 leaves
  (estimate, range 350–750), about 546 worker-days, centre 24 weeks (2027-05-02), range about 3–10 months; decision points
  11/22, 12/06, 12/20, 01/31. The leaf estimate is to be replaced by LEAD-CX-REGISTER PROMPT2's evidence.
- Failure counts unchanged: A2 injectivity cases and A5 endpoints are over the two-failure threshold (lead may take over on the
  next failure); H1 network leaf 1; H1 arc leaf 1 (third I2 attempt) + stop at transport gap.

### PAUSE REQUESTED by the human (2026-11-16, about 02:50Z)
Verbatim: "如果这么艰难，就先冻结检查点， 先暂停吧， 但是等所有agent回复最新的进展后再暂停".
- From this moment the lead launches NO new task and NO continuation. The prepared I3 assignment for codex-2 is NOT launched.
- Accepted just before: AcceptStageBaseA5Endpoints (c36a1040ac): `localEndpointTargetR4_holds`, `parentCompatibilityTargetR4_holds`,
  `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget` (only hypothesis: certified A2).
- Still running, each to be accepted (or recorded with a checkpoint note) when its final message arrives, then nothing follows it:
  LEAD-CX-PCOLL-A2 PROMPT10, LEAD-CX-A2-CONELOCAL, LEAD-CX-GP-DESIGN PROMPT6, LEAD-CX-H2-B2-SPIKE PROMPT3, LEAD-CX-H1-ARC PROMPT2,
  LEAD-CX-REGISTER PROMPT2, LEAD-CX-H1-I2 PROMPT3, LEAD-CX-H1-FRONTIER PROMPT3.
- After the last report: checkpoint in `coord/resumptions/20261116-checkpoint/CHECKPOINT.md`, local commits only (no push unless asked).

### PAUSED — checkpoint 20261116T035237Z
All eight sessions reported; accepted: AcceptH1FrontierAnchors (9c1fc55870), AcceptPCollA2ConeFar (c723838d8a), AcceptGPLGlobalParts
(40e2a3afdf), leaf inventory (claude-q 7c7bcc5a95, no gate: no Lean), AcceptH1I2Routing (cec4611b62), AcceptH1ArcTransportParts
(67487e3587), AcceptPCollA2ConeLocal (b4ccc74203), AcceptB2BirthParts (8dfefb8f3d). Round 15 integrated in 1cca3d4883.
Nothing is running. Restart guide: `coord/resumptions/20261116-checkpoint/CHECKPOINT.md`. Not pushed.
