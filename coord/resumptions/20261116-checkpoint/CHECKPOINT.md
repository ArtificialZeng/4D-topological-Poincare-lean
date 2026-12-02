# Checkpoint 20261116T035237Z (UTC; 2026-11-16 local) — PAUSED on the human's instruction

The human, after the lead's schedule (centre about 4.5–5.5 months), wrote: "如果这么艰难，就先冻结检查点， 先暂停吧， 但是等所有agent回复最新的进展后再暂停".
The lead stopped dispatching at about 02:50Z, waited for the eight running Codex sessions, accepted each report, integrated round 15,
and wrote this file. **Nothing is running** (no `codex exec`, no `dsh_bounded_worker`). The original theorem
`poincare_4d_topological` is INCOMPLETE; nothing conditional below may be reported as the original theorem.
**Pushed 2026-11-16 on the human's instruction ("推送")** to the private repository
`git@github.com:ArtificialZeng/4D-topological-Poincare-lean.git`, without force; remote `main` (`2707bd748`) untouched; all 15 refs
verified with `git ls-remote`. (This paragraph was committed after the push: the remote holds `integration bd8870c1de`.)
- Identical to the local heads, as `checkpoint-history/20261116T035237Z/branches/<branch>`: `agent/claude`, `agent/claude-q`,
  `agent/codex`, `agent/codex-2`, `agent/codex-4`, `agent/deepseek`, `-2`, `-3`, `-4`, `-5`, `-6`.
- Snapshots (head tree minus the two `FROZEN_TYPES.txt` dumps over GitHub's 100 MB limit; parent = the snapshot pushed at checkpoint
  20261113T175842Z), as `checkpoint-history/20261116T035237Z/snapshots/<branch>`: `integration` → `cec10bbbef`
  (= `claude/latest-checkpoint-20261116`), `agent/codex-3` → `a482b61681`, `agent/codex-desk` → `6f0b53624a`. Kept locally under
  `refs/checkpoint-snapshots/20261116T035237Z/<branch>`; local history unchanged.

## 1. Restart in five steps
1. Wait for the human's explicit instruction to resume. Authority: `integration/coord/LEADERSHIP.json`, `CLAUDE.md` of the lead worktree.
2. Read this file, then `integration/coord/lead/STATUS_BOARD.md` (round 15 logs) and `integration/coord/lead/SCHEDULE.md` (§6 corrections).
3. Rules in force at the pause: lead-only; hands-on allowed for a task after two failed submissions (2026-11-16); report on the fixed
   16-row ledger (§4) plus burn-down numbers; every estimate with its basis (leaf inventory, measured throughput, allocation, dates).
4. Resume the queue in §5 from the named Codex threads (`dispatch/tools/launch.sh <task> <worktree> <PROMPT file> <thread id>`).
5. The Claude CLI lane stays unusable (no API key on the machine; never use the machine login).

## 2. Where the state is
| Branch | Head at this checkpoint |
|---|---|
| `integration` | the commit containing this file; round 15 integrated in `1cca3d4883` (21 worker scopes, 35 gates) |
| `agent/claude` (gates, briefs) | `8dfefb8f3d` |
| `agent/claude-q` | `7c7bcc5a95` |
| `agent/codex` | `77ed162cdd` |
| `agent/codex-2` | `8ddcc30c99` |
| `agent/codex-3` | `a23875da21` |
| `agent/codex-4` | `8c84d2f508` |
| `agent/codex-desk` | `8adebcac49` |
| `agent/deepseek` … `-6` | `101aa0b8fa`, `a858aaffc6`, `6594d04900`, `204a5f67d9`, `a9819578f9`, `cf23c4b4f0` |

Lead tools and briefs: `claude/research/git_claude/top_down_skeleton/dispatch/` (briefs committed up to `722469f76c`; the continuation
briefs of the last hour are in the task directories). Gates: `claude/research/git_claude/lead_accept/`.
Obligation register and leaf inventory: `claude-q/research/git_codex/lead_obligation_register/` (`SUMMARY.md`, `LEAF_SUMMARY.md`).

## 3. What round 15 (2026-11-16) produced — 35 lead gates, all with the three standard axioms only
Unconditional theorems:
- H1 handle model CLOSED: `handleNeatTargetR2_holds : ∀ mode, handleNeatTargetR2 U mode` (AcceptH1HandleChain).
- H1 I2: `graphReplacementLeaf_holds`, `componentTransferLeaf_holds_unconditional` (AcceptH1I2Graph); Euclidean embedded arcs
  `ARC.Final.embeddedArcTarget_holds` (AcceptH1ArcEuclid); endpoint straightening `ARC.endpoint_parameter_straightening`
  (AcceptH1ArcTransportParts).
- General position, chart level, all five frozen statements (AcceptGPLSupported, AcceptGPLDisk); global-layer parts: pasting,
  transport, uniform C¹ bounds, joint lifts (AcceptGPLGlobalPartial, AcceptGPLGlobalParts).
- H2: C2 algebra `columnReductionTarget_holds`, `kernelBasisTarget_holds` (AcceptH2C2Algebra); B2 programme pieces
  `product_birth_exists`, `frozen_birth_chart_obstruction` (AcceptB2BirthParts); DeepSeek helpers DS-006…DS-011 (six gates).
- Row 4 leaf B7a, topological half (AcceptRow4B7a).
- Parent collar A2: `junctionSmallTarget_holds`, `continuousProduced_holds`, `outsideGammaInjective_holds`,
  `coneLocalRemainingCase_holds` (AcceptPCollA2ConeLocal), `cone_far` for both signs (AcceptPCollA2ConeFar).
- SmoothStage A5: `localEndpointTargetR4_holds`, `parentCompatibilityTargetR4_holds` (AcceptStageBaseA5Endpoints).

Conditional chains (each named hypothesis is OPEN):
- SmoothStage: `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget` (codex-2);
  `pcollA2CertifiedTargetR2_of_injectivity : FundamentalInjectivityProduced junctionSmallTarget_holds → pcollA2CertifiedTargetR2`
  (codex-desk, `lead_parent_collar_a2_tubes_smooth`); `fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior`
  (codex-4, `PCA2InjFinal2`). **The whole SmoothStage chain now has exactly ONE open input: `CoreConeInteriorProduced hJ`**
  (`PCA2CoreReduce10.lean` l. 63: a local-interior core point against the open cone phase at zero depth beyond the closed normal disk).
- H1 I2: `networkLeaf_holds' R : DisjointPaths U → NetworkLeaf R`; `arcSiteLeaf_of_transportTargets` from six frozen statements
  (`MoveTarget`, `SeedTarget`, `JoinedTipsTarget`, `EndTarget`, `ConnectorTarget`, `AssemblyTarget`, namespace
  `Poincare4D.H1.Handle.H1I2.ARCTransport`); `i2GeometryW_of_arc_network`.
- H1 frontier: `stagesMeetFrontier_of_sideSublevelAnchors : SideSublevelAnchors R → stagesMeetFrontier R`. **INTERFACE GAP**: the worker
  proved `sideNonContainment_requires_topBelowFour`, so `stagesMeetFrontier` is not derivable from the present fields of
  `OriginalRealization`; a field (`SideSublevelAnchors`, or the alternative `InitialExhaustionMeetsSides`) must be added and produced
  by the owner of `OriginalRealization`. This is a lead decision for the restart.
- Global general position: `globalDiskTransversalityTarget` OPEN (missing: improvement of the actual `Problem` pieces, finite-cover
  induction; a boundary-premise issue of the artificial disk is documented in the scope's `HANDOFF.md`).
- H2 B2: B2S4 OPEN — `frozen_birth_chart_obstruction` shows the raw baseline chart conflicts with the frozen critical-point/value
  normalisation (a compatible core normalisation and gluing are missing; the frozen B2S4 statement may need review);
  B2S5: `euclidean_radial_of_suppliers` under two unproved suppliers (normal relative filling, supported planar source shifts).

## 4. The ledger (the human's fixed 16-row table; estimates are the lead's judgment, credit only for unconditional theorems)
| # | Module | Weight | 2026-11-14 | Now | Note |
|---|---|---|---|---|---|
| 1–3 | outer reductions, proper homotopy and W, smoothing | 13% | 100% | 100% | inventory confirms row 2 complete and consumed |
| 4 | Morse, level bands, countable attaching | 8% | 70% | 70% | untouched |
| 5–7 | finite Casson stages, disks and caps, normal tubes | 21% | 85–99% | 85–99% (not verifiable) | no row-wide residual statement could be located |
| 8 | Freedman 4.3–5.1 reembedding | 14% | book 82%; lead 35–40% | book 82%; lead about 42% | SmoothStage one sub-case from closed; chart-level general position complete; rows 5–8 not started |
| 9 | Theorem 9.1 shrinking tool | 4% | 100% | 100% | untouched |
| 10 | infinite Casson standardness | 18% | ~60% | ~60% | untouched this round |
| 11 | Whitney disks, moves, DET | 12% | ~20% | ~20% | untouched; cap-finger line parked |
| 12–13 | 2/3-handle cancellation, infinite cancellation | 9% | ~65% / ~25% | ~65% / ~25% | untouched this round |
| 14 | final theorem | 1% | ~15% | ~15% | untouched |
| 15–16 | §10 blueprint, middle-level towers | none | H1 ~60%, H2 ~15%, H6 ~50% | H1 ~65%, H2 ~18%, H3–H5 designs settled, H6 ~50% | where round 15 went |
Total on the original weights: about 71% (about 66% with row 8 at the lead's estimate) — unchanged on the weighted rows since
2026-11-14, because round 15 closed leaves in the unweighted §10 rows and brought SmoothStage to one open sub-case without closing it.
Leaf inventory (not a percentage): 359 source-named requirements + 41 estimate-only slots + 5 engineering gates open; no exact
proof-leaf total is supported by the sources. Schedule: `coord/lead/SCHEDULE.md` (centre about 19–20 weeks from restart, range about
3–9 months, under 5% within one month).

## 5. Queue for a restart (closest to closing first; thread ids are Codex sessions to resume)
1. **A2 last sub-case** `CoreConeInteriorProduced` — codex-4, task LEAD-CX-PCOLL-A2, thread `01a1d54a-e8e7-7722-bc4a-2f7c7fd07433`.
   Over the two-failure threshold: the lead may do it hands-on. Then one glue module in a scope whose LEAN_PATH has
   `codex-4/…/lead_parent_collar_a2`, `codex-desk/…/lead_a2_cone_local`, `…/lead_parent_collar_a2_tubes_smooth`,
   `claude-q/…/lead_a2_outside_gamma`, `codex-2/…/lead_stage_base_assembly` ⇒ `smoothStageTarget` unconditional ⇒ B7a's
   `SubTowerSmoothInput`.
2. **H1 I2**: `DisjointPaths U` — codex-3, LEAD-CX-H1-I2, thread `01a1e1d8-e30c-73a3-a6d6-fc21fe6c0d46`; the six arc-transport
   statements — codex, LEAD-CX-H1-ARC, thread `01a1e204-7978-7472-97dc-e04003db92a7` (route in `LEAD-CX-H1-ARC/PROMPT2.md`).
3. **H1 frontier interface gap** — lead decision first (add the field to `OriginalRealization` and find its producer); worker thread
   LEAD-CX-H1-FRONTIER `01a1e220-30c0-7571-b755-e094f7a84954` (codex-desk).
4. **H1 I3** (`i3GeometryW`, statement in `claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean`): was about
   to be assigned to the free codex-2 worker when the pause came; no scope, no brief yet. Then I4, I5.
5. **Global general position** — codex, LEAD-CX-GP-DESIGN, thread `01a1d5e5-f12a-7232-9451-dd2a319c1758`.
6. **H2 B2** — codex, LEAD-CX-H2-B2-SPIKE, thread `01a1e1d1-ac3c-7ba2-89c1-9428577c3d57`: review the frozen B2S4 statement against
   `frozen_birth_chart_obstruction` first; six new helper statements in `B2SWorkerTargets2.lean` are candidates for DeepSeek.
7. Other threads with context: A5 (codex-2) `01a1d4da-f41d-7d70-a941-c84f728472be`; A2 glue/tubes (codex-desk)
   `01a1d5c7-11a2-7111-b497-fb78d8a45eaf`; A2 embedding `01a1e1f0-3ca4-75c3-a704-5eafc693ca83`; junction and cone-local
   `01a1d4f6-cb2c-7d73-b803-dd42b989ccb9`; outside gamma `01a1e215-3df4-7802-ae66-5ebd2223af77`; register/inventory (claude-q)
   `01a1e1d0-c84f-70d1-897e-c3f9b8e0505e`; C2 algebra `01a1e1d4-0744-7d32-aa5d-95be369dc9e4`; B7a `01a1e1e1-88cb-7882-9513-4a4ddf53a16d`.
8. Unchanged from the checkpoint of 2026-11-14 (§5 there): Theorem 5.1 row 4 leaves (B4a, B5.2, B7b/c, B8–B10) and rows 5–8, H2
   leaves other than B2/C2-algebra, H3–H5 producers, H6 actual exchange, rows 10–14, the `RadiusTarget` environment collision.

## 6. Failure counts at the pause (for the two-failure rule)
A2 injectivity (several continuations, three lead route errors corrected by the workers): over the threshold. A5 endpoints: closed.
H1 network leaf: 1 strike-out, then reduced to `DisjointPaths`. H1 arc leaf: 1 strike-out (third I2 attempt), one stop at the
transport gap, then reduced to six statements. Global general position: two partial deliveries. B2S4: one partial delivery with a
proved obstruction. H1 frontier: one API failure (not counted), then reduced to an interface gap.

## 7. Lessons of this period
- A bare time range is not accepted by the human: every estimate needs leaf counts, measured throughput, allocation and dates.
- The lead's own leaf estimate (79 × 5) double-counted nested entries; an inventory with path:line evidence replaced it within an
  hour. Ask for the inventory first.
- Raw line output (about 27k accepted lines per active day) is not the bottleneck; wrong routes, refreezes and interface gaps are.
  Two interface gaps surfaced only when a worker tried the leaf (`SideSublevelAnchors`, the B2S4 normalisation).
- Codex "Bad Request" and "model at capacity" events: resume the same thread; on-disk work survives.
- `accept.py --root NAME` with `--exclude=` for failed-abandoned modules works for parameterised theorems; check the namespace
  with `grep '^namespace'` before running the gate.

## 8. Commands
As in the checkpoint of 2026-11-14 §8 (`dispatch/tools/`: `mkscope_from.py`, `launch.sh`, `watch.sh`, `accept.py`, `mkgate.py`;
DeepSeek: `integration/tools/dsh_bounded_worker.py`). Integration of a round: in the `integration` worktree,
`git checkout <worker branch> -- <scope path>` for every accepted scope and `git checkout agent/claude -- research/git_claude/lead_accept/<Gate>`
for every gate, then one commit of exactly those paths.
