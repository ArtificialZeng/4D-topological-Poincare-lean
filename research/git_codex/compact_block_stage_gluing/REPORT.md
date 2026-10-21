# LEAD-016 first leaf: compact-block stage gluing (Q1)

Author: Codex CLI 4, 2026-10-22. Leader: Claude. **Author verified, conditional
geometry; no independent review or commit claimed.** No Git or model dispatch.
All new files are confined to this scope and `../proper_hcob_blueprint_plan/`.

## Result and exact consumer

`Poincare4D.CompactBlockStage.compactBlockStageTarget_holds` proves the frozen
actual-W Target at arbitrary universe u. Given actual compact blocks in
`CappedCylinder (U : Set ({p}ᶜ : Set M))` and compact pieces in
`({p}ᶜ : Set M) × unitInterval`, homeomorphisms on individual blocks, equality
on overlaps, exact matching incidences, and both finite-union interior covers,
the proof constructs
`ProperExhaustionProduct.CompatibleExhaustionHomeomorphs` on these same spaces.
`Realizes` identifies its K/L with the actual finite unions and proves its maps
agree with every original block chart, including seams. No cumulative-stage
homeomorphisms or stage compatibility are raw inputs.

The construction derives inverse-chart overlap equality from forward equality
and incidence, then pastes each finite union using closedness of its compact
blocks in the Hausdorff ambient spaces. It proves both inverse identities,
both continuities, stage compatibility, compactness of both stage systems,
cofinality for **every compact subset** in either space, and preservation of
any prescribed marked trace on every stage.

The raw target consumer `exactRawConsumer` has exactly the frozen Prop type.
`actualBlockProductCore` then really uses its newly constructed E in existing
CL-Q-CORE's `sameWBareProductOfExhaustionTarget_holds` (leader-reported pin
`10df0444e`, read-only `claude-q` objects). The global exhaustion-to-homeomorphism
argument was reused, not duplicated.

`poincare_of_actual_compact_block_charts_core` also compiles against the
unchanged original universe-polymorphic
`ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`.
Every original chart, smoothness, second-countability, SC, SCI, end-equivalence,
physical-boundary, disjoint-end, empty-side and finrank hypothesis is copied
unchanged. The receipt verifier checks this binder prefix byte-for-byte.
Only its final requested conclusion is replaced by the **named missing Prop**
`Poincare4D.CompactBlockStage.ActualCompactBlockCharts p U`.
There is no new dimension antecedent or global Boundaryless instance.

## Receipts and reproduction

All commands ran in
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/compact_block_stage_gluing`.
Official compiler verification is `environment/toolchain.json`: Lean **4.35.0
Release**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
`environment/build.py` copies the official scope wrapper pattern with the
existing self-watchdog: 4 GiB RSS, 240 seconds, source/environment snapshots,
streamed logs and receipts; unchanged watchdog-killed runs are refused.
No watchdog kill occurred and no old dependency was rebuilt.

| Final source-bound receipt (all exit 0) | Meaning |
|---|---|
| `build/CompactBlockStageTarget-002.json` | frozen raw target, before proof |
| `build/CompactBlockStageCore-003.json` | final construction, compact cofinality and marked traces |
| `build/CompactBlockStageConsumer-002.json` | exact raw Target, same-W CL-Q consumer, original terminal Core |
| `build/GateCompactBlockStage-001.json` | **ALL63**, transitive std3 and safety |

Gate counts: Target **28**, Core **32**, Consumer **3**. This includes **12**
generated/internal-detail declarations; there are no private declarations in
these modules. The gate also checks current-module constants (count **0**).
It rejects owned axioms, unsafe, partial, implementedBy, and any transitive
axiom outside `propext`, `Classical.choice`, `Quot.sound`. It lists every owned
name and dependency set in `build/GateCompactBlockStage-001.log`.

The successful Core002 was superseded by Core003 only to add the useful
compact-cofinality conclusion. All failures are preserved with source snapshots:

* Target001: `prefix` is a Lean keyword; renamed to `stageUnion` before proof.
  Initial freeze metadata remains in `environment/target-freeze.json`;
  accepted raw bytes are `environment/target-freeze-002.json` and Target002.
  Thus the requested first target attempt exists but **did not pass**; the
  successful freeze receipt is honestly Target002.
* Core001: a compatibility proof needed explicit subtype arguments; repaired.
* Consumer001: missing namespace open for the original `CappedEndEquivalences`;
  repaired without changing the copied hypotheses.

Reproduce only via the scope wrapper, in dependency order:

```sh
python3 environment/build.py CompactBlockStageTarget
python3 environment/build.py CompactBlockStageCore
python3 environment/build.py CompactBlockStageConsumer
python3 environment/build.py GateCompactBlockStage
python3 environment/verify_receipts.py
```

The executed final check is `verification.json`: current-source/snapshot/log/
environment/wrapper/object hashes, all final successful receipts, complete
attempt history, gate coverage and the original endpoint hypothesis comparison.
Environment and read-only reference paths are recorded locally, not copied
into chat. Source `Core` and `Consumer` were unchanged after their final builds.

## Honest residual and next leaves

The result closes **Q1 bookkeeping only**. `ActualCompactBlockCharts p U` is
not proved or asserted. Its chart field already requires real local block
homeomorphisms; its overlap, incidence and both interior-cover fields require
the actual proper geometric assembly. This is a substantial missing producer,
not a convenient relabeling of an already proved theorem.

In the blueprint, the missing producer is Q2: following the actual cancelled
Z_i product lines through at most two adjacent pieces, assigning actual compact
product carriers, and proving the seams, incidences and cofinal covers. Q2
depends on the end/slab/handle blueprint, both Whitney-tower applications,
threading and relative transport, the deferred ambient topological isotopy,
and marked geometric cancellation. LEAD-013 still owes its named improved
ends/relative 2/3 presentation; LEAD-014 still owes its local Lemma10.1,
Theorem10.1/DET and marked-cancellation producers; Claude's CH standardness
interface remains open. See the companion PLAN for exact requested sketches
and producer/consumer edges.

For the leader, next bounded candidates are B0's actual slab comparison and
marked incidence once LEAD-013 E/R land; D0's actual primitive homology and
spherical-dual bridge; X2's actual same-pairing/excision bridge; C1's framed
tower-handle transport once DET/CH collar matching lands. These are suggestions
inside LEAD-016, not new dispatch or priority changes. Do not duplicate
LEAD-014's active local disk/cancellation leaf.

No unconditional same-W product, grand cancellation, DET, Casson standardness
or original Poincare theorem is claimed. The original theorem remains open.
