# DS061 — extract actual finite-run batches and exact original-hole ledgers

Owner: existing DeepSeek session, after DS060. Exclusive proposed source: `research/git_deepseek/DS-061-finite-run-grouping/FiniteRunGrouping.lean`, own build/evidence/handoff. This Codex scope is a typechecked contract only. Root owns the cross-layer natural-number recursion and actual exhaustion sequence.

## Exact input and output

Read only the two original finite-iteration files and the DS060 structures below. Input is any **existing** `run : FiniteRun K n s ps t`; no finite extension existence or availability is assumed or reproved.

The contract is `TypeSmoke.lean`, namespace `DS061FiniteRunGroupingContract`. Preserve the original types and sets. Prove:

```lean
theorem enumeration_checkpoint : EnumerationCheckpoint (φ := φ)
theorem prefix_placement_checkpoint : PrefixPlacementCheckpoint (φ := φ)
```

Checkpoint 1 extracts `entry : Fin ps.length → BatchEntry K n`. Each entry contains the literal intermediate `RecurrenceState`, original `AnnularPiece`, and stored original `BatchStep`. The inductive `EntryAt` relation ties the entry to that exact position in that exact `FiniteRun`. Its two constructors expose the head batch or recurse in the existing tail; they do not allow new g/d selection. Prove the original piece is `ps.get j` and all three terminal ledger equations:

```
final open holes    = initial open holes    ∪ union extracted normalized open unit holes
final closed holes  = initial closed holes  ∪ union extracted normalized closed unit holes
final doubled holes = initial doubled holes ∪ union extracted normalized closed radius-2 holes.
```

Checkpoint 2 accepts any enumeration satisfying `EntryAt`. For every position j, prove its intermediate state's open/closed/doubled ledger equals the initial ledger plus exactly the extracted prefix `i<j`. Then derive, from that step's original `placement` field,

```
piece[j].chart '' step[j].B ⊆ interior(K(n+3)) \
  (K n ∪ initial doubled holes ∪ all earlier extracted doubled holes).
```

Do not assume these prefix or placement conclusions as hypotheses. Do not choose a replacement chart or renormalize a second time.

## Reuse and mathematical detail

`BatchStep.result` already defines the genuine `Sum old.Index (TopFaces g.S g.L)` ledger. Reuse `extendedCharts` and `extendedRadii` from its direct imports; the new summand radius is exactly `1/4`. **All three same-hole identities already exist:** `LashofOriginalBatchRecurrenceData.originalCharts_open_hole`, `originalCharts_closed_hole`, `originalCharts_doubled_hole`, plus `originalOpenHoles_eq_normalized`. Reuse them directly; do not repeat the scaling argument. This task's new work is dependent run extraction and ledger/prefix induction only.

Induction on the already-constructed finite run is appropriate. The original `emptyHistory` and `extendHistory` constructors suffice. There is no request to construct an infinite history, repeat DS059 or DS060 local-finiteness proofs, produce a new compact chart cover, or prove the final open immersion.

## Real consumer

The typechecked `groupedConsumerFields` displays exactly how root will use the per-layer enumerations as DS060 `GroupedOriginalBatches`: chart=entry.piece.chart, oldCarrier=entry.state.D, target=univ, buffer=entry.step.B, compactPiece=the original `remainder`, geometry=entry.step.g, holes=entry.step.d. This mapping is bookkeeping only, not a proof that actual stages or global placement already exist.

Your terminal ledgers supply root's cross-layer hole identities; your prefix avoidance supplies same-layer ordering. Root combines them with its actual stage recursion to prove the **global** DS060 Placement condition. DS060 then supplies separation/local finiteness and its original-puncture consumer. Do not use DS060's desired placement as an input to this task.

## Exact local sources

- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/finite_annular_stage_iteration/AnnularRecurrenceState.lean`
- Same directory: `FiniteAnnularIteration.lean` (original `FiniteRun`, actual compiled finite extension), frozen `c98870fb0f46855cc87bada7eadd3fa0273df81c`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_perforated_compact_extension/SameOriginalHoleFamily.lean`
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/annular_representative_stage_step/AnnularRepresentativeStageStep.lean` and its direct original-ledger import, only as needed for `extendedCharts/extendedRadii`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_batch_recurrence_data/OriginalBatchRecurrenceData.lean`, exact open/closed/doubled normalization identities above.
- `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-060-grouped-annular-holes/GroupedAnnularHoles.lean`, cp1 `f7c71bd9` (do not modify).

Provenance: elementary finite bookkeeping of the actual Lashof annular-exhaustion construction, with exact original quarter-radius holes. This is not a new deep theorem or a closure of S2.

## Already tested environment

Official Lean 4.35: `python3 compile.py TypeSmoke.lean TypeSmoke` in this contract directory. Copy the helper/environment to the DS061 scope and change `cwd`, `objects`, plus prepend that scope's objects. Keep inherited paths in their tested order. In particular the DS060/global-consumer complete compatibility namespace must precede the older partial namespace bank; blindly putting all finite-iteration banks first causes a missing `SmallPerturbation.olean` import.

Declare the `EntryAt` inductive before opening `scoped Simplicial ContinuousMap`, or retain the explicit `Parameter (SimplexCategory.mk 0)` notation here; opening those scopes before this declaration caused a constructor-parser collision in the tested environment.

No `sorry`, new axiom, or target checkpoint proof occurs in this packet. Compile and audit your actual new theorems, commit checkpoint1 when ready, then continue checkpoint2 without waiting for routine review. Preserve existing sources; no rebuild of unchanged dependencies.

## Immediate authorized execution

DS060 both checkpoints were completed at 3177b092 and are already usable.
This DS061 is one continuous two-checkpoint goal. ACK in Git, implement and
compile checkpoint1, commit it, then continue checkpoint2 without waiting for
ordinary review or a further launch message. Root now has the actual infinite
sequence at 5006f4bf and the original puncture instance at 71f39444; your exact
original-hole ledger is their next consumer. Do not rebuild these producers.

The packet helper has already been redirected to your owned DS061 directory:

    python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-finite-run-grouping/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-061-finite-run-grouping/FiniteRunGrouping.lean FiniteRunGrouping

Print both terminal axioms, record the actual Lean4.35 command/exit and proof
SHA, then handoff. If genuinely blocked preserve the exact proof state and
attempts; ordinary dependency-index/compiler errors are authorized repairs,
not a reason to request a new user start. No application installation/restart,
account/security changes, public push, or overlapping worker.
