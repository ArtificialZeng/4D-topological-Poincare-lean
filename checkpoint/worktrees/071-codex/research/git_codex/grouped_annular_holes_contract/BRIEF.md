# DS060 — grouped annular batches, actual normalized holes, puncture consumer

Owner: existing DeepSeek session on `agent/deepseek`; do not start another model for this proof. Proposed exclusive author scope: `research/git_deepseek/DS-060-grouped-annular-holes/GroupedAnnularHoles.lean`, its own receipts/handoff. Root registers/dispatches. This Codex scope contains **specifications only**, not claimed proofs.

## Why this is new and needed

DS059 checkpoint 3 (`6c0dd97ba80df3517f660ab97ae30f77603ca9a5`) handles one chart batch per exhaustion layer. Root's actual compact chart cover has finitely many batches `j : Fin (k n)` in layer `n`, each with its own finite original top-face index. Flattening `(n,j)` into a new natural index would silently replace the actual `K n` avoidance condition and is not a valid use of the old theorem.

Preserve `I = Σ n : ℕ, Σ j : Fin (k n), TopFaces (g n j).S (g n j).L` and the original normalized charts `(d n j).charts s`. No new chart, scale, hole, or target topology is selected by this task.

## Exact contract

The actual Lean-checked declarations are in `TypeSmoke.lean`, namespace `DS060GroupedAnnularHolesContract`. Copy the specification declarations into your own uniquely named author module or import this frozen specification; preserve the displayed meanings. `GroupedOriginalBatches` contains the original per-batch `BufferedShellData` and `OriginalHoleFamily`; it contains **no** global separation or local-finiteness conclusion.

Prove the two terminals:

```lean
theorem grouped_family_checkpoint : GroupedFamilyCheckpoint
theorem grouped_puncture_consumer_checkpoint : GroupedPunctureConsumerCheckpoint
```

Checkpoint 1 input: actual per-batch buffers satisfy

```
chart n j '' buffer n j ⊆ interior (K (n+3)) \
  (K n ∪ all doubled original holes in lexicographically earlier (m,l) batches).
```

Here `(m,l) < (n,j)` means `m<n ∨ (m=n ∧ l.val<j.val)`. This is the placement delivered by the finite protected-batch construction, not an assumed final `LocallyFinite` result.

Checkpoint 1 conclusions: original closed radius-2 balls are in chart sources; their actual images are compact, pairwise disjoint, and locally finite; each finite prefix index is finite; and the global/prefix radius-1 image unions equal exactly the unions of the **original** `(d n j).closedHoles`.

For local finiteness combine all finitely many batches/faces at fixed `n` into one set `T n`, show `Disjoint (T n) (K n)`, and use existing `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion`. Then use finite fibers to recover the nested-sigma family. Reuse the DS059 proof pattern; do not reprove the general exhaustion lemma. Within a batch reuse `d.separated2`; across batches use actual lex placement. Reuse `source2`, `compact2`, `finiteFaces`, `doubleInside`, and actual `g.selected` containment.

Checkpoint 2 uses the actual puncture of the original compact metric four-manifold. Its canonical finite selector is

```
Prefix n = Σ m : Fin (n+1), Σ j : Fin (k m.val), Faces m.val j
select n ⟨m,j,s⟩ = ⟨m.val,j,s⟩.
```

Use checkpoint 1 and the existing `LashofPerforatedExhaustionInteriorCover.exists_original_puncture_regular_family_of_whole_old_stages`. Its `c/hc/hsep/hLF/J/select` are the family just constructed, not unrelated data. The conclusion retains the actual whole-hole push-off, actual regular family on the original puncture, omitted **same original closed holes**, and stage value formula. Do not reconstruct push-off, representative gluing, or whole-old restriction.

## Explicit unresolved inputs, not counted as completed

Root supplies the actual infinite stage sequence: monotone `D n`, regular representatives `f n`, whole-interval formal representatives `H n`, their literal `WholeOldRepresentativeAgreement`, and the finite-prefix perforated coverage of `K(n+1)`. This task does not assume a desired global regular family; it derives one **conditionally on those stated stage inputs**. It does not manufacture the actual stage sequence. The puncture charted-space instance is explicitly the same one required by the existing consumer; its known construction stays external.

Checkpoint 1 is the new grouped geometric fact; checkpoint 2 connects that precise fact to the real consumer. No independent-review waiting is required between checkpoints after author compile/commit. Final S2, smoothing, DET and Poincaré remain incomplete until their own dependencies close.

## Exact source paths, no recursive search needed

- `/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-059-cross-batch-holes/CrossBatchHoles.lean`, checkpoint 3 and reused placement argument, `6c0dd97b`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_perforated_compact_extension/SameOriginalHoleFamily.lean`, original `OriginalHoleFamily` fields.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/perforated_exhaustion_interior_cover/WholeOldPunctureRegularGlobalization.lean`, actual terminal consumer.
- Same directory: `PunctureStageRegularGlobalization.lean`, `PerforatedExhaustionInteriorCover.lean`.

Literature correspondence: the finite-annular-exhaustion assembly of the Lashof local-to-global open-immersion route and the existing original-hole push-off. These elementary grouping/selector lemmas are newly formalized plumbing, not claimed as a separately sourced deep geometric theorem.

## Tested environment

This directory's `environment.json` combines the already compiled global-consumer bank and DS059/DS058 banks. `compile.py` writes only its assigned `cwd/objects/evidence`. Official Lean 4.35.0. To run the specification: `python3 compile.py TypeSmoke.lean TypeSmoke` in this directory.

For author code copy the helper/environment into the DS060 scope, change `cwd` and `objects` to that scope, and prepend **only your new objects** to the inherited `LEAN_PATH`. Keep inherited objects read-only. Do not rebuild the libraries. Query axioms for every new theorem and freeze proof + handoff commits. These specification definitions themselves are not theorem proofs and must never be reported as discharged checkpoints.
