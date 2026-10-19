# DS059 — actual cross-batch doubled-hole separation and local finiteness

SPECIFICATION ONLY. `TypeSmoke.lean` typechecks three exact target propositions;
none is asserted proved here. DS058 `86b12a11` was read for its actual consumer
signature and author receipt, not recompiled or independently reviewed.

Proceed through all three checkpoints without waiting for routine acceptance
between them. Submit each successful checkpoint with its real compile/axiom
receipt; keep the mathematical task active until all three or a precise blocker.
Recommended one new module: `ActualCrossBatchHoles.lean`; namespace
`DS059ActualCrossBatchHoles`. Formal dispatch and ownership remain root's job.

## Checkpoint 1 — placement of the actual newly produced family

Prove `actual_batch_placement :
CrossBatchHolesConsumerContract.ActualBatchPlacementSpec`.

Take actual `g : BufferedShellData χ D F B C` and `d : OriginalHoleFamily g`.
From the supplied DS058 buffer containment, derive containment of **the same**
`d.charts s '' closedBall 0 2` in that buffer and disjointness from every old
doubled carrier. Use `d.doubleInside`, `interior_subset`, and
`(g.selected s.val s.property.1).1` to get into `χ '' B`. Do not assume separation
or substitute a new chart family. The actual `c_s` normalization is already fixed
by `d.formula`, `d.same1`, and `d.same2`.

## Checkpoint 2 — generated annular batch, not an assumed family

Prove `exists_generated_annular_batch :
CrossBatchHolesConsumerContract.GeneratedAnnularBatchSpec`.

Call these existing terminals in order:

1. `DS058OriginalAnnularBuffer.exists_original_annular_buffer` with the original
   old charts/radii and prior core/shell coverage. It produces the specified
   remainder C and actual open/compact U/B.
2. `LashofActualPerforatedCompactExtension.exists_actual_perforated_compact_extension`
   with formal carrier `univ`, the supplied original fOld/φ/hOld and those U/B/C.
   Use `subset_univ` for the two formal-carrier containments. This produces g/d,
   `ExactPerforatedGeometry`, and the entire prescribed interval comparison.
3. Apply checkpoint 1. For required coverage, DS058 gives
   `(χ '' C₀) \ H ⊆ D ∪ χ '' C`; `ExactPerforatedGeometry` gives D inside
   `g.carrier` and `(χ '' C) \ d.closedHoles ⊆ g.carrier`. This proves exactly
   the written coverage outside H and new **closed** holes.

This explicitly consumes the genuine finite proof output (`866bb0fb`) and its
actual normalized holes. It is not a wrapper that assumes the desired new
separation or regular extension. The mathematical scope remains one compact
piece in one chart, not an unproved finite chart cover of an exhaustion band.

## Checkpoint 3 — dependent sigma family of actual batch charts

Prove `actual_batch_sigma_family :
CrossBatchHolesConsumerContract.ActualBatchSigmaFamilySpec`.

The family is definitionally `fun i : Σ n, TopFaces (g n).S (g n).L =>
(d i.1).charts i.2`. The input is a sequence of **actual finite-producer record
types** g_n/d_n and the actual buffer-placement invariant outside K n and all
previous doubled carriers. Do not replace it with arbitrary charts having
assumed pairwise disjointness or local finiteness.

* Same-stage pairs use `(d n).separated2`; different stages use checkpoint 1
  and the earlier-stage component of the actual forbidden union.
* Source and compactness are `(d n).source2` / `(d n).compact2`.
* Put `T n = ⋃ s, (d n).charts s '' closedBall 0 2`. **Reuse**
  `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion` with `K.exists_mem`,
  `K.subset_interior_succ`, and checkpoint 1's avoidance of K n. This exhaustion
  theorem already exists; do not reprove it.
* The only remaining indexing step is finite fibers: `(d n).finiteFaces`
  gives `Finite (TopFaces (g n).S (g n).L)`. For a neighborhood meeting finitely
  many T n, use `Set.Finite.sigma` with those finitely many stage indices and
  their finite `univ` fibers. The actual individual intersection-index set is
  a subset of that finite dependent sigma set.

**Boundary:** this last theorem is conditional on the explicit sequence and
placement invariant. It does not construct an infinite recursive batch sequence,
prove its coverage invariants, or establish representative domain persistence.
Its output is exactly the global source/compact/separation/LF interface needed
by the existing original-hole push-off machinery. Actual sequence existence
and eventual regularity remain separate consumers. In particular the current
checkpoint-2 closed-hole coverage must not silently be presented as open-hole
coverage for a future recurrence; an appropriate strengthening can later use
`ExactPerforatedGeometry`'s exact carrier equality and `g.covers`.

## Direct sources and tested environment

* DS058: `deepseek/research/git_deepseek/DS-058-original-annular-buffer/OriginalAnnularBuffer.lean`.
* Actual finite output: `codex/research/git_codex/actual_perforated_compact_extension/`
  `BufferedShellRepresentatives.lean`, `SameOriginalHoleFamily.lean`,
  `ActualPerforatedCompactExtension.lean`.
* Existing LF theorem: DS001 `TubeAssembly.lean:2125`, namespace `LashofTubeAssembly`;
  tested object bank `codex/research/git_codex/radial_family_joint_bank/fresh_gate_02/objects`.
* Original-hole consumer: `whole_original_holes_pushoff/WholeOriginalHolesPushOff.lean`.
* Existing partial-globalizer requires separate domain persistence/stationarity:
  `partial_stage_globalization/PartialStageGlobalization.lean`; do not redo it or
  root's `interior_carrier_regular_gluing` work.

`environment.json` adds only this specification's own objects, actual finite
output objects and DS058 objects to the prior finite producer environment, with
the existing TubeAssembly bank appended. All three definitions and every listed
API check passed official Lean 4.35.0, exit 0, zero warnings. This is a typecheck
of **contracts**, not validation of their unimplemented proofs. No producer was
rebuilt, no DS source changed, and no DS task/message dispatched here.
