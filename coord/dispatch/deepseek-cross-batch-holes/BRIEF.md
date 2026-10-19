# DS059 — one continuous module goal: actual cross-batch hole geometry

Owner: existing DeepSeek desktop on agent/deepseek. Exclusive source directory:
`research/git_deepseek/DS-059-cross-batch-holes/` and `coord/handoffs/DS-059*`.
Use `CrossBatchHoles.lean` and namespace `DS059CrossBatchHoles`.
Do not touch other author directories or reopen DS057. Its preserved partial
proofs and draft have been completed separately by Codex at 3b3e7a80, consumed
in the real finite producer 866bb0fb. DS058 86b12a11 is an immediately usable
compiled candidate; there is no routine review wait.

## Goal and authorized continuation

Complete all three propositions in TypeSmoke.lean as actual Lean theorems.
This is one module goal with three checkpoints, not three separate permission
requests. After compiling/committing a checkpoint, continue to the next listed
checkpoint in this scope immediately. Ordinary compiler repair is authorized.
Do not terminate at a plan/status-only response or request another start prompt.
If a concrete premise is false, preserve the exact error/counterexample and
handoff; do not weaken it. The theorem goal is this bounded module, not a claim
that all smoothing or Poincare has become proved.

1. `ActualBatchPlacementSpec`: transfer real `g.selected` and `d.doubleInside`
   into the same doubled-hole placement inside the DS058 buffer, and deduce
   disjointness with every old doubled carrier. No new chart selection.
2. `GeneratedAnnularBatchSpec`: actually run DS058 and the finite producer
   `exists_actual_perforated_compact_extension` at 866bb0fb, using the supplied
   original old representative/full homotopy and global formal datum. Output
   actual g/d, full ExactPerforatedGeometry and IntervalRepresentativeComparison,
   old/new hole coverage and double-hole placement/separation. Do not replace
   this producer by a theorem assuming the desired g/d result.
3. `ActualBatchSigmaFamilySpec`: from the explicitly supplied generated batch
   sequence and actual placement invariant, assemble the original sigma-index
   chart family, double-ball source/compactness, pairwise separation and local
   finiteness. This checkpoint does not construct that recursive sequence.
   Use the EXISTING `LashofTubeAssembly.locallyFinite_of_avoids_exhaustion`
   for batch unions; only the finite-fiber sigma transport is new if needed.

## Inputs and narrow reading

Read TypeSmoke.lean; DS058 source at 86b12a11; `SameOriginalHoleFamily.lean`,
`BufferedShellRepresentatives.lean`, `ActualPerforatedCompactExtension.lean`
in codex/research/git_codex/actual_perforated_compact_extension/ at 866bb0fb;
and the named TubeAssembly local-finiteness theorem only. Follow a directly
needed import/API when the compiler requires it, not a whole-project census.
The original finite producer preserves real charts, original D/full hOld and
same normalized hole family. This goal feeds the cross-batch exhaustion stage
of the Lashof noncompact construction; remaining recursive-stage construction,
full-cover bookkeeping and final smoothing are not assumed discharged here.

## Build and handoff

The specification was typechecked with official Lean 4.35, exit 0, zero warnings.
It is ONLY a proposition specification; prove it rather than assume it. Copy its
three definitions faithfully into the owned source if useful. Existing dependency
objects are read-only; write only your own scope/objects/evidence. Build with:

    python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-cross-batch-holes/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-059-cross-batch-holes/CrossBatchHoles.lean CrossBatchHoles

Print terminal axioms, use only standard three, no sorry/admit/custom axiom.
Commit proof+small compiler evidence, then a handoff recording the real proof SHA,
finished checkpoints and exact residual. No repeated full-library build/hash or
ordinary independent-review gate before the next checkpoint. Keep bounded exact
errors and attempted repair when genuinely stuck; root checks every five minutes.
Do not alter the UI account/security settings or install/restart anything.
