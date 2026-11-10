# LEAD-CX-OB-COMPLETION — proof report

**DONE: the exact frozen generic completion target is proved.**

```lean
Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds :
  Poincare4D.IdealHandleModel.singleFlatCellCompletionTarget
```

There are no added target hypotheses or new axioms. The source and target metric
spaces may be noncompact. This discharges only this obligation of the ideal
Theorem 8.1 reduction. Theorem 8.1 and the original four-dimensional topological
Poincare theorem remain INCOMPLETE. Independent semantic review is still for the
lead; this packet reports author compilation and an executable declaration audit.

## Proof and reusable lemmas

1. `CompletionEndControl` identifies the punctured target with the complement of
   the deleted value. It extends a punctured homeomorphism by that value on C,
   proves the exact exceptional fibre, singleton other fibres and surjectivity,
   and proves both radial bounds and continuity.
2. `CompletionProper` chooses the punctured error below both η(x)/2 and
   dist(q(x), y₀)/2. The extension F satisfies
   dist(F(x), y₀) ≤ 2 dist(q(x), y₀) and the converse bound
   dist(q(x), y₀) ≤ 2 dist(F(x), y₀). For a closed set S, the converse bound
   and closedness of q show that any new limiting value y₀ of F(S) is already
   in F(S). Away from y₀ the punctured homeomorphism gives closedness. Thus F
   is closed; its fibres are compact, hence it is proper and quotient. This
   direct closed-map argument controls escape without any compactness assumption
   on the whole source or target. F agrees with q on A and uses less than half
   the final error budget.
3. `CompletionCompactChart` restricts a star-like chart to a compact neighborhood
   K lying inside its original source, with C contained in interior K. The supplied
   `CompactInjectiveChart.exists_chart_of_injOn_compact` builds the restricted
   chart on the compact subtype. Its domain uses interior K, so no Euclidean
   chart at the boundary of the compact piece is assumed.
4. `CompletionLocalShrinking.majorant_of_single_flatFourCell` chooses K inside
   the star-like chart source intersected with A-complement. All nontrivial
   fibres lie in C, so K is saturated and supports the decomposition. The compact
   relative star-like shrinking theorem applies to K → F(K), relative to A and
   the complement of interior K. `MajorantLocalization.majorant_of_supported_core`
   then glues to F outside K, fixes the frontier, and supplies arbitrary positive
   continuous source-majorant approximation. It uses a minimum only on compact K.
5. `SingleFlatCellCompletion` applies the preceding result to the controlled
   extension F. The triangle inequality combines the two strict half-budget
   errors, and the two agreement equations give the exact relative equation on A.

The compact single-flat-cell theorem is not applied directly to the original q:
q may have many nontrivial fibres outside C. It is the controlled extension F
that has exactly one possibly nontrivial fibre. No manifold hypothesis, uniform
continuity on a noncompact space, or desired quotient recognition is inserted.
The frozen statement, definitions and other authors' sources were unchanged.

## Compilation and audit

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
All official builds used the supplied unchanged `python3 environment/build.py`
runner, under 240 s / 8 GiB / 8M-heartbeat caps, in the following order.

| Module | Official receipt | Exit | Failed official | Failed probes |
|---|---|---:|---:|---:|
| `CompletionEndControl` | [CompletionEndControl-001.json](build/CompletionEndControl-001.json) | 0 | 0 | 2 |
| `CompletionProper` | [CompletionProper-001.json](build/CompletionProper-001.json) | 0 | 0 | 0 |
| `CompletionCompactChart` | [CompletionCompactChart-001.json](build/CompletionCompactChart-001.json) | 0 | 0 | 1 |
| `CompletionLocalShrinking` | [CompletionLocalShrinking-001.json](build/CompletionLocalShrinking-001.json) | 0 | 0 | 1 |
| `SingleFlatCellCompletion` | [SingleFlatCellCompletion-001.json](build/SingleFlatCellCompletion-001.json) | 0 | 0 | 0 |
| `AuditSingleFlatCellCompletion` | [AuditSingleFlatCellCompletion-001.json](build/AuditSingleFlatCellCompletion-001.json) | 0 | 0 | 0 |

`AuditSingleFlatCellCompletion` throws unless the endpoint is a theorem whose
stored type is syntactically `mkConst` of the frozen target. It checks the target
is a Prop definition originating in module `IdealHandleTargets`, and enumerates
all 27 constants of all five mathematical modules, including generated constants.
It rejects owned axioms, unsafe/partial/implementedBy declarations, and every
transitive axiom except `propext`, `Classical.choice`, `Quot.sound`. It also checks
that the endpoint actually consumes both controlled completion and local shrinking.
The official output contains both PASS markers and prints exactly the three
standard axioms for the endpoint. A final import probe verifies the audit module
itself introduces zero declarations, covering all six delivered source modules.

The mandatory first import probe passed (exit 0). Four development probes failed:
two in CompletionEndControl (set/coercion/decidability setup, then a rewrite and
an API spelling), one in CompletionCompactChart (record-layout syntax), one in
CompletionLocalShrinking (unfolding a local set). Every corrected probe passed.
No official build failed, no watchdog killed a process, and no strike threshold
was reached. Remaining warnings are style/unused-section-variable lints only.
Probe archives are development evidence; official evidence is in `build/`.

`VALIDATION.json` checks every official receipt's source snapshot, current source,
object, log and environment hashes, official sequential order, caps and all
read-only input hashes. `PROVENANCE.json` binds the frozen source and the
first-resolved supplied import objects. `HANDOFF.md` and `MANIFEST.sha256` provide
the file inventory and digests. No supplier rebuild or independent whole-library
rebuild is claimed.

## Boundaries

All writes stayed inside `lead_handle_cell_completion`. No Git mutations,
installation, configuration edits, sub-agents, session control or external
messages were used. The original theorem remains INCOMPLETE.
