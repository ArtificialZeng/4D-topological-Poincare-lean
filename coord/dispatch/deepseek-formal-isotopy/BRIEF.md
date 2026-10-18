# DS027 — supported source isotopy acting on the actual formal datum

ROOT APPROVED. Owner: existing DeepSeek worktree, `agent/deepseek`.
Read this packet and NEXT-CANDIDATE.md; the latter is the precise mathematical
contract, now approved by root. Its earlier candidate/pending header is historical.
No receipt or author start is inferred until a Git ACK is observed.

## One task, one consumer

Construct the actual `FormalRepresentative (E := E) (P × unitInterval) M Q X`
specified in NEXT-CANDIDATE.md, by moving BOTH physical tangent coordinates
under the supported ambient isotopy. Prove the exact inverse-image source,
pointwise map formula, all BundleMapRepresentative fields, time-zero recovery,
and uniform relative agreement near the whole fixed attaching trace. Then
instantiate on the SAME original DS026 cell and retain its endpoint shell
inclusion. This is the missing formal-datum consumer in
`research/git_codex/comparison_lifting/FiniteHandleConsumer.md §5`.

Reuse DS026 at `fedd5d67` (self-contained import repair of proof `3992e49f`)
and its current handoff/environment at `c025c70d`. Reuse Codex formal-spatial
germs and natural differential integrated at `b185fdd8`. Do not reprove either.
The latest DS026 handoff was received; its independent milestone review does
not block this development task. No full S2, B, DET or Poincare claim follows.

Before starting, one small DS026 packaging correction is explicitly allowed:
Contract.lean still imports `Spec`, although the committed source is named
TopCellShellIsotopySpec.lean. Change only that import to the committed module
name, compile that source and Contract under the committed module names,
and pin the handoff/envelope to the actual resulting commit (not the old
3992 SHA with newer source hashes). The spec is byte-identical to the approved
packet; the scoped review found no mathematical defect. No proof rewrite or
old-library rebuild is needed. This is an explicit exception to the old-source
write restriction below.

## Scope and reading

Write ONLY `research/git_deepseek/DS-027-formal-source-isotopy/`, including
new proof sources and compact build receipts, plus a task-specific handoff
and ACK in your branch. Do not edit other engineers' files, the old DS025/026
sources, task registry, shared instructions, or existing object banks.

Initial reads: this packet, NEXT-CANDIDATE.md, the three named APIs
FormalSpatialGerms/RebaseRepresentative/FormalReparam, DS026's four proof
sources and handoff. Only inspect a specific additional imported definition
when required by a concrete type/compiler issue. No full-project scan,
unsolicited milestone review, repeated progress ledger, or new framework.

The first generic constructor needs no regular family, compactness of P,
fitted formal lift, or assumed domain invariance. Derive domain invariance
from support in C and C preservation. The second physical coordinate is an
arbitrary point of M; fixing only the base point does not prove relative
agreement. Do not claim arbitrary quotient descent under a moving X.

## Build and handoff

`environment.json` pins official Lean 4.35 and the existing formal API object
environment. Its `ds026_environment` names the already rebuilt DS026 bank
needed only for the final original-cell specialization. Use a private output
directory, prepend it to the supplied LEAN_PATH, and compile complete new
sources. Resolve a namespace collision explicitly; never silently use a
different definition with a matching short name.

Run terminal `#print axioms` queries. Accept only propext, Classical.choice,
Quot.sound. Record actual command/environment, source hash, exit status,
diagnostics and commit. A concise receipt is enough; do not rebuild or census
the old library, and do not generate huge repeated loader reports. If proof
fails, record the exact first obstruction and preserved WIP. Stop at this
contract and hand off; do not repeat finished geometry while waiting for
review. Root supplies the next distinct task.

No proof of this new target is claimed by this packet. The API smoke checks
only that the existing named actual types are available in the saved build
environment. All final source/value equations remain author proof obligations.
