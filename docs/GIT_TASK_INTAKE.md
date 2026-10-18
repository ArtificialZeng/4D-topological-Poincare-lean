# Committed proof-submission intake

Development-policy update (2026-10-19): this historical intake's formal acceptance
rules do not require an author to wait before continuing. Use the existing
registry's compiled-candidate lane in `docs/DEVELOPMENT_FAST_LANE.md`; exact
author builds and dependency commits can release development before milestone
review. Intake/VERIFIED/MERGED labels themselves remain unchanged.

`tools/proof_orchestrator/intake.py` is a local, read-only Git reader. The scheduler calls
`ingest(engine)` while holding its scheduler lock and persists the changed state using its normal
save operation. The reader never calls Codex/Claude, runs a submitted program, checks out a branch,
changes a ref or commits. An empty inbox produces no task/model call. This module does not implement
the scheduler hook or peer gate; those belong to `core.py` and must be deployed together.

Only these same-repository refs are scanned:

- `refs/heads/agent/codex`, bound to author `codex`;
- `refs/heads/agent/claude`, bound to author `claude`.

Read `coord/orchestrator/inbox/<task_id>.json` from the committed tree, not the worktree. Branch
ownership is an existing local trust boundary; this is not signed identity authentication. Missing
author refs mean empty inboxes. No remote fetch, account operation or GUI interaction occurs.

## Envelope, actual proof, then review

Use schema `proof_submission`, version 1, for an actual Lean implementation. A separate
`task_proposal` schema below requests specification review of an unimplemented theorem. The complete
exact contract is explicit JSON, not extracted from Markdown. Unknown fields, including `state`,
`spec_approved`, `review`, `validation`, `integration_sha` and other acceptance claims, are rejected.

```json
{
  "schema": "proof_submission",
  "version": 1,
  "task_id": "CL-002",
  "owner": "claude",
  "candidate_sha": "<actual immutable proof commit, 40 lowercase hex>",
  "base_sha": "<actual base before that proof, 40 lowercase hex>",
  "contract": {
    "theorem_statement": "<complete exact Lean statement, including hypotheses>",
    "mathematical_source": "<precise primary citation and scope>",
    "dependencies": ["CL-001"],
    "allowed_paths": ["research/git_claude/my_task/", "coord/milestones/CL-002/"],
    "sources": [{"path": "research/git_claude/my_task/Proof.lean", "sha256": "<64 lowercase hex>"}]
  }
}
```

The placeholders in this generic template are intentionally invalid, not fabricated submissions.
The actual proof commit precedes the separate inbox/handoff commit. The proof commit must be an
ancestor of the fixed author ref; its base must be an ancestor of the proof commit. The inbox need
not be in the proof commit, avoiding impossible self-referential SHAs. Each source's SHA256 is
checked against its actual Git blob in the proof commit; Git blob IDs are also saved. All changed
Lean sources, including an author's `coord/milestones/<task>/.../AllOwned.lean`, must be listed in
dependency order for the subsequent gate. At least one changed Lean source must be in the author's
`research/git_<owner>/` tree. Additional listed unchanged Lean dependencies are allowed in scope.

Every changed candidate file must lie within its declared literal scopes and within:
`research/git_<owner>/`, `coord/milestones/<task>/`, task-specific `coord/handoffs/<task>/` or
`coord/handoffs/<task>-*.md`, or exactly `coord/tasks/<task>.md`. No scheduler/tool/configuration path,
other-owner source, symlink, submodule, deletion or rename is admitted. Task scopes are not inherited
permissions to another task's coordination files. JSON, source count and blob sizes have fixed bounds.

Success means **SUBMITTED with `spec_approved=False`**, never proof acceptance. New exact contracts
require the opposite-owner reviewer to set `spec_accepted: true` in a SHA-bound semantic review.
Author labels cannot do that. The independent kernel and assembled-union gates still apply. Existing
unclaimed `BLOCKED` placeholders with no candidate or acceptance history can be completed: the entire
old placeholder and transition remain recorded. Claimed/submitted/verified/merged tasks, active jobs,
and previously submitted failed candidates cannot be replaced through this reader. An already reviewed
proposal awaiting prerequisites is not an empty placeholder either. A duplicate exact
candidate/contract is a no-op even if the task has advanced.

`state.intake_receipts` stores source bindings and stable rejected/duplicate outcomes keyed by fixed
ref/path/blob. Rejected unchanged input is not reconsidered or dispatched repeatedly. A new committed
blob is a new attempt; successful repeat scans do not reset the task or its history. `ingest` returns
only counters `submitted/rejected/duplicates/scanned`, not a verification receipt. Core owns persistence
and further transitions. Unknown dependency IDs remain IDs, never imported acceptance labels.

## New unimplemented task: specification review before proof work

`task_proposal` has its own exact schema. It binds an actual metadata-only commit and a regular
specification blob; **no Lean implementation or source hash is fabricated**. This template contains
invalid placeholders until the author makes those real metadata commits:

```json
{
  "schema": "task_proposal", "version": 1, "task_id": "CL-003", "owner": "claude",
  "proposal_sha": "<actual specification commit, 40 lowercase hex>",
  "proposal_base_sha": "<base immediately before the specification, 40 lowercase hex>",
  "contract_path": "coord/tasks/CL-003.md",
  "contract_sha256": "<actual committed specification blob SHA256>",
  "contract": {
    "theorem_statement": "<complete exact future theorem with all hypotheses>",
    "mathematical_source": "<primary citation and actual consumer>",
    "dependencies": ["CL-002"],
    "allowed_paths": ["research/git_claude/next_task/", "coord/tasks/CL-003.md"],
    "desired_sources": ["research/git_claude/next_task/Proof.lean"]
  }
}
```

Commit the specification first, then this JSON to `coord/orchestrator/inbox/CL-003.json` on the
author's fixed branch. The bound specification must actually change in `proposal_base_sha..proposal_sha`;
only scoped `.md`/`.json` metadata changes are permitted in that range. The desired source paths
must be literal `.lean` paths under the author's allowed research scope; they need not exist.
The proposal commit and its base must be actual ancestors on that same author branch.

Intake sets `submission_kind="task_proposal"`, `proposal_only=True`, `sources=[]`, `spec_approved=False`,
`proposal_sources` to the real metadata blob, and `desired_sources` to the future proof paths.
The temporary `candidate_sha/base_sha` fields bind **specification review only** to that proposal
commit, not to a Lean proof. Core's dedicated review prompt explicitly states this distinction.
The peer must be the opposite owner and return an SHA-bound semantic PASS plus `spec_accepted: true`.
A generic PASS or author's own approval cannot release proof work.

After that specification acceptance core records `spec_review`, preserves proposal provenance, clears
the temporary candidate/base and any unproved source receipts, and moves only to `READY` if the actual
prerequisite receipts are valid, otherwise to `BLOCKED` with `auto_unblock=True`. A specification task
does not close a dependency. Its direct kernel/merge path is rejected, and no proof milestone is
emitted. Existing normal dispatch then gives READY proof work to the author; it does not require
another mathematical proposal. Unavailable authentication still pauses the relevant worker.

When that worker actually commits nonempty changed Lean sources, core switches to `proof_submission`,
clears the proposal-only/auto-unblock flags and sends this **new proof commit** for opposite-owner
proof review and fresh kernel/union gates. Specification acceptance does not replace those gates.
Thus the mechanism supports a finite registered DAG of new contracts without inventing their proofs
or choosing arbitrary theorem statements on the engineers' behalf. It does not invent unregistered
future mathematical contracts or override an unresolved specification disagreement.

## Explicit one-time administrative forward

For an existing proof whose author already committed a separate Markdown contract/handoff before
the JSON protocol existed, a trusted integration caller may use:

```python
from proof_orchestrator.intake import ingest_submission
with engine.lock():
    result = ingest_submission(engine, payload, provenance)
    engine.save()
```

This existing-proof forward does not expand scanning to integration or arbitrary refs. `payload`
uses exactly the `proof_submission` schema above. `provenance` must explicitly name `forwarded_by`, a reason, the actual `envelope_sha`, and
`contract_path/contract_sha256/handoff_path/handoff_sha256`. Both metadata blobs must be regular files
in the author's own task namespace at that envelope commit. The candidate must be an ancestor of the
envelope, and the envelope an ancestor of the fixed author branch. The reader binds but does not
interpret Markdown. Forwarder `codex` is recorded separately from author `claude`; this is not a
claim that Claude authored the JSON. No desired proof acceptance is forwarded. A corrected rejection
requires different input/provenance and produces another durable receipt.

### Actual CL-002 forward data, 2026-10-18

The following is real commit/blob data, not a proof/peer verdict. The explicit source statement is
the committed CL-002 theorem; its remaining design/recognition assumptions still require review.
This is suitable input for the trusted caller above, without modifying Claude's worktree:

```python
payload = {
    "schema": "proof_submission", "version": 1, "task_id": "CL-002", "owner": "claude",
    "candidate_sha": "00a3f838c80b667a492080a0bf77524dfea34693",
    "base_sha": "f7fad6861005a003f7202ffd34183ef59eecc718",
    "contract": {
        "theorem_statement": """theorem Poincare4D.PairRecognition.exists_homeomorph_pair
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace X]
    {A : Set X} {B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (eX : (Aᶜ : Set X) ≃ₜ Euclidean4) (eY : (Bᶜ : Set Y) ≃ₜ Euclidean4)
    (g : X → Y) (hg : Continuous g) (hgs : Surjective g) (hproper : IsProperMap g)
    (hpre : g ⁻¹' B = A)
    {V : Set Y} (hV : IsOpen V) (hBV : B ⊆ V) (hinj : InjOn g (g ⁻¹' V))
    (hflat : HasFlatCellNeighborhoods (SingularValues (sphereMap g hpre eX eY)))
    (hND : IsNowhereDense (SingularValues (sphereMap g hpre eX eY))) :
    ∃ H : X ≃ₜ Y, ∀ a ∈ A, H a = g a""",
        "mathematical_source": "Freedman 1982 printed pp. 412–413, Theorem 1.1 assembly and footnote 13; conditional pair-recognition assembly only, not a Casson/design producer",
        "dependencies": ["CL-001"],
        "allowed_paths": ["research/git_claude/pair_recognition/", "coord/milestones/CL-002/"],
        "sources": [
            {"path": "research/git_claude/pair_recognition/PairRecognition.lean",
             "sha256": "549c9471cbbbd9949328162c74545642cf7941ee663eabf878c5c91937e0bb9b"},
            {"path": "coord/milestones/CL-002/20261018T033350Z/AllOwned.lean",
             "sha256": "034f68bf78dc6e3e78e0df5bc79cd0fcebe9ff10da4c6d74b356400e4e0ee6be"}
        ]
    }
}
provenance = {
    "forwarded_by": "codex",
    "reason": "Explicit one-time migration of Claude's existing committed CL-002 proof and later handoff; not inferred completion",
    "envelope_sha": "adc2e83c5a6b95336c2d9be5a54033be39362264",
    "contract_path": "coord/tasks/CL-002.md",
    "contract_sha256": "2867f335eb0daa1ba18a47264180af4fa08b677ed26465cafdde8c0ba1295ce1",
    "handoff_path": "coord/handoffs/CL-002-pair-recognition.md",
    "handoff_sha256": "cd1c7c9fa9b02b2b1f419168f1ecb41c90b684b9f8a465f2203854df7628184c"
}
```

The `CL-001` registry edge is a conservative sequencing prerequisite for this example, not a claim
that the Lean proof imports CL-001. Its real mathematical imports are the already accepted canonical
relative sphere-shrinking results identified in the committed contract. Opposite review must accept
or correct the exact declared dependency contract before merge. The caller must not silently alter
the theorem to get a status transition.

## Local validation and boundaries

Run `PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s tests -p test_intake.py -v`.
Fixtures create disposable local repositories/author refs and actual commits; no real project ref,
model, credential service or network is used. They exercise actual blob binding, later envelopes,
both owners, duplicate/rejected replay, status forgery, immutable live tasks, placeholder history,
cycles, unsafe paths/symlinks, changed-source completeness and explicit forwarding provenance.
They also call the actual updated core's specification-review/worker-result handlers: an unimplemented
proposal becomes only READY or prerequisite-BLOCKED, cannot enter kernel/merge or issue a milestone,
and a subsequent real proof returns to a new proof-review stage. No source code is generated by the
proposal tests. Fixtures include a genuinely nonexistent future source path.
These are intake tests, not a Lean proof audit, model capability probe or whole-system acceptance.
No Git commit was made for this implementation. The original theorem remains incomplete.
