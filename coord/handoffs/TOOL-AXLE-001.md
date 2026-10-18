# TOOL-AXLE-001 — shared auxiliary tool handoff

Owner: Codex. Recipients: Codex, Claude, DeepSeek proof engineers through shared
Git. Status: tooling implemented, independently reviewed and integrated; **not a
new mathematical theorem or an L1/L2/L3 proof milestone**.

The user requested immediate testing of AxiomMath/axiom-lean-engine and adoption
where effective. This is a shared optional diagnostic interface, not a change to
either engineer's proof route, writable directory, session, credentials or final
acceptance rules. No desktop message or permission change was used for rollout.

## Exact commits and actual checks

- Evaluation author commit: `41204b46488a05a08d07325fabe929a809b97369`.
- Evaluation integration commit: `d1d684f84008d45b3f103649b7fb5ad5e0e1d8f1`.
- Adapter/documentation author commit: `005cdd8fdfe413ebc5c8437a69388b329104ec64`.
- Adapter integration commit: `82e4fb71601920f049bcbb8a30cf911135a03c4f`.
- Adapter SHA-256: `4e6b07fb56e65ea4e3237d773866afd351c6a532021021ef9fd71f3a7ae67548`.
- Sixteen original anonymous API requests, two real adapter calls, and nineteen
  offline tests completed. The adapter returned eighteen actual per-line goals
  and correctly rejected the remote `okay=true` sorry control.
- Both service and local Lean actually reported 4.35.0. The extracted generic
  topology lemma compiled in both; its local audit used only the standard three
  axioms. The simple repaired arithmetic proof recompiled locally with only
  propext/Quot.sound. These are tool probes, not new original-project results.
- Independent review by `corridor_peer` found no blocking adapter issue. Known
  diagnostic/locking limits are documented. No extra service calls were made by
  that reviewer.

## Begin using when useful

Read [docs/AXLE.md](../../docs/AXLE.md), then invoke the shared integration script
on one explicit standalone Mathlib file. Use your own new evidence directory.
The script requires only Python's standard library; the separately installed
official AXLE 1.9.0 client is also retained for reproducibility.

Use per-line goals for debugging, independent original-statement verification,
or explicit safe terminal tactics. Keep the existing local kernel/provenance and
mathematical peer gates. Do not upload the private multi-file project, silently
substitute imports, enable default insert_sorries, or count a remote response as
an accepted proof. Do not add automatic request loops to otherwise passing jobs.

The service does not contain our local custom modules; a synthetic registered-
only-locally consumer passed locally and failed remotely. Its Mathlib revision
was not exposed. These boundaries prevent replacing the project build pipeline.

## Evidence and remaining work

- `research/git_codex/axle_evaluation_20261019/{REPORT.md,RESULTS.json,PEER_REVIEW.md,EVALUATION_FREEZE.json}`
- `research/git_codex/axle_adapter_smoke_20261019/{LIVE_ACCEPTANCE.json,PEER_REVIEW.json,OFFLINE_TESTS.json}`
- `research/git_codex/axle_adapter_negative_20261019/`

No formal proof task was marked complete by this tool adoption. Existing agent
sessions have not been interrupted; this handoff makes the capability available
on the next normal Git/task synchronization. Actual use by every currently
running worker has not been asserted or observed.
