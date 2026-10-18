# Snapshot backend software handoff

Only these implementation files changed in the Codex worktree:

- `tools/proof_orchestrator/validation.py` (v2 opt-in backend and separate-index probe)
- `tools/proof_orchestrator/core.py` (only `_kernel_binding` schema recognition)
- new `tests/test_snapshot_backend.py`

No Lean source, existing test, live integration configuration, state, ref,
retained worktree, old acceptance, launch service, credential, or permission
setting was changed. Git writes during testing were confined to disposable
fixture repositories. The patch itself performs Git object/index plumbing only
when a future trusted caller invokes it; it was not activated against live
integration.

Use the exact source hashes in `SOURCE_FREEZE.json`, then the final test hashes
and outcomes in `verification.json`. `DESIGN.md` specifies the required trusted
configuration and boundaries. `validation.py.patch` and `core.py.patch` compare
the final implementation to the byte-identical integration baseline; baseline
copies and prior attempt evidence are retained.

Root and the independent reviewer must inspect and approve before deployment.
Do not infer native mathematical VERIFIED/MERGED state from this software
handoff. Native acceptance still needs the exact opposite-engineer semantic
review plus candidate and assembled-union kernel receipts and the existing
fast-forward guards. This patch does not migrate manual L1 receipts.

A real-Git status refresh bug was found and fixed before final release. See
`before-index-fix/` and `index-status-probe.log`; the final v2 status operation
uses no optional locks and fingerprints the real index before cleanliness is
queried. The worktree/v1 branch retains its previous behavior.
