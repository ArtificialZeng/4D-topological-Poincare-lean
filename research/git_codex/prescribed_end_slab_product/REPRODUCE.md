# Evidence and bounded replay

From the existing codex-2 worktree, verify the sealed delivery read-only:

```sh
python3 research/git_codex/prescribed_end_slab_product/environment/verify_delivery.py
```

The verifier recomputes every selected source/snapshot/log/environment/object
digest, all failed source/log digests, the frozen Target and checkpoint bindings,
the predecessor's unchanged sources/objects, actual supplier receipts, resolved
API objects, and all-owned gate counts and markers. It accepts an identical
existing seal and refuses a different overwrite.

For a fresh compilation replay, preserve this sealed packet and use a separate
copy of this scope. Set the copied `environment/environment.json` scope/cwd/
objects/source_dir to that copy and prepend its objects directory to LEAN_PATH.
Leave the fixed dependency search path and official compiler unchanged. Run
the copied wrapper in this dependency order:

```sh
python3 environment/build.py PrescribedEndSlabTarget
python3 environment/build.py PrescribedEndNeighborhood
python3 environment/build.py PrescribedFieldPatch
python3 environment/build.py PrescribedSlabFlow
python3 environment/build.py PrescribedSlabFinal
python3 environment/build.py PrescribedSlabConsumer
python3 environment/build.py AuditPrescribedEndSlab
```

Each command uses official Lean 4.35.0, 8,000,000 heartbeats, a 240-second
timeout and 5 GiB RSS bound. It streams a full numbered log, snapshots the
exact attempted source and environment, records actual exit/RSS and hashes,
and refuses an unchanged retry after a watchdog kill. The replay receipts
belong to the replay; this packet's immutable seals remain the original evidence.
No dependency producer needs recompilation, and no Git operation is needed.
