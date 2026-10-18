# Opt-in Git-blob snapshot gate (v2)

This patch is software only. It does not accept any mathematical task, publish
any milestone, replace an opposite-engineer semantic review, or activate a new
backend. Root must inspect, test, and deploy it separately.

## Trusted configuration

The default `validation_backend` is `worktree`, retaining the previous v1
worktree gate and assembly probe. The only new value is `git_blob_snapshot`.
It requires `runtime_dir` to be exactly the repository's canonical common-Git
`proof-orchestrator` store, and explicit positive integers:

```
max_retained_gate_snapshots = 32
max_gate_snapshot_bytes = 1073741824
minimum_free_disk_bytes = 3221225472
```

The values above are a proposal, not live configuration. The snapshot backend
uses `blob-snapshots/` under that same store and a nonblocking common budget
lock. All retained new runs count, including failed gates and assembly probes.
Changing a child runtime directory cannot reset that budget. Old retained
worktrees and their receipts remain untouched; the old worktree limit is not
raised or reinterpreted. A v2 receipt discloses their observed count.

The byte accounting checks all new retained regular files before and after
native processes and before PASS. If one process exceeds the remaining budget,
the run fails and its evidence remains, blocking later allocations until a
separate explicit resource decision. This is not an OS quota, filesystem
sandbox, or arbitrary-code containment mechanism.

## Exact input and evidence boundary

Only declared task sources and their tracked environment JSON, plus the exact
tracked `coord/LOCAL_ENVIRONMENT.json`, are copied. The trusted current local
configuration must equal that candidate blob. No checkout/source directory is
used as a fallback. Input rows bind candidate SHA, literal path, Git mode,
existing Git blob ID, size and SHA256. Symlinks, gitlinks, redirected parents,
nonregular files, extra snapshot files and missing declared sources fail closed.
The full manifest is also written as an immutable Git blob; no ref is changed.
Receipts check the manifest against that object and the actual candidate tree.
Unreachable manifest objects must be preserved with receipt evidence; external
Git pruning can invalidate the receipt, which then fails closed.

Every source is actually compiled in declared order to a new object prefix.
Byte-identical same-task audit aliases retain separate compilation and complete
zero-owned audits. Each raw compile log, object, source copy, environment,
manifest, trusted native reader, and raw all-owned output is hashed in v2.
Receipt validation repeats the source/manifest checks and the existing complete
native owner/safety/axiom parser. It requires fresh target objects in the actual
loader and rejects target-object fallback. Existing absolute dependency caches
remain inherited semantic prerequisites, not an L3 rebuild or a new full cache
hash census. Relative dependency paths must exist inside the snapshot and may
not fall back to integration or the author checkout.

## Assembly and acceptance

With the same trusted opt-in, assembly uses a newly allocated `GIT_INDEX_FILE`:
`read-tree HEAD`, cached patch check/apply, `write-tree`, then `commit-tree` with
one parent equal to the observed integration HEAD. It performs no checkout,
reset, branch update, or worktree creation. All patch bytes and the private index
remain after a conflict. The actual integration HEAD, symbolic branch and raw
index bytes/mode must be unchanged. The v2 cleanliness check suppresses optional
Git locks/writes, and its physical index fingerprint is captured before status
can refresh any cached stat information. Existing identical newly-added
`coord/tasks/*.md` handling stays narrow; proof conflicts are not omitted.

The result still requires a distinct assembled-union kernel gate and the old
coordinator review/acceptance/fast-forward guards. A candidate receipt cannot be
relabeled as a union receipt. Core changes only recognize the explicit v2
binding in `_kernel_binding`; registration, review identities, dependencies,
acceptance issuance, dispatch and fast-forward logic are unchanged.
