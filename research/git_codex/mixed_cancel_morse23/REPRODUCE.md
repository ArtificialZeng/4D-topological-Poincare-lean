# Evidence verification and bounded replay

Verify the sealed packet from the existing codex-2 worktree:

```sh
python3 research/git_codex/mixed_cancel_morse23/environment/verify_delivery.py
```

This checks all selected source/snapshot/log/environment/wrapper/object hashes,
all attempted source/log snapshots, the Target's prior freeze, three checkpoints,
all-owned counts/markers, nine actual source-bound suppliers, read-only inputs
and unchanged predecessor sources/objects. Identical existing seals are accepted;
different overwrites are refused. The status remains explicitly CONDITIONAL.

For compilation replay, preserve this sealed scope and use a separate copy.
Adjust its environment scope/cwd/source_dir/objects and prepend the copied
objects directory to LEAN_PATH; retain the official compiler and dependency
paths. Run in dependency order:

```sh
python3 environment/build.py MixedCancelTarget
python3 environment/build.py MixedCancelLocal
python3 environment/build.py MixedWindowEncoding
python3 environment/build.py MixedCancelAssembly
python3 environment/build.py MixedMorse23Final
python3 environment/build.py MixedMorse23Consumer
python3 environment/build.py AuditMixedCancelMorse23
```

The official 4.35.0 wrapper streams numbered logs, preserves exact attempted
sources/environments, binds all selected hashes, and enforces 8,000,000
heartbeats, 240 seconds and 5 GiB RSS. It refuses unchanged retries after a
watchdog kill. No dependency source needs rebuilding and no Git is needed.
Replayed receipts belong to the replay; preserve the original immutable seals.
