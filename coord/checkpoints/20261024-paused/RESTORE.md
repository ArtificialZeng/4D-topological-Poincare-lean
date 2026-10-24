# Local checkpoint recovery — explicit human resume only

This checkpoint preserves Git history and nonignored worktree changes, not a complete computer or ready-to-run clean-machine Lean distribution. Nothing was pushed. Original worktrees and all ignored files/caches remain in place.

## Contents

- `freedman4d-all-refs.bundle`: all repository refs, plus retention refs for each registered worktree HEAD (including detached historical workers), and the final checkpoint tag.
- `worktrees.json`: original paths, branches, HEADs, retention refs, tracked status and per-worktree patch hashes. The integration row was observed before the final documentation commit; use `checkpoint/freedman4d-paused-20261024` for the final frozen documentation and authority.
- `wip-manifest.json`: exact nonignored untracked/changed file snapshots, symlink targets, deletions, and explicit exclusions/errors.
- `wip-blobs/<sha256>`: deduplicated full file bytes for the WIP manifest. Paths are mapped in the manifest; this is not a list-only backup.
- `worktree-patches/`: binary/full-index patches for staged changes, unstaged changes and their combined HEAD diff. Empty patches are intentional.
- `snapshot_wip.py` and `snapshot-wip.log`: the snapshot procedure and observation output.
- `final-receipt-binding-check.json`: the last Codex/Claude source/log/environment/object binding checks; not a new semantic peer review.
- `pre-pause/`: prior STATUS, scheduler state, launchd configuration and pause/unload logs.
- `BACKUP_RECEIPT.json`: final tag SHA, bundle SHA256/size/verification and WIP counts.

## Safety and scope

Do not reset/clean any existing worktree. First compare current state with this checkpoint; later work may exist. Credentials, build/dependency caches, ignored files, oversized non-source files and nested reference repositories are excluded as listed. Such local originals were not deleted. `.git/proof-orchestrator` historical runtime logs remain locally and are not all copied into this backup. Git-config/remotes/authentication and Lean/Mathlib installations are not packaged.

The tracked proof sources/receipts are in Git. Dependency/source paths inside build environments are absolute and must be re-established or deliberately translated on another machine. The Lean executable was 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib HEAD `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Recovery in a new location, if needed

1. Verify SHA256 and run `git bundle verify` from a repository. Do not overwrite the only bundle.
2. Inspect `git bundle list-heads freedman4d-all-refs.bundle`. Clone/fetch into a deliberately chosen empty recovery repository; retain the `refs/checkpoints/20261024-paused/*` refs as well as branches/tags. This is a recovery operation, not permission to create concurrent writers in the original project.
3. Recreate each required worktree at the HEAD in `worktrees.json`, with a unique branch. Keep the original checkout intact.
4. In the recreated worktree apply `<id>-index.patch` with `git apply --index`, then `<id>-worktree.patch` with `git apply`. Alternatively use `<id>-head.patch` for the combined working diff; do not apply both routes.
5. For untracked manifest entries, copy bytes from `wip-blobs/<sha256>` into the corresponding relative paths in the recreated worktree, checking hash/mode. Recreate recorded symlinks only after checking the target. Do not overwrite a differing existing file. Changed full-byte entries serve as additional recovery evidence; patches preserve staging/deletion semantics.
6. Check every manifest exclusion. Restore any needed excluded local originals separately; no claim of complete cache/credential portability is made.
7. Read the frozen project Markdown before any proof work. Old task `READY`/`ACTIVE` fields are historical; the project remains PAUSED until the human explicitly resumes it.

## Scheduler status

App automation `deepseek` is PAUSED. `local.freedman4d.proof-orchestrator` is launchctl-disabled and booted out; its plist is retained. The existing scheduler state is `enabled=false`, `jobs={}` and a durable `pause-request` exists. Do not bootstrap/enable it just to inspect the checkpoint. Do not remove provider limits, reset run accounting, or change accounts/security settings.
