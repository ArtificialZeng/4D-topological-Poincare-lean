# Restore this checkpoint safely

Do not begin proof work without a new explicit human resume. Read README.md and CHECKPOINT.json first. The final tag/ref IDs are recorded there and in BACKUP_RECEIPT.json.

1. Verify SHA256 of the Git bundle and all wip-blobs against BACKUP_RECEIPT.json/wip-manifest.json. `git bundle verify` must succeed in the existing shared repository.
2. Preserve current worktrees. Do not reset, clean, force checkout or overwrite. Inspect refs.txt/worktrees.json and compare each current HEAD and dirty path.
3. Prefer the existing shared Git repository. If recovering on a different machine, restore the bundle into a new recovery directory, then explicitly reconstruct isolated worktrees from their retention refs. Do not alter the preserved originals.
4. Each nonignored WIP manifest file references a content-addressed SHA256 blob, original mode/path/worktree. Reapply only after comparing the current path; preserve differing bytes separately. Deleted records describe old WIP and do not authorize deleting new files. Symlink targets are recorded literally. Index/worktree/head patches are supplemental; do not blindly apply all three.
5. Ignored build artifacts, external nested repositories, toolchains, Mathlib caches and account credentials are not a portable machine image. They remain in original directories. Reinstall dependencies from pinned versions if needed; update absolute environment paths deliberately.
6. Use each proof scope's source-bound build receipt, raw target, report and handoff. Rebuild changed/new consumers first. Original theorem is unproved; source integration is not a fresh whole-project kernel check.
