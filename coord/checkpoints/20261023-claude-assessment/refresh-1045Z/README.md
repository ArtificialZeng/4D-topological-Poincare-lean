# Selected checkpoint refresh

Read integration/docs/CHECKPOINT_DECISION_20261023.md first. CHECKPOINT.json pins
seven actual author packages and their exact Lean source/receipt Git blobs.
GIT_STATE.json preserves the observed HEADs and WIP paths. No WIP is counted as a
proved theorem. This is a local Git-backed checkpoint, not a portable full-library
build archive. No mathematical source was changed by this snapshot. Existing
objects and caches remain in their author scopes. Author gates are not independent
semantic acceptance. Prior refresh snapshots and all histories are preserved.
