# Preservation baseline (2026-10-18)

This is a source-preservation baseline, NOT acceptance of all research mathematics.
No project-level Git repository existed. The existing reference and dependency Git
repositories remain in place with their histories and dirty files unchanged.
The original project directory is retained; no reset, clean, forced overwrite or
history deletion was used. No public remote is configured for this new project repo.

- baseline-files.json: selected own sources/documents, their exact digests, and
  source changes safely captured while legacy workers stopped.
- lean-inventory.json: all selected Lean files, line counts, and lexical draft-token
  indicators. Tokens in comments are not evidence of axioms; kernel audits decide.
- existing-repositories.json and *.patch: existing repository HEADs, branches,
  history/worktrees and exact binary diffs for uncommitted dependency changes.
- large-evidence-index.json: 2,846 large historical evidence files retained at their
  original absolute project-relative paths, with SHA256. They are not discarded or
  represented as portable Git blobs. Existing exported checkpoints also stay local.
- git-worktree-survey.md: read-only survey of all 45 existing repository worktree lists.

Build caches, toolchains, transient logs, process transcripts, synced sources, and
nested upstream clones are not tracked. This repository preserves every selected
proof source and reference document; dependency locks and patches preserve the
meaning of the accepted build. Root caches and bulky audit artifacts remain local
read-only inputs; worktree outputs must be isolated. Sources/ was not modified.

The high-confidence credential scan of selected content had no matches. This is a
bounded check, not a guarantee that arbitrary historical files are safe to publish.
Public pushing requires a new explicit human authorization.
