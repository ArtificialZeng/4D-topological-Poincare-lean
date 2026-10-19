# Restore this checkpoint

1. Clone the private repository using your existing authorized GitHub identity:

   `git clone git@github.com:ArtificialZeng/4D-topological-Poincar-lean.git`

2. Read `checkpoint/MANIFEST.json`. The root is the integration working-tree snapshot. Each listed remote `checkpoint/<UTC>/worktrees/<label>` branch contains a complete individual working-tree source snapshot with its original file layout. Use a new checkout/worktree when inspecting a source branch; preserve your existing files.
3. `checkpoint/worktrees/<label>/` contains differences from the integration snapshot, `SNAPSHOT.json` records the original branch/HEAD and source provenance, and `SOURCE_INDEX.json` records captured current byte hashes. Historical original refs are preserved under `checkpoint-history/<UTC>/...`.
4. Use official Lean 4.35.0 (compiler commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and the pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The preserved project pins and per-module build scripts take precedence if a historical experiment used another toolchain.
5. Download/rebuild the pinned compiler/dependencies and caches separately. Existing scripts contain local absolute paths; adapt those paths on another machine. Preserved source/evidence and dependency pins do not imply a turnkey clean build of every historical experiment.
6. Drafts, failed attempts and conditional theorems are intentionally preserved. A `sorry` in a historical draft is not an accepted theorem. Keep acceptance separate from archival preservation. The complete original Freedman theorem remains unfinished.

No private credentials, .git internals, package/build caches or installed toolchain binaries are copied into the new source payload. Nested reference Lean/config/license sources are included with provenance; unchanged dependency package caches are omitted.
