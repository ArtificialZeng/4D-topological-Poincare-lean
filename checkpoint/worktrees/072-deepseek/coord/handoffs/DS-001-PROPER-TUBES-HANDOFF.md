# DS-001-PROPER-TUBES — handoff

Handoff commit (this commit) records the real proof/report commits; the task state moves from
AWAITING_HANDOFF to HANDED_OFF (author side only).

## Commits (verified via `git rev-parse`, never hand-written)

- proof/report HEAD of the subtree `research/git_deepseek/DS-001-proper-tubes/`:
  `0cd0ab91f974ec4a4612b96154d24ac05e3011d9` (records for the disc nonemptiness lemmas);
- last commit of `TubeAssembly.lean`:
  `e4c73edc6e5d73f8f7b6f2a8693d87c19960139f` (disc nonemptiness on the slab instances);
- initial assembly commit recorded in the task file: `1e4f32c17e9d785db15e112127e61f90caba7fe2`;
- current `TubeAssembly.lean` SHA256:
  `bf4c210c641af74ada42eeba7476e88f22234558c39387d37083e159f0614a4f`.

## Status (per deliverable, using the task's vocabulary)

- `REPORT.md`, `TARGET.md`, `GAP.md`, `SOURCE_READS.json`: **SOURCE_AUDIT** (page-level audit of
  Lashof/Aarhus1970 printed pp. 307–309; the six separated conditions; the exact p. 308 producer, the
  half-space push, the tube theorem and the conjugation are stated in `TARGET.md`; the hand-verified
  Euclidean 4-manifold instance is recorded there).
- `TubeAssembly.lean`: **AUTHOR_KERNEL_PASS_PENDING_PEER** — re-audited this handoff at receipt
  `coord/milestones/DS-001-HANDOFF-REAUDIT/20261018T171316Z`: 547 owned declarations, status
  `AUTHOR_KERNEL_PASS_PENDING_PEER`, only `propext, Classical.choice, Quot.sound`.
  Compile command:
  `python3 tools/lean_check.py --environment coord/handoffs/DS-005-public-environment.json research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`.
- **Not** PEER_VERIFIED, **not** MERGED: no independent review and no integration acceptance has been
  performed on these deliverables.

## What is *not* delivered

- The original Freedman four-dimensional topological Poincaré theorem: **unproved**.
- The general tube producer (the whole-range proper-ray → tube chain): **open**; the registry records
  it as unclaimed.
- No equivalence between my producer statements and any other module is claimed; no acceptance of any
  pre-existing Codex module is implied.

## Proof content (what the 547 declarations do)

`LashofTubeAssembly.exists_isOpen_meets_at_most_one` and
`LashofTubeAssembly.exists_simultaneous_isotopy`: from a supplied locally finite pairwise disjoint
family of closed tubes with per-tube push isotopies, one obtains a global isotopy through open
embeddings whose time-one image misses all prescribed discs (the printed p. 309 assembly).  The
disc nonemptiness lemmas on the slab instances provide the nonvacuous Euclidean data.
