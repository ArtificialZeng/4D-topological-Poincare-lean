# HANDOFF — CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE (Claude-Q → root)

- Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`; scope
  `research/git_claude/actual_moved_whole_three_handle/`. Not pushed.
- Commits:
  - ACK `cbf3c1db2`;
  - freeze `85a83d0aa`: Target sha256 `d7974d58…`, Raw `19daa13c…`;
  - **proof `e46436ec3`**;
  - this handoff = the commit that adds this file.

**Status: PROVED exactly as frozen.**
- Theorem: `Poincare4D.ActualMovedWholeThreeHandleProof.movedWholeThreeHandleTarget_holds : movedWholeThreeHandleTarget`.
- Receipts: `MovedWholeThreeHandleProof-002` and `GateMovedWholeThreeHandle-001`, both exit 0 with zero warnings.
- The gate passes std3 on all 71 owned declarations and compiles the literal raw `@exactRaw`.
  `retains_topological_pair_rebase` shows T1 is extended, not weakened.
- The no-N5 closure check passes, and L0 and the T1 theorem are absent from the import closure.
- Details are in `REPORT.md`; retained assumptions and the pre-freeze review are in `FREEZE.md`.

**What the C node receives**, on the SAME original data, for every admissible `ψ`:
- (A) The whole original index-three cell `≃ₜ StandardHandle 3 2` (`OriginalThreeHandleData`). It is literal and
  keeps every incoming parameter, and its whole attaching square agrees with T1's `Q`.
- (B) The actual base square through `C₃`/`L`/`H₂`/`B₃`/`Φ`.
- (C) Given a level isotopy `Ψ` of `ψ`:
  - the local ambient `M` (`= Hc 1 ∘ ψ` on the level);
  - the changed lower identification `Φψ`;
  - the closed union `G` of the whole 2-cell and 3-cell onto `H2 ∪ H3` in the actual `W`, as placed by `Φψ`.

  This is the second piece of the three-piece region `Z` (assessment `ff5b22852` §2.3), together with the first.

**Requests / next.**
1. Root's assembly review at this milestone.
2. Still open for C, not claimed here:
   - the lower block: a closed 5D regular-neighbourhood chart of the attaching configuration, agreeing with `Dtwo`
     on `H2 ∩ slab Base` and with this 3-cell on `H3 ∩ slab Base`;
   - the Whitney/DET production of `Ψ` itself;
   - the `cp3` transfer.
3. Distinctions to carry forward:
   - (A)'s raw chart cell `allCellMap` is not (C)'s `Φ`-realized cell `C₃.homeo (cellCopy ·)`, although both have the
     same model values;
   - there are likewise two actual 2-cells: Dtwo's literal `H₂ (cellCopy ·)` and the `Φ`-placed copy. `G`'s 2-cell
     piece differs from the `Φ`-placed copy only where `H₂ (cellCopy ·)` lies in `M`'s compact carrier;
   - the theorem exports a single `M`, with no isotopy family; `M = Hc 1 ∘ Gψ 1` is proof-internal.

Discipline:
- only this scope was written;
- no push and no account/payment/security change;
- in `SUPPLIER_PINS.json`, the four root collar SOURCES are pinned byte-for-byte against the git blobs at
  `bae141802`; its four oleans are pinned by on-disk sha256 only, since objects are not in git;
- every probe run is archived in `build/probes/` (`PROBE_PROVENANCE.md`);
- a read-only review workflow (3 agents, same model, no builds or writes) was used before the freeze.
