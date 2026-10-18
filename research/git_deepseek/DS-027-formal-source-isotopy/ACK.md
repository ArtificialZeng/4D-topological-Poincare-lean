# DS-027 ACK

Task: `coord/dispatch/deepseek-formal-isotopy/` (integration `47538cb9`, status `da4142b1`),
root-approved.  Obligation: construct the actual
`FormalRepresentative (E := E) (P × unitInterval) M Q X` by pulling the real formal representative
back along the supported DS026 ambient isotopy (moving **both** physical tangent coordinates), prove
the exact inverse-image source, the pointwise map formula, all `BundleMapRepresentative` fields,
time-zero recovery, and the uniform relative agreement near the whole fixed attaching trace, then
instantiate on the same original DS026 cell.

Owner: existing DeepSeek Desktop.  Worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch
`agent/deepseek`.  Write scope: `research/git_deepseek/DS-027-formal-source-isotopy/` plus the
task-specific handoff and this ACK, and the explicitly authorized DS026 packaging correction
(done: commit `afdaaf49`, `Contract.lean` now imports the committed `TopCellShellIsotopySpec`;
envelope re-pinned at `c19f744c`).

Reuse only: DS026 at `fedd5d67` / `afdaaf49`; Codex's formal-spatial germs and natural differential
(`b185fdd8`).  No reproof of DS025/026 or of the Codex `d`/SSet laws; no new geometric premise; the
key simplification is that the support lies in `C` and preserves `C` at every time, so the original
`F.domain` is the common domain and no separate common neighbourhood is constructed.

No S2, B, DET or Poincaré claim follows.
