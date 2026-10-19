# DS-016 handoff — Push-off conjugation

**Task:** DS-016-PUSHOFF-CONJUGATION
**Owner:** DeepSeek proof engineer <deepseek@local.invalid>
**Worktree:** `/Users/zeng/Lean4D-worktrees/deepseek-4`
**Branch:** `agent/deepseek-4`
**Actual prior SHA at handoff:** `2ebaf6c8f9992029c6e37ede2749bb1bc3d594db`
**Status:** `AUTHOR_KERNEL_PASS_PENDING_PEER` (author evidence only; not peer
accepted, not root integrated, not MERGED).
**Full theorem:** Freedman topological Poincaré remains incomplete; this is
relevant partial work.

## Delivered source

`PushOffConjugation.lean`, namespace `PushOffConjugation`.
SHA-256 `25c5cd3f811d5153535e83f6b9396efde073a07ed1bf2c35b40bee82b081dc32`
(262 lines, unchanged through the final clean compile).

Actual `ContinuousMap`:
`conjugate G F (t, x) = G.symm (F (t, G x))`.

Proved: `conjugate_apply`, `conjugate_zero`, `conjugate_starts_at_id`,
`conjugate_isOpenEmbedding_slice`, `conjugate_bijective_slice`,
`range_conjugate_one`, `conjugate_avoids_original`,
`conjugate_companion_avoids_original`, and the nonempty nonidentity translation
calibration `calibration_translation`.

## Verification actually run

Exact compile command (from scope root, empty target prefix):

```
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean \
  -DautoImplicit=false -DmaxHeartbeats=20000000 \
  -o dev/run001/compile/objects/PushOffConjugation.olean PushOffConjugation.lean
```

Exit 0, zero errors, zero warnings. Toolchain SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
Frozen bank `fresh_gate_02/objects` only; parent `FINAL_FREEZE.json` SHA-256
`f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b`.

All-owned strict audit: exit 0, 27 stored / 27 indexed declarations, coverage
`27/27`; no private/unsafe/partial/axiom/implemented_by declarations; axiom
closures within `{propext, Classical.choice, Quot.sound}`. No `sorry`, `admit`,
custom axiom, hidden premise, or disabled linter.

Logs: `dev/run001/compile/compile.log`,
`dev/run001/all-owned/logs/all-owned.log`, `dev/run001/signatures.log`;
summary `dev/run001/verification.json`, `FINAL_FREEZE.json`,
`EVIDENCE_SHA256.tsv`, `REPORT.md`.

## Commit status (honest)

The explicit-path source/evidence commit was attempted in this worktree as
DeepSeek proof engineer, but the DSH file sandbox denied Git's metadata write:

```
fatal: Unable to create '.../.git/worktrees/deepseek-4/index.lock':
Operation not permitted
```

No commit was created; `git rev-parse HEAD` remains
`2ebaf6c8f9992029c6e37ede2749bb1bc3d594db`, and the whole scope directory is
untracked. This is a DEV/author handoff, not acceptance. Root must perform the
administrative explicit-path commit/intake. No files outside
`research/git_deepseek/DS-016-pushoff-conjugation/` were written.

## Root intake pointers

* Source: `research/git_deepseek/DS-016-pushoff-conjugation/PushOffConjugation.lean`
* Evidence: `FINAL_FREEZE.json`, `EVIDENCE_SHA256.tsv`, `dev/run001/`.
* `G` and `F` are explicit inputs supplied by the root geometric consumer; no
  separate whole-hole producer was authored.
