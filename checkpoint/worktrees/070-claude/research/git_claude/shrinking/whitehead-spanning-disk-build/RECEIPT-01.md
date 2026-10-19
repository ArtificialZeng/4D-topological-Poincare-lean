# Compile and axiom receipt 01 — WhiteheadSpanningDisk.lean

- Source: `research/git_claude/shrinking/WhiteheadSpanningDisk.lean`, 681 lines,
  sha256 `444f20617f853ed529ec502db806c011804f270f82a8c64ab4d0f8bc7585c1a7`. Single import `WhiteheadTube`
  (unchanged, read-only).
- Compiler: official `lean-4.35.0-darwin_aarch64` (`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/`),
  `-DautoImplicit=false -DmaxHeartbeats=8000000`, `LEAN_PATH` = local dev objects then the pinned stable435 caches
  (`LEAN_SYSROOT`/`LEAN_SRC_PATH` unset). Only this new module was compiled; no existing module was rebuilt.
- Result: exit 0, empty output (no error, no warning). Two repairs before success (a rewrite that matched the wrong
  `spanMap` occurrence; `spanCap_le` used where `spanCap_nonneg` was needed); no statement changed.
- Axioms (`AxCheckWSD.lean.txt`, output `axioms-run-01.txt`): all 21 terminal declarations depend on exactly
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`; the source contains no `sorry`, `admit` or `axiom`.
