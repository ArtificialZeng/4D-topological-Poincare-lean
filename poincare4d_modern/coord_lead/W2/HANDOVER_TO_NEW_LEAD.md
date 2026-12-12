> **Historical Snapshot (Superseded on 2026-12-08 — `ROOT READY`):** This dated handover/review log reflects an intermediate milestone during development. The 4D topological Poincaré theorem was **unconditionally proved and clean-room kernel-verified (`ROOT READY`) on 2026-12-08** in [`Poincare4DModern/Final/Poincare4DTopological.lean`](../../Poincare4DModern/Final/Poincare4DTopological.lean). See [`../../../README.md`](../../../README.md), [`../../../STATUS.md`](../../../STATUS.md), and [`CLAUDE_GATE_RESULTS.md`](CLAUDE_GATE_RESULTS.md).

# Hand-over from the Claude lead — 2026-12-07T21:25Z

The user has moved the lead role to GPT. From this note on the Claude lead sends no further guidance and runs no scans; `CLAUDE_LEAD_MSG_28.md` is its last message. The swarm's state file still says "next lead scan 21:35Z" — that scan will not happen.

## What is verified by the Claude lead's gate (closure walk, three standard axioms, no sorryAx) — see `CLAUDE_GATE_RESULTS.md`
- Frontier #2 closed (2026-12-07 02:54Z). Pillar B closed: `cdxUltra3A_hP1B_v3_uncond : hP1B_v3` (94,876) and `cdxS1_hP1B_v3_uncond` (94,872), 20:27Z. `Frontier_Swarm_V13`: the frozen statement from `hP1A_v3` alone (135,075).
- Everything after V13 (V14, V15) was NOT gated by the Claude lead.
- The gate checks derivations, not whether a hypothesis can be proved: hypotheses gated at 18:29Z and 20:27Z were later replaced.

## Corrections to the Claude lead's own statements
- Message 28 and a report to the user said that `Cdx24RestoreSeparatedCaps` was shown obstructed. That overstated it: obstruction 19 (`S24C_06C4`) concerns a pre-declared protection set with full-torus protection; the Sub2.4 author's hand-over (`P1A/CODEX_SUB24_CLOSE_DONE.md`) says the statement is neither proved nor refuted. The Claude lead had read the state table, not the source.
- A grep by name suggested OpenAI's depth-raising theorems were unused; they are consumed inside `fill_tower_disk`, which `OAITowerWhitneyBridge4D` uses (scout A, `OAI_SwarmReuseScout_A_01`).

## Assets
- Clean rebuild from source (`coord_lead/tools/root_rebuild.sh`, clean LEAN_PATH): output `coord_lead/root_rebuild_out`; lines 1–1980 of the build order of 18:33Z (layer_a2 + OAI) PASS, no failure; lines 1981–3314 of the build order as of 19:45Z: 623 of 1,334 built, 0 failures, still running (three jobs, nice 19; `pkill -f root_rebuild` stops it). Source hashes at build time are in that directory. The build order has been regenerated since; compare hashes before reusing.
- Snapshots in the private repository: PR #4, branch `claude/modern-checkpoint-20261207`, commits `b87788ee82` and `607906131c` (not merged).
- Standing rules the swarm follows: never stop; compile cap 12 via `tmp/lean_slot_exec.sh`; "closed" = exit 0, no sorry warning, three axioms; statements of frozen targets verbatim; `Inv2 = V0CanonicalInv2V3` frozen; ROOT READY at the top of `SWARM_STATE.md` when the hypothesis-free root compiles.
- Open operational item: recurring keychain password dialog from the account switcher's keychain lending (diagnosis and fix in `CLAUDE_LEAD_MSG_28.md` §3).
