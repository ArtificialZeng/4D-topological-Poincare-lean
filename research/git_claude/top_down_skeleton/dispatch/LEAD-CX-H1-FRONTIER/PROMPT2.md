# LEAD-CX-H1-FRONTIER, continuation (lead: Claude, 2026-11-16): resume after an API error

Your session ended with an API "Bad Request" (this happens after an oversized tool output). Nothing is wrong with the task. Continue exactly
where you stopped: same scope, same brief (`PROMPT.md` in your thread), same goal `stagesMeetFrontier_holds` or
`stagesMeetFrontier_of_sides` with named hypotheses. First read your own `HANDOFF.md`/`PLAN.md` and the files in `source/` and `dev/probe/`.
HARD OUTPUT CAP, now strict: no tool output above 8 KB — `grep -n` with `| head -40`, `sed -n` ranges ≤ 60 lines, never `cat` a Lean or log
file, logs through `tail -20`. Probe before every official build. Final message (≤ 15 lines).
