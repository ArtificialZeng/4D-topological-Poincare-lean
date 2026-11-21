# LEAD-R16-ROW34-R3, continuation 5 (time box: 110 minutes) — CLOSE leaves of the 4.3 chain; no new reductions

`COMMON_R16.md` stays binding (read its last section: two gate rules added at 02:00Z). Same scope, prefix `R3C`. Run 4 is
accepted (gates AcceptRow34R31, AcceptRow34R31Support). R3.1 for B7 is right. But the open count went 19 → 20, and the last
three runs of this lane ended in reductions. The reductions are now fine-grained enough: this run is measured ONLY by leaves
closed. State of the A9 record: `Row3GeometryR32` is frozen (`codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4`, gate
passed), with NO full inhabitant yet (its owner is building both); B4, B5 and everything through `theorem41Strong` still wait.
So work only on what is universal in `h41 : theorem41Strong` or independent of it.
Targets — ONE AT A TIME, in this order; do not start the next before the current one is a theorem or has struck out; VACUOUS /
NON-VACUOUS for every proved statement:
T1. B8s: `actualShadowRayAccessTarget` and from it `actualShadowTarget h41` for every `h41` — including the actual inner cut
    you left open. Fully proved, non-vacuous on the pinned terminal contact you already have.
T2. B8c: `actualSelectedCollarTarget` — the corrected annulus and the dual sphere as ACTUAL witnesses from
    `actualCollarTorusPush`, the signed inward incidence and the complementary tangent planes you compiled.
T3. The chain step: `actualMatchedPortTarget` (a matched successor for each step), then `collarChainTarget`.
T4. B9 `triangularNeighbourhoodTarget`, only if T1–T3 are theorems.
If a target strikes out, write the exact obstruction (a compiled counter-instance if the statement is at fault) in ≤ 10 lines
and move on. `LEAVES_R3.md`: OPEN before / after.
Final message ≤ 12 lines, starting with "open rows: 20 → N".
