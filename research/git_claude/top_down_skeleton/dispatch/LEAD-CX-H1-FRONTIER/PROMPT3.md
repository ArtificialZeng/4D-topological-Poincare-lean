# LEAD-CX-H1-FRONTIER, continuation 3 (lead: Claude, 2026-11-16): `SideNonContainment R`

Accepted (lead gate AcceptH1Frontier): `stagesMeetFrontier_of_sides : SideNonContainment R → stagesMeetFrontier R`.
Target now: `sideNonContainment_holds (R : OriginalRealization U) : SideNonContainment R`, then
`stagesMeetFrontier_holds R : stagesMeetFrontier R`. Same scope and rules (probe before every official build, three official strikes
per module, no Git state changes, no environment edits; HARD OUTPUT CAP 8 KB per tool output, `sed -n` ≤ 60 lines, logs `tail -20`).
An unresolved step is a reason to TRY, not to stop.

Route: use your low-point criteria. For `T : ProtectedTails R` and `m > 0`, find in the definitions the level bound that every point
of `T.tail m` satisfies (a tail lies in a super-level set of `R.function`), and exhibit a point of `sideSet U (minusSide m)` below
that level: the minus side of stage `m` is a product side face and `R.function` restricted to it takes all values of a level
interval reaching below the tail's bound (read `OriginalRealization`, `ProtectedTails`, `sideSet`, `minusSide` and the side-collar
fields; quote the exact field you use). If the needed bound is NOT a consequence of the present fields, do not weaken the target:
deliver `sideNonContainment_of_<named field statement>` compiled, state precisely which field of which structure is missing, and give
a two-line argument why it cannot be derived. Final message ≤ 12 lines.
