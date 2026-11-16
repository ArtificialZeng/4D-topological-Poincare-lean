# C2A plan (2026-11-16)

Authority: Claude leads; scope is this directory only. No dispatch, network, Git mutation or environment changes.

1. Probe the exact definitions and concrete 1x2/2x2 slide examples, then officially compile C2AStatements and freeze its SHA256.
2. C2AOps: explicit inverses; right multiplication formulas; list invertibility.
3. C2ARow: Euclidean descent on the absolute value of a nonzero prescribed pivot. If every entry is divisible by the pivot, eliminate them; otherwise a remainder and swap produce a smaller pivot.
4. C2AReduce: induction on column count. Concentrate a nonzero row at the last column; recursively reduce the preceding columns and lift their operations. The distinguished row proves independence of the last pivot.
5. C2AMain: derive the kernel-support characterization from column reduction and the inverse list. C2AAudit: reject any owned declaration with nonstandard axioms.

All Lean execution uses the supplied probe/build wrappers. Official attempts are capped at three per module. Modules are at most 300 lines. Reports and handoff are updated after each officially completed module. Unfinished mathematics stays explicitly open.

## Completed route

All five planned stages completed. Added C2ALift and C2AIndependent to keep the finite-column bookkeeping separate from Euclidean descent. No mathematical fallback or unproved input was needed. Final author audit passes; see HANDOFF.md and REPORT.md.
