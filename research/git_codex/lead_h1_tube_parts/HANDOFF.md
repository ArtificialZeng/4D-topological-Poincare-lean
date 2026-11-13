# HANDOFF — LEAD-CX-H1-TUBEPARTS

Lead: Claude. Author: Codex proof engineer. Date: 2026-11-13.
Original `poincare_4d_topological` is **INCOMPLETE**.

**T1 PROVED. T2a OPEN. T2b OPEN.**

`import HTPFlow` supplies the exact frozen theorem
`Poincare4D.H1.Handle.ha_flowRegularityTarget_holds : ha_flowRegularityTarget U`.
It strengthens the original complete flow, preserving all its laws, with global joint smoothness
via the existing `CompactSmoothFlow` lemma on the supplied LEAN_PATH.

HTPFlow-001, HTPCenter-001, HTPCenterNormal-001, HTPRadial-001 and HTPRadialPatch-001 all have
official exit 0, after successful probes. No official strikes were spent on a failing module.
The throwing HTPAudit probe AND official HTPAudit-001 passed (exit 0) on all nine owned
declarations and their 52,456-constant closure, with exactly `propext`, `Classical.choice`,
`Quot.sound`. The audit verified T1's exact frozen type and kept T2a/T2b explicitly open.
All six receipt source hashes match the final files. No watchdog kill.

| Official module | Exit |
|---|---|
| HTPFlow-001 | 0 |
| HTPCenter-001 | 0 |
| HTPCenterNormal-001 | 0 |
| HTPRadial-001 | 0 |
| HTPRadialPatch-001 | 0 |
| HTPAudit-001 | 0 |

The useful T2 prerequisites are in `HTPCenter`, `HTPCenterNormal`, `HTPRadial`, `HTPRadialPatch`:
explicit smooth local Euclidean retraction, projected half-core immersion, finite-dimensional
normal completion, ordinary normal chart with explicit inverse, compact local radial extension,
compact-core isolation, and weighted local radial patches correct on the entire compact core.
None of these is asserted to supply the frozen T2a/T2b records.

## Stopping point

T2a is blocked at the capped-chart realization: a locally smooth chart-coordinate core must
be extended or used in a local version of the normal-chart lemma, transported back in the
interior case, and lifted via P-chart times height in the half case. The required haBox,
open-image, smooth inverse, strata and support fields are not constructed.

T2b is blocked at transport of Euclidean patches into smooth tangent sections on W, horizontal
lifting in the half case, and finite bump normalization over the embedded compact disk.
Local patch compatibility with every point of the compact core is already proved, so it need
not be assumed. `NativeFlow.TangentToEnds` and the exact closed-disk identity remain to prove.
No obstruction/counterexample to the frozen targets has been established.

Full result statements and remaining obligations: `REPORT.md`. Construction plan: `PLAN.md`.
Frozen inputs and reused object/source hashes: `PROVENANCE.json`. Official receipts: `build/`.
All source files and all writes are confined to this scope; no Git state changes or commits.

Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_tube_parts`.
