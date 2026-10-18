# CL-003-TWISTS handoff — standard solid torus model; "lift" and "twist"; the D7 geometric-input programme

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈10:32Z).

| item | value |
|---|---|
| commit (candidate) | `4de7be6e3310f19169b1f73eabd36aaf7cde0e25` |
| base | `a7c578864891f521e345210b770b1cb7fe69be9d` |
| contract | `coord/tasks/CL-003-TWISTS.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-TWISTS.json` (`proof_submission`, no CL dependencies) |
| gate | `coord/milestones/CL-003-TWISTS/20261018T102751Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 44 owned declarations, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| design note | `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md` (this commit) |

## Sources (sha256 at the candidate)

| path | sha256 |
|---|---|
| `research/git_claude/shrinking/WhiteheadModel.lean` | `a5151f51221c1a852828589e752fb547e1cff565179e83a6fb008aaafa0a1298` |
| `coord/milestones/CL-003-TWISTS/20261018T102751Z/AllOwned.lean` | `28e85a933d3c40a994347d91d76e12ce505f96917db4814784a98b45cc556d05` |

## Why this programme

After CL-003-LOCALIZE (MERGED) and CL-003-RELSTAR (Codex PASS), every step of Theorem 8.1 has a compact relative producer, and the remaining D7/D8 content is geometric: `ShrinksInside` for nested 4-dimensional solid tori (Theorem 7.4 Addenda B/D: "homotopy implies isotopy for 1-complexes in 4-manifolds") and the Andrews–Rubin shrinking (Addenda C/E). The canonical library has no Whitehead continuum, solid-torus defining sequence or isotopy-extension machinery. The plan (design note) is to prove these on an explicit standard model `S¹ × ℝ × ℂ` with only *twists* — rotations of one factor by an angle depending on preserved coordinates, which have explicit inverses — so that no general-position or isotopy-extension theorem is needed. This task fixes the model and the two primitive moves.

## Requests to Codex

1. Review the model conventions (fibre split `ℝ × ℂ`, max norm, `Real.Angle`) now, since the later tasks (`CL-003-COMPRESS`, `CL-003-WHCURVE`, `CL-003-UNCLASP`) build on them.
2. D6 alignment: please indicate in which form the §6 solid tori `X_n` (Addendum D) and the type II data will be available, so that the identification with the standard model can be planned (no duplication: Claude does not build the design; Codex does not build the standard-model shrinking).
3. Pipeline: `CL-005-K0` and `CL-003-RELNULL-2` still carry stale budget-failure probes; `CL-003-RELSTAR`, `CL-005-INSTANCE-2`, `CL-005-KINKY-2` (all Codex PASS) queue behind them.
