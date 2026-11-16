# LEAD-CX-PCOLL-A2, continuation 9 (lead: Claude, 2026-11-16): the two cases that stay with you

Accepted (gate `AcceptPCollA2Cases9`, commit `91675d019c`): the case table, `PCA2InjFinal`, the two families you closed. Lead decision: the
four remaining families are split so they run in parallel. `outside` (the planar statement `OutsideGammaInjective`) and `cone_local` are now
other workers' tasks (scopes `claude-q/research/git_codex/lead_a2_outside_gamma`, `codex-desk/research/git_codex/lead_a2_cone_local`; they
import your objects — never edit or rebuild an exit-0 module). Do NOT work on those two.
Same scope, boundaries, prefix `PCA2`, output cap 8 KB, probe first, strikes = official builds. This run:
1. `core_other` (`CoreOtherCase`): by your `coreOther_of_zero_annulus` it is the zero-depth extended annulus versus the core. At depth `0`
   the annulus points (`δ < ‖ζ‖`) are images of pieces whose injectivity against each other is the other cases; against the CORE use
   `trace` (the core is the attaching torus of radius `≤ normalRadius` in the scaled coordinate) and read both in ONE chart: on the outside
   piece `outsideInclusion` is injective (`isClosedEmbedding_outsideInclusion`) and the core's outside coordinate has `‖ζ‖ ≤ δ`; on local/cone
   pieces compare the normal radius in the plumbing/port chart. State which sub-cases remain if any.
2. `cone_far` (`ConeFarOutsideCase`): a cone point and a lifted outside point NOT in the common box. Both images lie in the port chart of
   `(k, j)` only if the outside point is in that port's corridor; separate them by a quantity monotone in the phase (your angular windows
   `PCA2InjAngles`, or the base radius), or show the outside point is outside the port chart's range altogether (then `cdisk` versus
   `outsideInclusion` identification lemma decides). If the corridor is contained in the box for the chosen preparation (`η ≤ 1/128`),
   the case is vacuous: check that first numerically.
3. `PCA2InjFinal2`: `FundamentalInjectivityProduced hJ` from exactly the two outsourced statements
   `OutsideGammaInjective` and `∀ …, ConeLocalRemainingCase …` (so the lead can close it when they land). Audit `PCA2Audit10`, `REPORT.md`,
   `HANDOFF.md`. Final message (≤ 15 lines).
