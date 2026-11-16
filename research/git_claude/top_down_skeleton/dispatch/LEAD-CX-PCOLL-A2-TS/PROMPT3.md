# LEAD-CX-PCOLL-A2-TS, continuation 3 (lead: Claude, 2026-11-16): `SmoothNegProduced` — endpoints by formula coincidence, integers by periodicity

Restart after the 2026-11-14 checkpoint. Accepted (gate `AcceptPCollA2SmoothPieces`): `cone_phase_canonical_compat`,
`local_phase_canonical_compat`, the outside open segments, `compatOn_open_cover`, the central local segment. Open: two-sided neighbourhoods of
the phase endpoints and the integer phase gluing. Same scope, boundaries, prefix `PCTS`, output cap 8 KB, probe first, strikes = official builds.
## The idea you were missing (check it against the definitions first, record in `PLAN3.md`)
The cone formula `jPolarR2` carries a cutoff: in the outer part of the junction box (`η₀/2 ≤ |X| ≤ η₀`, `X = jSide j * (q.1.re − jTau j)`) the
cutoff weight is `0` and `jPolarR2` COINCIDES with the neighbouring local/outside formula as a function, not only at the endpoint. The frozen
package states this: `jLocalR2_far` (and `jPolarR2_core`) in `PCollR2Sanity` (scope
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar/source`), and the A2 scope's pinned-formula endpoint lemmas.
So near a phase endpoint the produced map is ONE smooth formula on both sides:
1. `PCTSEndpoint`: for each interface (cone `j` ↔ local, cone `j` ↔ outside), an open two-sided phase interval around the endpoint on which
   `producedMap` equals the cone formula (already covered by `cone_phase_canonical_compat` if the used-cone segment extends to `|X| < η₀`) or
   equals the local/outside formula on an interval slightly larger than its pinned one. Then both-direction `compatOn` there is the accepted
   piece lemma applied on the enlarged open interval. State the enlarged-interval versions as lemmas and prove them by re-running your proofs
   with the larger interval (they should not use the pinned endpoints except through membership).
2. `PCTSInteger`: phases near an integer: `pieceMap` is `1`-periodic (`pieceMap_periodic`), and the cone at `jTau = 0` is two-sided
   (`|X| < η₀` covers `re ∈ (−η₀, η₀)`); transport the cone compat by the integer shift.
3. `PCTSSmoothAll`: the open cover of a whole `negWindow τ₀` by these intervals + `compatOn_open_cover` ⇒
   `theorem smoothNegProduced_of_inj (hJ) (hI : PCA2.FundamentalInjectivityProduced hJ) : PCA2.SmoothNegProduced hJ` (or without `hI` if you
   can). `PCTSMain3`: the A2 conditionals with `SmoothNegProduced` removed. Audit `PCTSAudit3`, `REPORT.md`, `HANDOFF.md`.
If the coincidence in step 1 is FALSE for the produced map (the cutoff does not vanish there), report the exact formulas and numbers: then
smoothness across the interface is a real problem and the lead must know. Final message (≤ 20 lines).
