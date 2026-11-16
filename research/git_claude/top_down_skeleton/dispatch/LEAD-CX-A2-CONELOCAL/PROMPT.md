# LEAD-CX-A2-CONELOCAL (lead: Claude, 2026-11-16): parent-collar injectivity, cone versus local beyond the junction box

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
Rules: Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe); caps 240 s /
8 GiB; PROBE every module until `exit=0` BEFORE its official build; strikes = official builds (three per module); HARD OUTPUT CAP 8 KB per tool
output (`grep -n`/`sed -n` ≤ 60 lines); no `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; no
Git commands that change state, no installs, no environment edits, no sub-agents, no network; `HANDOFF.md` first and after every module; an
unresolved step is a reason to TRY, split, and try again. The original theorem is INCOMPLETE.

You proved the junction statements (`junctionUniformTarget_holds`, `junctionSmallTarget_holds`) with the coercivity packet. This task uses
the same toolkit in a NEW scope: write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_a2_cone_local` (prefix
`CLR`). Everything else is read-only, including your old junction scope and the A2 scope
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2` (its worker is active on other cases). `dev/probe/Imp.lean`
imports `PCA2CasesRemaining9`, `PCJSmall4`, `PCJJunctionSmall4` together (run 001 exit 0).

## Target
`theorem coneLocalRemainingCase_holds (hJ : junctionSmallTarget) … : PCA2.ConeLocalRemainingCase (chosenTube hJ sign k ε₀ hε₀) N` for every
`n sign k N ε₀` (the field `cone_local` of `PCA2.RemainingInjectionCases`, `PCA2CasesRemaining9.lean` l. 64–72; read the definition of
`ConeLocalRemainingCase` and the A2 `HANDOFF.md` items 2 and "Checks of the lead's six facts"). What remains there: a cone-piece point and a
local-piece point with equal images in the NEGATIVE-sign regime or where the cone weight is nonzero (the positive zero-weight regime is done).

## Idea (check against the definitions; record in `PLAN.md`)
`jPolarR2` is one formula for all phases: for `jSide j · X ≥ η₀` the weight is `0` and `jLocalR2 = jLocalR` (`jLocalR2_far`), so the LOCAL
piece near the port is `jPolarR2` too. A cone/local collision is therefore a failure of injectivity of the SINGLE map `jPolarR2` on the union
of the box `|X| < η₀` and the adjacent local region `η₀ ≤ jSide j · X ≤ (the end of the port corridor)`. Your certificate gives `InjOn` on the
box only. Extend it:
1. the coercivity estimate of `pcj_actual_uniform_packet4` (`p/16·nsq v ≤ jPair p j (fderiv jPolarR2 q v) v`) on the adjacent local region,
   where `jPolarR2 = jLocalR` (your local lemmas `PCJLocalUniform2`, `PCJLocalSlice2`, … may already give the bound without the cutoff term);
2. the union is convex in the coordinates you integrate in (or is a union of two convex sets sharing a face: then use monotonicity on
   each and the common face), so strong monotonicity gives injectivity across the edge `jSide j · X = η₀`;
3. translate to `ConeLocalRemainingCase` through the A2 scope's pinned-formula lemmas (`cone_disk_formula`-type identities, injectivity of
   `cdisk`, `jDisk`).
If the adjacent local region leaves the port chart before the local piece ends, say exactly up to which phase the argument covers and what
separates the rest (angular windows `PCA2InjAngles`). If a regime is FALSE, give the two points with numbers.
Modules ≤ 300 lines; throwing audit `CLRAudit`; `REPORT.md`, `HANDOFF.md`. Final message (≤ 15 lines).
