# LEAD-CX-H1-HA0C (lead: Claude, 2026-11-14): H1 handle model HA0c — the normal form from collars and adapted tubes (design, then proof)

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_normal_form`. Everything else is read-only. No Git commands that
  change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe; `dev/probe/Imp.lean`
  imports `H1HandleTargetR21`, `H1HandleReduceR21`, `HA2Statements`, run 001 exit 0). Caps 240 s / 8 GiB. PROBE first; strikes count official
  builds (three per module). Prefix `HNF`. HARD OUTPUT CAP 8 KB per tool output (`grep -n`/`sed -n` ≤ 60 lines).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. An unresolved step is a reason to TRY, split, and try again. `HANDOFF.md` first and after every module.
- The original theorem is INCOMPLETE. Never weaken a frozen statement; if you believe one is false, prove it (counterexample) or argue it in
  `HANDOFF.md` with the exact point, and continue with what is true.

## Target (frozen)
`Poincare4D.H1.Handle.handleNormalFormTarget U` (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean`
l. ~147): from `CollarData X N S O` (l. ~65: collar flow `fflow` raising `ρ` by exactly `s` near `Fr X = {ρ = c}`, keeping `V`, `V'`; collars
`bflow`, `tflow` of `V`, `V'`) and `TubeData … C` (l. ~105: per site a smooth embedding `tube i` of the model region `‖x‖ ≤ 40, ‖z‖ ≤ 40` with
smooth inverse, core `tube i (x,0) = core x`, face ↔ `V_s`, pairwise disjoint, inside `C.G`, ADAPTED: slices over the attaching arc lie in
`Fr X`), produce `HandleModelR21 X N S O` (`H1HandleTargetR2.lean` l. ~270 `HandleModel` + inverse): the same fields for a new `chart i`, plus
the NORMAL FORM `chart i w ∈ X ↔ 0 ≤ mu0 w` on the model region, `mu0 w = ‖w.1‖² − ‖w.2‖² − 1`.
Context: the reduction `HA0a ∧ HA0b ∧ HA0c ⇒ HA0` is PROVED (`H1HandleReduceR21`); HA0a is PROVED (accepted `hcCompactLevelCollarsTarget_holds`
→ `handleCollarTarget`), HA0b is being finished (T1, T2a, T2b PROVED; T3/T4 running). HA0c was estimated L–XL and has no route yet.

## Items
1. `PLAN.md` (before Lean): a construction route. Things to settle with explicit formulas:
   - how to make `{mu0 = 0}` (the hyperboloid, radius 40 model) correspond EXACTLY to `Fr X` while keeping `chart (x,0) = core x` (attach
     sites: the core lies outside `X` except its attaching sphere `‖x‖ = 1`, so `ρ (core x) − c` and `‖x‖² − 1` have the same sign; transversality
     of the core at `Fr X` from the site's fields);
   - a time function `φ` with `chart w = fflow (tube (Ψ w), φ w)` or an equivalent reparametrisation `Ψ` of the model, such that
     `sign (ρ (chart w) − c) = sign (mu0 w)`; the collar flow acts only where `|ρ − c| < ε`, so say how far-from-frontier points are handled
     (sign is then already right?) and how `|φ| < ε` is ensured (shrink in the model, `ε` of `CollarData`);
   - the inverse (explicit, as in `HA4Tube`/`HA3Collar`: the flow time is a first integral or is recovered from `ρ`), face/strata preservation
     (`fflow_strata`), injectivity, disjointness (inside each tube image), and the immersion field.
   Then freeze the intermediate statements in `HNFStatements.lean` (official compile, `STATEMENT_FREEZE.sha256`), each ≤ 400 lines to prove.
2. Prove them, one module each (≤ 300 lines), probe first; then `theorem handleNormalFormTarget_holds : handleNormalFormTarget U`.
3. Throwing audit `HNFAudit`, `REPORT.md`, `HANDOFF.md`. Final message (≤ 25 lines): status per item, official exit codes, the exact hypothesis
   list if conditional, `HANDOFF.md` path.
