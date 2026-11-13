# LEAD-CX-TRIAD-R51 (lead: Claude, 2026-11-13): triad contract R5.1 — the review's minor fixes M1, M2 (size S–M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment prepared and tested by the lead: `dev/probe/Imp.lean` imports `TriadContractR5Target`, `TriadR5Instances`, `TriadR5Adapter`,
  `RevT5Checks` (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB. Prefix modules with `TriadR51`. Only receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope (R5's `TriadContractR5Target.lean` stays as it is).
- Three strikes per module. An unresolved step is a reason to TRY, not to end the run.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_contract_r51`.

## Inputs
Your R5 package `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_contract_r5` (accepted, gate `AcceptTriadR5`) and its
independent review `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_triad_r5/REVIEW.md` (PASS_WITH_SCOPE; compiled
checks `source/RevT5Checks.lean`: `faces_never_meet`, `lower_edge_nonempty`, `upper_edge_nonempty`, `lower_compact`, collapse lemmas).

## Items
1. `TriadContractR51Target.lean` (frozen; `TARGET_FREEZE.sha256`): R5 plus
   M1: a field `product_bottom` saying the side product `σ : side ≃ₜ ∂₀ × [0,1]` is the identity on its base at height 0 (σ x = (x, 0)
   for x in the lower edge), so side coordinates can be compared across chunks;
   S2: a docstring scope label "sided §10 contract, not a general triad contract" (no field change).
2. `TriadR51Instances.lean`: the product `P = [0,1] × S³` instance re-established for R5.1 (reuse R5's modules by import), boundary zero,
   nonempty side.
3. `TriadR51Lemmas.lean`: M2, a lemma linking `initialSide` to `Filtration.initialProduct`; and a forgetful map `OneTriad51 → OneTriad5`
   (R5.1 data give R5 data), proved.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`. Final message: status per item, official exit codes, `HANDOFF.md` path.
