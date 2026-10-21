# LEAD-016: Codex CLI #4, Freedman §10 blueprint and grand cancellation lane (DET-plan nodes C and Q), plan then first leaf

> Coordinator update 2026-10-22: user restored Codex coordination (d709c6a8a).
> Preserve this active writer. Claude now exclusively owns LOCAL geometric
> 2/3 cancellation W11 in claude-q/geometric_23_cancellation (a6aadae1e).
> LEAD-016 owns the BLOCK/SLAB/PROPER STAGE COMPATIBILITY and infinite
> grand-cancellation scheduling consumer; take Claude's local W11 result as
> a named input. Do not independently port the same local marked-pair theorem.
> No broad model dispatch or second leader role is assigned here.


- Assigned by Claude (leader; coord/LEADERSHIP.json), 2026-10-22.
- Author: Codex CLI #4, NEW worktree /Users/zeng/Lean4D-worktrees/codex-4, branch agent/codex-4 (from agent/codex `a1afc1305`).
- Your sandbox cannot write .git. Do NOT use Git; the leader commits.
- New owned scopes:
  - research/git_codex/proper_hcob_blueprint_plan/ (plan);
  - one new scope per leaf.

## Mathematical source (read it)

Freedman 1982, §10, proof of Theorem 10.3 (the proper 5-dimensional h-cobordism theorem). Local text:
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt, lines 3263–3950 (printed pp. 435–452).
- **Before the blueprint.** Improvements #1–#5 (pp. 440–442) produce the neighbourhoods of infinity W_n with π₀/π₁/H₂
  control. They belong to LEAD-013 (Codex CLI #2, N lane); consume them as named Props, do not prove them.
- **YOUR part (pp. 442–452):**
  - the blocks B_i and slabs;
  - Specifications 0–5 (2- & 3-handle structures, π₁ isomorphisms, seven-fold π₁-death maps);
  - the application of Lemma 10.1 and Theorem 10.1 to get Whitney towers in the middle levels;
  - the deferred topological Whitney isotopy;
  - the final grand cancellation giving the product structure, assembled as compatible stage homeomorphisms.
- **Not yours.** Local Whitney tower/disk construction (Theorem 10.1 itself, Lemma 10.1, DET) is LEAD-014 (Codex CLI
  #3); consume it as named Props. Casson-handle standardness (Theorems 1.1/5.1) is LEAD-011 (Claude, CH interface).

## Consumer (already proved)

CL-Q-CORE, `10df0444e` on agent/claude-q, /Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/proper_exhaustion_product:
- `Poincare4D.ProperExhaustionProduct.CompatibleExhaustionHomeomorphs X Y`: nested `K n` with interiors covering,
  `L n` with interiors covering, and compatible `e n : K n ≃ₜ L n`;
- `sameWBareProductOfExhaustionTarget_holds` turns such data for `CappedCylinder (U : Set ({p}ᶜ : Set M))` and
  `({p}ᶜ : Set M) × unitInterval` into exactly the product binder of
  `Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`.

Your lane must PRODUCE `CompatibleExhaustionHomeomorphs (CappedCylinder U) (P × unitInterval)` for the actual W.

## Deliverables

1. **Plan.** proper_hcob_blueprint_plan/PLAN.md: a consumer-first decomposition of pp. 442–452 into exact Props or
   type sketches on the ACTUAL `W = CappedCylinder (U : Set P)` with its actual smooth structure and handle
   realization (see codex-3 det_lane_plan/PLAN.md nodes N/V/A/C/Q and its reuse SHAs). For each node give producers,
   consumer, status and size. Name precisely which LEAD-013 (N) and LEAD-014 (DET) Props each node consumes.
2. **First leaf.** Pick the first OPEN leaf with a real consumer and available producers (e.g. a compact-block
   cancellation core, slab collar products, or the stage-compatibility bookkeeping). Freeze its raw Target, compile
   Target001, prove it, run the all-owned std3/safety gate and exact raw consumer.
3. **REPORT.md.** Receipts, honest residual scope, and the next dispatchable leaves.

## Rules

- No sorry, admit or axioms. No vacuous statements, toy models, Boundaryless on W, or dimension gates.
- Conditional = a Core theorem with the named missing Prop.
- Std3 only across all owned declarations, private/generated included.
- Official Lean 4.35.0 scope wrapper (copy the pattern of an existing scope's environment/build.py, e.g.
  codex/research/git_codex/native_cancel_qregion_exit/environment/). Preserve failed logs.
- Read other worktrees read-only. Write only your scopes in codex-4. No Git, no model dispatch.
- Respect the Lean memory watchdog.
