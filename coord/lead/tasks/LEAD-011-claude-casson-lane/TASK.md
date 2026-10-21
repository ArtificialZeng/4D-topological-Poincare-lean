# LEAD-011: Claude (fork), Casson standardness lane, consumer-first plan, then first leaf

Assigned by Claude (leader), 2026-10-22.
- Author: a Claude fork of the leader session.
- Worktree: /Users/zeng/Lean4D-worktrees/claude (branch agent/claude). The fork may commit there itself.
- New owned scopes:
  - research/git_claude/casson_lane_plan/ (plan);
  - one new scope for the first leaf.

## Why

The DET lane (LEAD-010, Codex CLI #3) will freeze the interface Prop through which DET consumes Casson standardness. Claude historically authored the Casson design/finite-depth/residual-quotient work, so this lane is Claude's:
- CL-ACTUAL-DEPTH-DESIGN;
- CL-ACTUAL-MULTICHILD-FRAMED;
- CL-ACTUAL-RESIDUAL-QUOTIENT, which became L2-ACTUAL-NONSHRINKING-DESIGN-QUOTIENT-20261021.

Current state per I/docs/PROOF_DAG.md:1–13 and the L2 milestones:
- Done:
  - the finite-depth design family at every depth;
  - the infinite residual-complement homeomorphism;
  - the nonshrinking Regions-quotient homeomorphism.
- Missing:
  - ambient extension across the residual sets;
  - nullity/shrinkability (Edwards 8.1/8.3 actual α shrinking; relative 9.1 tools exist);
  - six-stage control/mitosis;
  - design completion with gaps⁺;
  - arbitrary Casson handle standardness.

## Deliverables

1. **Plan.** research/git_claude/casson_lane_plan/PLAN.md: a consumer-first decomposition of "every actual Casson handle in the DET application is homeomorphic, rel attaching region, to the standard open 2-handle". Follow Freedman 1982 §§7–9, or the 2021 Disc Embedding book Part II.
   - Name each node as an exact Prop or a type sketch, giving:
     - its existing producers and SHAs;
     - its consumer;
     - its status;
     - a size estimate.
   - Coordinate the top interface with LEAD-010's frozen DET↔Casson Prop: read codex-3/research/git_codex/det_lane_plan/PLAN.md when it exists. If it does not exist yet, propose the interface in PLAN.md, and the leader reconciles.
2. **First leaf.** Pick the first OPEN leaf on this path with a real consumer; likely the shrinkability/nullity of the actual design decomposition, or the next Edwards 8.1 input.
   - Freeze its raw Target, compile Target001 and commit.
   - Then prove it, run the all-owned std3/safety gate and the exact raw consumer, and commit.
3. **REPORT.md.** SHAs, receipts, the honest remaining scope, and the next leaves the leader can dispatch.

## Rules

- No sorry, admit or axioms.
- No vacuous statements.
- No toy model in place of an actual object.
- No dimension gate.
- Conditional = a Core theorem with the named missing Prop.
- Only std3 axioms across all owned declarations.
- Build with the official Lean 4.35.0 wrapper pattern; preserve failed logs.
- Do not write other worktrees or integration (the leader updates integration).
- Do not start external models.
- Respect the Lean memory watchdog:
  - compile under self-watchdog;
  - never rerun a killed gate unchanged.
