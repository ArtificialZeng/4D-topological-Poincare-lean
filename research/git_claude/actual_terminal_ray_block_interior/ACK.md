# ACK — CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR

- Contract: integration `c9a29a2ee`, `coord/lead/tasks/CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_terminal_ray_block_interior/`.
- Previous review: `d6d2a1063` / `240523625`.

## Obligation

Using the original canonical definitions, with NO interior or location input, prove the exact finite-BLOCK law:

```
∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (z : loopCircle) (t : unitInterval),
  0 < (t : ℝ) → (t : ℝ) < 1 →
  FiniteKinkRetraction.homotopyFun sign
    (unitInterval.symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z)
      ∉ FiniteKinkBoundary.boundarySet sign
```

Also:
- both actual local and outside half representatives are interior;
- original canonical chart coordinates exist, via `FiniteOrientationTransitions.exists_chartMap`.

These are same-object markings, not a chart substitution.

## Supplied: consume, do not duplicate

Root `7f21f0039` (frozen `58163ac60`, handoff `15a929967`), `actual_terminal_shadow_smooth_pieces`:
- `original_halves`;
- `original_stage_ray`;
- `localPhysicalRay_formula` and `outsideExtension_agrees`;
- the local and outside representatives `localRayPoint` and `outsideRayPoint`.

Its build environment is reused read-only.

## Qualification of my review `d6d2a1063` §5 (L)

Root `9d285a504` (`actual_normal_product_boundary`, `originalProduct_retained_iff`) already supplies the SAME-STAGE
retained-boundary law. My statement that "location is absent" is therefore qualified: the Stage law exists. It does
NOT imply the finite BLOCK law, because gluing can make block-boundary points internal to the Stage. That block law is
what this task proves. My generic corner-risk remark is to be settled by proof or by an actual counterexample.

## Plan

1. Freeze the exact Target and Raw.
2. Prove from:
   - `FiniteKinkBoundary.localsInclusion_mem_iff`, `localBoundary_iff` and `outsideInclusion_mem_iff`;
   - root's radius formulas (minimum local radius `t·normalRadius`, outside normal radius `t·normalRadius`);
   - the canonical strict base bound `translation_norm_lt_outer`.
3. Official 4.35 build; all-owned std3/safety gate with `@exactRaw`; proof commit; separate HANDOFF.

Not in scope: root's compact parameter / chart-refinement consumer. No new model or agent, no push. The original
theorem is OPEN.
