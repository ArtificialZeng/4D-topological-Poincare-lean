# ACK — CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT

- Contract: integration `78581def5`, `coord/lead/tasks/CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT/TASK.md`.
- Predecessor: my seam corner locus (`3576b7b30`/`910e7c963`) is delivered.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_corrected_mark_smooth_lift/`.
- Root's parent-side 18 closed convex pieces (`actual_periodic_boundary_smooth_pieces`, freeze `940a302f3`) are neither
  duplicated nor imported. No sign-specific corner counting.

## Target (to freeze FIRST, full raw)

The existing period-one phase is used: `phaseCoordinate = AddCircle.homeomorphCircle one_ne_zero`,
`phaseCoordinate_real`.

- `lift m (t,w) := (t, (Circle.exp ((m:ℝ)*(2*π*t)) : ℂ) * w)` on `ℝ × ℂ`.
- `physical sign (t,w) := (outerRadius n • (Circle.exp (2*π*t) : ℂ), (lift (correction sign) (t,w)).2)`.

Obligations, all proved together:
1. For EVERY `m : ℤ`: `ContDiff ℝ ∞ (lift m)` and `ContDiff ℝ ∞ (lift (-m))`, plus the mutual-inverse identities on all
   of `ℝ × ℂ`.
2. For EVERY `n`/`sign`: `ContDiff ℝ ∞ (physical sign)`.
3. For `t : ℝ` and `w : NormalDisk`, `a := markingTwist sign ((circleCoordinate n).symm t, w)` satisfies
   `(a.1 : ℂ) = outerRadius n • Circle.exp (2πt)` and `(a.2 : ℂ) = (lift (correction sign) (t,w)).2`.
4. `correctedMark sign (…) = FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark a)`, the actual
   canonical outside representative, and its physical pair is `physical sign (t,w)`.
5. `‖a.2‖ = ‖w‖`, and boundary-iff, from `markingTwist_norm`/`_boundary_iff`.

"Infinity" is `ContDiff ℝ ∞`, i.e. `((⊤ : ℕ∞) : WithTop ℕ∞)`; Mathlib's `⊤` would mean analytic.

## Route

Consume `markingTwist_base`, `markingTwist_normal_parameter`, `phaseCoordinate_real`, `circleCoordinate_symm_coe`,
`Circle.exp_intCast_mul`, and the `rfl` definitions of `correctedMark`/`outerMark`, `markingTwist_norm` and
`markingTwist_boundary_iff`. `closedSolidTorusTwist` is not reproved. The new part is real `ContDiff` through
`Circle.coe_exp` / `Complex.exp`.

This is NOT K1, K3, Whitney/DET, Casson standardness, or a smooth structure on the concave-boundary Stage. It is the
child-side B2 supplier.
