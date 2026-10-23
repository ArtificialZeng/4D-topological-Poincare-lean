# REPORT — CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT

Contract: integration `78581def5`. Author: Claude-Q, branch `agent/claude-q`, exclusive scope
`research/git_claude/actual_corrected_mark_smooth_lift/`.
Commits: ACK `39b0ed007`, freeze `ab6fc59f6`, proof `cd9fbf30d`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualCorrectedMarkSmoothLiftNext.correctedMarkSmoothLiftTarget` (sha `254e3260`) is
PROVED: `Poincare4D.ActualCorrectedMarkSmoothLiftProof.correctedMarkSmoothLiftTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `cf0a7039`).

The contract's literal formulas, with the existing period-one phase:
- `lift m (t,w) = (t, e^{2πi m t} w)`;
- `physical sign (t,w) = (outerRadius n • e^{2πit}, (lift (correction sign) (t,w)).2)`.

Proved:
1. For EVERY `m : ℤ`: `ContDiff ℝ ∞ (lift m)` and `ContDiff ℝ ∞ (lift (-m))`, with `lift (-m) ∘ lift m = id` and
   `lift m ∘ lift (-m) = id` on all of `ℝ × ℂ`.
2. For EVERY `n`/`sign`: `ContDiff ℝ ∞ (physical sign)`.
3. For every `t : ℝ` and `w : NormalDisk`, the literal `a := markingTwist sign ((circleCoordinate n).symm t, w)` has
   `(a.1 : ℂ) = outerRadius n • e^{2πit}` and `(a.2 : ℂ) = (lift (correction sign) (t,w)).2`.
4. `correctedMark sign (…) = FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark a)`, the canonical
   outside representative after `markingTwist`, by `rfl`. Its physical coordinate pair is exactly
   `physical sign (t,w)`.
5. `‖a.2‖ = ‖w‖`, and `‖a.2‖ = normalRadius ↔ ‖w‖ = normalRadius`.

"∞" is `ContDiff ℝ ∞` (C^∞); Mathlib's `⊤` would mean analytic and is not claimed.

## Route

- `contDiff_circleExp` rewrites the phase as `Circle.coe_exp` = `Complex.exp (θ * I)`, then uses `Complex.contDiff_exp`
  with `Complex.ofRealCLM`. The inverses come from `Circle.exp_add`.
- Items 3–5 CONSUME canonical facts: `markingTwist_base`, `markingTwist_normal_parameter`, `phaseCoordinate_real`,
  `circleCoordinate_symm_coe`, `Circle.exp_intCast_mul`, `markingTwist_norm` and `markingTwist_boundary_iff`.
- `closedSolidTorusTwist` (the reference smooth twist) is not reproved.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| CorrectedMarkSmoothLiftTarget | -001 exit 0, 0 warnings | 254e3260 | 56cfe259 |
| CorrectedMarkSmoothLiftRaw | -001 exit 0, 0 warnings | cf0a7039 | 412a2187 |
| CorrectedMarkSmoothLift | -001 exit 0, 0 warnings | 5e5d397d | 1f757ce9 |
| GateCorrectedMarkSmoothLift | -002 exit 0, 0 warnings (-001 kept) | a6c974c3 | fd3ba172 |

- Environment sha `e1d84b61…` is the official435 path; owned sources import only canonical stable435 and Mathlib
  modules.
- `SUPPLIER_PINS.json` pins 8 canonical oleans.

Gate results:
- **ALL14** (private 0, generated 1): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 38,493 constants.
- **USES**:
  - the frozen `lift` and `physical`;
  - `Complex.contDiff_exp`, `Circle.coe_exp`, `Circle.exp_add` and `Circle.exp_intCast_mul`;
  - `markingTwist`, `markingTwist_base`, `markingTwist_normal_parameter`, `markingTwist_norm`,
    `markingTwist_boundary_iff`, `correctedMark` and `correction`;
  - `circleCoordinate_symm_coe` and `phaseCoordinate_real`;
  - `FiniteKinkPorts.outerMark` and `FiniteKinkPlumbing.outsideInclusion`.
- Collaring-type names: 0 everywhere.
- **Gate defect, fixed.** Gate-001 checked for root's parent-piece modules under the wrong substring
  `PeriodicBoundarySmooth`; root's actual modules are `BoundarySmoothPieces*`. Gate-002 corrects this and asserts
  `BoundarySmoothPiecesMain/Cells/Maps`, `FiniteInteriorSmoothMain` and `PositiveStageCollarMain` NOT imported.
  Nothing from root was imported in either build. Both builds have the same olean (`fd3ba172`), since the change was
  only in the audit's command text.

Development: 2 probe runs, both exit 0 (see `PROBE_PROVENANCE.md`).

## Remaining (not this leaf)

- The Stage piecewise-smooth assembly at seams: matching this child map with root's 18 parent pieces
  (`actual_periodic_boundary_smooth_pieces`), and corner rounding or PS treatment at concave seam rims.
- Prescribed Kirby framing K1–K4. In particular, this smooth lift with integer `correction sign` is NOT a K1
  reference-zero-framing or K3 relative-Euler identification.
- Whitney/DET, Casson standardness, 4.3.

The original theorem is incomplete. There is no completion percentage.
