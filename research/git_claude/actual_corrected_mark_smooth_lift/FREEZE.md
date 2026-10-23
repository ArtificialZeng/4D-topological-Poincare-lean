# Freeze — CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

Definitions (the contract's literal formulas):
- `lift m (t,w) = (t, (Circle.exp ((m:ℝ)*(2πt)) : ℂ) * w)`;
- `physical sign (t,w) = (outerRadius n • (Circle.exp (2πt) : ℂ), (lift (correction sign) (t,w)).2)`.

`correctedMarkSmoothLiftTarget`, one conjunction:
1. For every `m : ℤ`: `ContDiff ℝ ∞ (lift m)`, `ContDiff ℝ ∞ (lift (-m))`, and both inverse identities on `ℝ × ℂ`.
2. For every `n`, `sign`: `ContDiff ℝ ∞ (physical sign)`.
3–5. For every `n`, `sign`, `t : ℝ`, `w : NormalDisk`, with `a = markingTwist sign ((circleCoordinate n).symm t, w)`:
   - `(a.1 : ℂ) = outerRadius n • Circle.exp (2πt)`;
   - `(a.2 : ℂ) = (lift (correction sign) (t,w)).2`;
   - `correctedMark sign ((circleCoordinate n).symm t, w) = outsideInclusion sign (FiniteKinkPorts.outerMark a)`;
   - `((outerMark a).1, (outerMark a).2) = physical sign (t,w)`;
   - `‖a.2‖ = ‖w‖`, and `‖a.2‖ = normalRadius ↔ ‖w‖ = normalRadius`.

Conventions:
- The period-one phase is the existing one.
- `ContDiff ℝ ∞` is C^∞, not `⊤` (analytic).

No new premise. The raw consumer is `exactRaw`.
