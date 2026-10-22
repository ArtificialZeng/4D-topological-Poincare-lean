# Actual rectangle boundary clock

## Proved statement

`Poincare4D.ActualRectangleBoundaryClock.rectangleClock` is a continuous map from
`frontier RectangleRadialExcision.rectangle` to `Circle`. Its **literal** value is

- `Circle.exp (2 * Real.pi * EndpointFlatTwistStrip.flatTime q.val.re)` on the bottom `q.val.im = 0`;
- `1` elsewhere on the frontier.

The complete left/top/right sides are identically `1`, including both bottom
corners. No alternate favorable circle map replaces this clock.

For every `0 < τ < 1` and the original radial boundary homeomorphism `b` with
`∀ z, (b z).val = RectangleRadialExcision.boundaryPoint τ z`, the theorem
`rectangleClock_winding` proves

```
integerWinding (phaseInclusion.comp
  (rectangleClock.comp ⟨b, b.continuous⟩)) = 1.
```

`rectangleClockTarget_holds` proves the frozen existential target.
`rectangleClock_raw_consumer` expands the exact clock formula and entire original
radial-parameter telescope; the gate checks definitional equality of both types
against the frozen target.

## Actual proof

Continuity is obtained by pasting on two **closed sets in the original frontier**:
the bottom and the union of the other three sides. On their overlap, the actual
`flatTime 0 = 0` and `flatTime 1 = 1` make the circle values equal. Existing
`frontier_rectangle_sides` supplies the complete cover.

The real argument on the original `sourceCircle t` is constructed explicitly:

```
alpha t = if (t : ℝ) ≤ 1/2 then 0
          else 2 * Real.pi * flatTime (rectangleX b t : ℝ).
```

The upper semicircle sees only the unchanged three sides. On the lower
semicircle, `rho_lower` identifies the actual clock with the bottom path at
`rectangleX b t`. At `t = 1/2`, the original radial geometry gives `rectangleX = 0`,
so the pasted argument is continuous. At `t = 1`, it gives `rectangleX = 1`.
Thus `alpha 1 - alpha 0 = 2π`; the existing actual covering-space argument theorem
`ActualIntervalArgumentLift.circle_winding_from_argument` gives winding `+1`.
No desired degree, real lift, homotopy, or independent favorable source map is an
input.

This is the familiar oriented boundary traversal of the literal rectangle,
proved from the existing source geometry rather than inferred from a picture.
The task's all-integer consumer combines this clock with the independent
universal quotient loop and the already proved winding composition law. Those
separate proofs are neither duplicated nor assumed here.

## Compilation and limits

Use `python3 environment/build.py MODULE` from this scope (official Lean 4.35.0).
`FINAL_VERIFICATION.json` binds the accepted source/object/log receipts.
The audit covers every declaration owned by the four mathematical modules,
including private/generated declarations; only `propext`, `Classical.choice`,
and `Quot.sound` are permitted, and owned axioms, unsafe, partial, and
`implementedBy` declarations are rejected.

Preserved failed attempts:

- `ClockTarget-001`: unavailable `Homeomorph.toContinuousMap`; corrected to the
  literal continuous-map constructor, without changing the mathematical target.
- `ClockCore-001`: library name and equality-orientation elaboration repairs.
- `ClockCore-002`: corrected the library's `continuousOn_univ` name.
- `ClockWinding-001`: launched before the prerequisite Core object had succeeded;
  failed solely at import. Its full failed log remains preserved.

This closes the exact clock supplier. It does not on its own identify a
multifrequency normal-quotient loop, prove a Whitney framing correction, produce
a Whitney move/DET, or complete Freedman's theorem.
