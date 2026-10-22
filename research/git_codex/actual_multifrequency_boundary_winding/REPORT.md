# Actual multifrequency boundary winding

The unchanged frozen `multifrequencyBoundaryWindingTarget` is proved. This packet constructs the literal universal loop, proves it is continuous and never zero, proves its integer winding is **−1**, proves the winding of its source power for every integer m is **−m**, and identifies every point with the original `bottomReading m u` at the actual clock. It does not prove a whole-rectangle/native Euler result or a framing theorem.

Official Lean 4.35 accepted the exact raw theorem and expanded original consumer. `MultifrequencyWindingAudit-001` checks **ALL73 declarations / 5 mathematical modules**, including **39 generated/internal declarations and 0 private declarations**. All have only `propext`, `Classical.choice`, `Quot.sound`; owned unsafe/partial/implementedBy/axiom checks pass. The exact raw theorem and consumer telescopes match. The selected six accepted builds have **0 warnings**. `VERIFICATION.json` binds current sources, snapshots, objects, logs, frozen target, environment, wrapper and three selected suppliers.

## Exact construction

For z on the actual complex unit circle, put s=Im z, c=Re z,

```
n = sqrt(1 + s²/4)
d = n*(n − s/2)
R(z) = (−s*c/d) + i*(−1 + s²/d).
```

`MultifrequencyWindingTarget.lean` freezes these definitions before any proof. The raw target has no loop, nonzero reading, desired homotopy, winding, argument or quotient-success input. It includes all m∈ℤ and all u∈ℝ, including m=0 and negative integers.

`ReadingAlgebra.lean` proves the polynomial core. From c²+s²=1, n≥0 and n²=1+s²/4 it obtains d>s²/2≥0. The bridge

```
H(t,z) = (1−t)*R(z) + t*(−c + i*s/2),  0≤t≤1
```

cannot vanish. After clearing the strictly positive d, real/imaginary equations give `(1−t)*c*(d−s²/2)=0`. At t=1 both coordinates would be zero, contradicting the unit circle. Otherwise c=0 and s=±1. For s=1, d<1 and the imaginary equation has strictly positive first term; for s=−1, d>1 and it has strictly negative first term. This handles the degenerate cross-determinant points explicitly rather than appealing to a generic regular-value claim.

`ReadingLoop.lean` turns this into a genuine `ContinuousMap.Homotopy` in `Punctured`, constructs `Rcircle`, and continuously stretches the vertical ellipse coordinate by the positive factor `(1+t)/2`. Its endpoint is literally `−conj(z)`, as proved by `negConjugate_value`.

`MultifrequencyWindingCore.lean` rotates the standard inverse-circle loop by `Circle.exp(pi*t)`. This is a nonzero half-turn homotopy from `standardTwist (-1)` to the same `−conj(z)`. The existing free-homotopy invariance and explicit winding of `standardTwist (-1)` therefore give `integerWinding Rcircle = −1`. No one-zero excision or multiple-zero counting argument is used.

The existing `SourcePowerCore.sourcePowerTarget_holds` immediately gives all integer powers. `Circle.exp_intCast_mul` identifies the same clock's m-th power with `Circle.exp (angle_m m u)`. Actual exponential real/imaginary formulas then give exactly the original frozen `bottomReading`, with its sqrt denominator. The comparison is of full complex values, not merely of their phases or winding.

## Importable APIs

Import `MultifrequencyWindingCore` or `MultifrequencyWindingConsumer` from this scope's `objects`. Namespace:

```lean
Poincare4D.ActualMultifrequencyBoundaryWinding
```

- `Rcircle : C(Circle, Punctured)` with `(Rcircle z : ℂ)` definitionally `reading z`.
- `denominator_pos`, `reading_ne_zero`, `reading_continuous`.
- `readingHomotopy`, `stretchHomotopy`, `halfTurnHomotopy` are actual continuous punctured-plane homotopies.
- `Rcircle_winding : integerWinding Rcircle = -1`.
- `Rcircle_power_winding (m : ℤ) : integerWinding (Rcircle.comp (sourcePower m)) = -m`.
- `Rcircle_bottomReading (m : ℤ) (u : ℝ) :
  (Rcircle ((Circle.exp (2*Real.pi*flatTime u))^m) : ℂ) = bottomReading m u`.
- `multifrequencyBoundaryWindingTarget_holds` and `exact_raw_consumer` have exactly the frozen raw type.
- `original_bottom_reading_consumer` expands the original sin/cos/sqrt formula and includes the all-integer power winding.
- `actual_bottomReading_ne_zero` is the direct original-value consequence.

The root owns the general composition rule and original rectangle source-clock pasting; this packet does not duplicate them. C1 owns the actual multiPatch derivative/quotient boundary formula. Merely naming the original `bottomReading` here does not prove that derivative identification; it is an explicit supplier obligation in that separate packet.

## Evidence and failures retained

Accepted receipts: `MultifrequencyWindingTarget-001`, `ReadingAlgebra-001`, `ReadingLoop-002`, `MultifrequencyWindingCore-002`, `MultifrequencyWindingConsumer-001`, `MultifrequencyWindingAudit-001`.

Two ordinary failed elaborations are preserved byte-for-byte with snapshots and logs:

- `ReadingLoop-001`: the complex-coordinate coercions did not simplify definitionally and two named interval-coercion lemmas did not exist. The repair uses explicit simplification; no target change.
- `MultifrequencyWindingCore-001`: complex sine/cosine of a real argument needed the actual `ofReal_sin/ofReal_cos` conversion in the final formula. The repair changes only that proof; no target change.

All eight attempts were bounded by 240 seconds and 5 GiB. There were no watchdog kills. Maximum measured native RSS was **4,414,275,584 bytes**. Successful final objects have no `sorryAx`; the errors in preserved failed logs are not accepted proof evidence.

`DIRECT_SUPPLIER_PINS.json` selects actual first-resolution source/object/receipt/log matches for `SourcePowerCore` (receipt 003), `IntegerFrequencyQuotientTarget` (001), and `WindingTwists` (002). The existing ordered environments are reused with this scope's objects prepended. No dependency bank was rebuilt or globally hashed. All writes are in this new scope; no Git/index/model/UI action occurred in the proof phase.

Full original Freedman semantic certification: **NOT_REVIEWED**. Whole rectangle winding, the native integer-frequency producer, arbitrary repeated insertion, prescribed zero framing, Whitney moves, Casson standardness, DET and the full Poincaré theorem are not claimed here.
