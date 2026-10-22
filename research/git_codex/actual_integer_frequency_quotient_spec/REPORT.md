# Integer-frequency true normal quotient: next exact producer

Status: **compiler-checked SPECIFICATION, not a proof**. Official Lean 4.35 `IntegerFrequencyQuotientTarget-001` exited 0 with no warnings. The exact new C1 task is in `TASK.md`; this specification agent does not dispatch it or modify shared state.

## Duplication check and actual objects

The new C2 integer-frequency sources prove geometry/finite sheet incidence, and their `multiSheetReading` is projection to the fixed sheet's two normal coordinates. They do **not** provide coordinates on the actual normal quotient of the varying disk. No `MultiQ`/Householder/quotient family occurs in those sources. The old `actual_whole_patch_quotient` is specialized to old `completePatch` and a unique phase `flatTime τ=1/4`; it cannot be applied unchanged to all integer frequencies.

The new frozen namespace is `Poincare4D.ActualIntegerFrequencyQuotient`. It defines the actual source/target quotient

```
MultiQ m q = Four / range(fderiv ℝ (multiPatch m) q)
```

and defines `uColumn`, `vColumn`, and `aCoeff/bCoeff/dCoeff` from that **actual** derivative. `lengthV` is the old explicit square-root length of the true vertical column. `multiReading` is the literal Householder reflection followed by the original shear/projection; `multiRightInverse` is its explicit real-linear unshear/reflection/lift formula. These maps are not existential coordinates selected to make a later winding calculation true.

## Frozen outputs

`integerFrequencyQuotientTarget` requires, for every integer `m` and every point of the **same complete original rectangle**:

- positive actual vertical length and positive Householder pole clearance;
- the exact kernel identity with the actual derivative range;
- `multiReading.comp multiRightInverse = id`, so surjectivity is proved by an actual real-linear right inverse;
- a genuine continuous linear equivalence from the literal quotient, with its value on every ambient vector;
- continuity of both actual reading and right-inverse families on the whole rectangle.

There is no rank, surjectivity, frame, successful coordinate or desired homotopy input. C2's already-proved rank/derivative facts are suppliers consumed internally, not caller success hypotheses.

`integerFrequencyBoundaryTarget` requires the actual `e1 = (0,1,0,0)` quotient reading on the whole bottom and constant `−I` on the other three complete edges, plus nonvanishing on **all** of the original rectangle frontier. It does not assert nonvanishing throughout the rectangle, which would be false at the intended interior zeros.

Let `s=sin(angle_m m u)`, `c=cos(angle_m m u)`, `n=sqrt(1+s²/4)`, and `den=n*(n−s/2)`. The frozen actual bottom reading is

```
(-s*c/den) + I*(-1+s²/den),  with den>0.
```

This comes from true bottom vertical coefficients `(a,b,d)=(s,c,−s/2)`, reflecting `e1` and applying the original `out`; it is not the sheet-normal ellipse `(cos θ,−sin θ/2)`.

## Correct proof decomposition

1. Use real C2 `multi_fderiv`, `multi_vertical_column_nonzero`, `multi_smooth`, actual bottom/germ formulas. Derive the true new columns and their coordinate-zero/decomposition identities.
2. Adapt the old positive-length and pole-clearance algebra to the new columns. Those proofs use trigonometric identities/amplitude inequalities, not uniqueness of a crossing or frequency 1.
3. Reuse the genuinely generic `ActualWholePatchQuotient.reflect_involutive`, `reflect_vertical`, `pole_self`, `reflect_zero`, `reflect_e0` unchanged. Old `shear`/`globalReading_kernel` are specialized to old columns; derive the exact new versions rather than pass them off as already generic.
4. The explicit right inverse is unshear ∘ reflection ∘ `outLift`; its identity follows from the two true inverse laws and `out ∘ outLift=id`. Kernel computation uses the real column decomposition. The literal finite-dimensional quotient gives a genuine CLE without a caller-supplied closedness/topology or successful frame.
5. Whole-family continuity follows from true smooth derivative columns and positive denominators, including right-inverse continuity.
6. Bottom coefficients and the reflection formula give the displayed complex value. Its denominator is positive because `n²=1+s²/4`; if both components vanish, `s*c=0` contradicts the other component using `s²+c²=1` (split s=0 or c=0).
7. On u=0, u=1 and v=2 the actual derivative is the baseline derivative on a genuine open germ, so the real reading of e1 is `−I`. Combine the four actual edges for the full rectangle frontier nonzero conclusion.

Optional interior-zero classification may be useful, but is not an acceptance prerequisite and may not replace any required boundary law. Do not invoke the old unique-zero winding/excision theorem on a multi-zero rectangle.

## Actual downstream consumer and honest limits

Root will use the exact bottom phase formula and the three fixed edges to calculate the full integer-frequency **boundary** winding, then transport it through actual native room coordinates and original relative matching. This is the necessary producer for many twists in one original room; no reuse of the modified disk as the old rich `OpenWholeCollar` is assumed.

The present task does not prove that winding is `−m`, a native prescribed integer change, zero framing, iterability, global insertion/ledger for general m, framed embedded disks or DET. It produces actual disk-normal quotient coordinates and full boundary data; the later geometric and integer consumers remain explicit.

Eight directly named current source/object/successful-receipt/log bindings are in `SOURCE_PINS.json`. The target's exact bytes and bounded official compiler receipt are in `TARGET_FREEZE.json`. No foreign source/object was rebuilt or edited.
