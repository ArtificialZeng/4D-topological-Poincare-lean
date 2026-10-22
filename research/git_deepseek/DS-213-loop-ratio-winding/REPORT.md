# DS-213-LOOP-RATIO-WINDING — author report

## Status at authoring time

The exact frozen obligation in `LoopRatioTarget.lean` was proved in
`LoopRatioCore.lean` and actually compiled, in the required order, with the frozen
official wrapper:

1. `python3 build.py LoopRatioCore` → `build/LoopRatioCore-001.json`, exit 0.
2. `python3 build.py LoopRatioConsumers` → `build/LoopRatioConsumers-001.json`, exit 0.
3. `python3 build.py AuditLoopRatio` → `build/AuditLoopRatio-001.json`, exit 0.

All three accepted logs are empty of warnings (`warning:` count 0), and each receipt
binds the current source, source snapshot, immutable environment and produced object
by SHA-256. The inherited `build/LoopRatioTarget-001.json` remains the successful
frozen-target receipt; `LoopRatioTarget.lean` was not recompiled or modified. This
report is written immediately before `finalize.py`; the generated
`FINAL_VERIFICATION.json` and `READY_FOR_COMMIT.json` are the authoritative
finalization records.

## Exact theorem

Namespace `Poincare4D.ActualLoopRatioWinding`:

```lean
theorem loopRatioWindingTarget_holds : loopRatioWindingTarget
```

The frozen target is unchanged and keeps the original pointwise complex division
`loopQuotient c' c` and the original chosen-lift `integerWinding`. Its five raw
clauses remain literal:

1. `(loopQuotient c' c u).val = (c' u).val / (c u).val` for every `u`;
2. `integerWinding (loopQuotient c' c) = integerWinding c' - integerWinding c`;
3. `loopQuotient c c = unitLoop`;
4. `integerWinding (ContinuousMap.const Circle a) = 0` for every nonzero `a`;
5. `c' u = c u → (loopQuotient c' c u).val = 1`.

No winding definition was replaced, no successful division/winding hypothesis was
added, and no target clause was weakened or assumed.

## Formal route actually used

1. The value clause is definitional: `loopQuotient` is the literal pointwise
   quotient, so the first conjunct is `rfl`.
2. The genuine continuous-map identity
   `loopProduct (loopQuotient c' c) c = c'` is proved by `ContinuousMap.ext`,
   `Subtype.ext`, and the target's actual pointwise formula; pointwise the identity is
   `(c' u).val / (c u).val * (c u).val = (c' u).val`, closed by
   `div_mul_cancel₀ _ (c u).property`. This is the actual equality of the two
   `C(Circle, Punctured)` maps, not a pointwise-only or covering-lift substitute.
3. Applying the existing exact supplier theorem
   `ActualWindingTwistAdditivity.integerWinding_loopProduct` to those two loops and
   rewriting with that equality gives
   `integerWinding c' = integerWinding (loopQuotient c' c) + integerWinding c`;
   integer linear arithmetic yields the required winding difference. No inverse loop,
   new real-argument lift, or duplicated covering-lift construction was introduced.
4. For equal loops, the quotient value is `div_self (c u).property`; extensionality of
   continuous maps and subtypes gives `loopQuotient c c = unitLoop`.
5. The nonzero-constant-loop clause directly reuses the already-proved
   `ActualFramingCoordinateNaturality.integerWinding_const`.
6. If the two loops agree at `u`, `congrArg Subtype.val` and `div_self` give quotient
   value `1` pointwise.

All helper structure is inside the single authored declaration; the only new
declaration in `LoopRatioCore` is the exact main theorem.

## Audit and safety result

`AuditLoopRatio-001` passed with:

- `COUNT 9` owned declarations: `LoopRatioTarget` 6, `LoopRatioCore` 1,
  `LoopRatioConsumers` 2;
- every owned declaration depends only on `propext`, `Classical.choice`,
  `Quot.sound`;
- no owned axiom, `unsafe`, `partial`, or `implementedBy` declaration;
- no `sorry`/`admit`/`sorryAx` in source or accepted logs;
- exact frozen-type comparison for both
  `loopRatioWindingTarget_holds` and `loopRatioWindingTarget_expanded`;
- private declarations 0 and internal generated declarations 3, all enumerated by
  module origin;
- `AUDIT_ZERO_DECLARATIONS` and both unique-safety markers present.

The frozen expanded consumer
`quotient_relative_boundary_consumer` therefore supplies the literal ratio-`1`
statement on a boundary subset where the original new/old coordinate values really
agree, together with the genuine integer winding difference.

## Limits of what was proved

This is winding algebra for the literal NEW/OLD quotient only. It does **not** prove:

- the original geometric coordinate identification;
- the prescribed section comparison;
- relative Euler excision;
- a global framing comparison;
- Casson standardness, DET, handle cancellation, or the original Poincaré
  conjecture.

Those remain separate obligations. In particular, the consumer's `E` is a
source-boundary subset where the actual loop values are equal; no geometric
unchanged-boundary identification is asserted by this task.

## Evidence and attribution

Authored only `LoopRatioCore.lean`, `REPORT.md`, and `HANDOFF.json`. The target,
expanded consumer, audit, build wrapper, finalizer, environment, pins and receipt
records were left unchanged. Codex froze the target/consumer/harness; DeepSeek
authored the quotient-loop winding proof. No commit SHA is fabricated here; the
manifest from `finalize.py` records the successful local evidence.
