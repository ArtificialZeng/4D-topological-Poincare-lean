# DS-211-SOURCE-LOOP-REVERSAL — author report

## Status at authoring time

The exact frozen obligation was proved and actually compiled in the frozen scope, in the
required order:

1. `python3 build.py SourceReversalCore` → `build/SourceReversalCore-002.json`, exit 0.
2. `python3 build.py SourceReversalConsumers` → `build/SourceReversalConsumers-001.json`, exit 0.
3. `python3 build.py AuditSourceReversal` → `build/AuditSourceReversal-001.json`, exit 0.

This report was written before `finalize.py`; the mandatory final gate is executed immediately
after `REPORT.md`/`HANDOFF.json` and its generated `FINAL_VERIFICATION.json` is the authoritative
finalization record. No success claim is made here for that not-yet-run gate.

## Exact theorem

Namespace: `Poincare4D.ActualSourceLoopReversal`.

```lean
theorem sourceReversalTarget_holds : sourceReversalTarget
```

with the frozen definition

```lean
def sourceReversalTarget : Prop :=
  ∀ c : C(Circle,Punctured), integerWinding (sourceReverseLoop c) = -integerWinding c

def sourceReverseLoop (c : C(Circle,Punctured)) : C(Circle,Punctured) :=
  c.comp ⟨fun u : Circle => u⁻¹, continuous_inv⟩
```

The consumer `sourceReversalTarget_expanded` is the literal raw form
`fun u => c (u⁻¹)`; the audit verified both types are definitionally the frozen target. No target
conjugation, no redefinition of `integerWinding`/`Punctured`, no standard/based-loop weakening and
no added success hypothesis was used.

## Mathematical route actually formalized

1. `rev : C(I,I)` is genuine reverse source time: `rev t = 1 - t`, with `rev_mem` proving actual
   `I`-membership by `0 ≤ t ≤ 1`, continuity by `Continuous.subtype_mk`, and `rev_zero`/`rev_one`.
2. `circleParameter_rev` is the actual source-circle identity
   `circleParameter (((1 - t : ℝ) : Turns)) = (circleParameter ((t : ℝ) : Turns))⁻¹`.
   It reduces `(1 - t) : Turns` to `-(t : Turns)` through the real period-one quotient
   (`AddCircle.coe_sub`, `AddCircle.coe_period`/`simp` for `(1 : Turns) = 0`), then uses the literal
   `circleParameter_coe`, `Circle.exp_neg` and ring algebra on real arguments.
3. `f := (realArgument c).comp rev`. `realArgument_phase c (rev t)` together with
   `circleParameter_rev` proves `f` lifts the normalized phase of `sourceReverseLoop c`; then
   `realArgument_independent (sourceReverseLoop c) f hf` compares the genuine chosen lift with the
   reverse lift. No desired endpoint equation is assumed.
4. `f 1 - f 0 = realArgument c 0 - realArgument c 1` (the negative original displacement).
   `realArgument_endpoint` on both loops, cancellation of `2 * Real.pi ≠ 0`, `Int.cast_neg` and
   `Int.cast_injective` conclude `integerWinding (sourceReverseLoop c) = -integerWinding c`.

All helper declarations live in `SourceReversalCore.lean`; no extra Lean source was added.

## Audit / axiom result

`AuditSourceReversal-001.json` (exit 0) reports all 13 owned declaration names, including private
and generated ones, with transitive dependencies in `#{propext, Classical.choice, Quot.sound}`;
no owned axiom, `unsafe`, `partial` or `implementedBy`; audit module added zero declarations.

Markers present in the actual audit log:

- `EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS`
- `UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS`
- `AUDIT_ZERO_DECLARATIONS`
- `MODULE SourceReversalTarget 3`, `MODULE SourceReversalCore 9`, `MODULE SourceReversalConsumers 1`, `COUNT 13`

```text
'Poincare4D.ActualSourceLoopReversal.sourceReversalTarget_holds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
'Poincare4D.ActualSourceLoopReversal.sourceReversalTarget_expanded' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

## Preserved history

`build/SourceReversalCore-001.json` is the preserved failed first attempt (exit 1). Its only errors
were `linarith` failures in the membership proof generated inside `Continuous.subtype_mk` (the goal
was not beta-reduced there); the fix factored the same arithmetic into `rev_mem` and reused it. No
`sorry`/`admit`/axiom/`unsafe`/`partial`/`implementedBy` fallback was used, and the failed attempt was
not deleted or retried unchanged.

## Source hashes (current)

```text
SourceReversalTarget.lean     edd4ca01269a6151ce617a871476392bbd183e10695deb6046a1a1997779bee2
SourceReversalCore.lean       efb5c4d20d373ac06eeea15ee7125dd4eeaa5d44c2792f0f23e6129ec6264d83
SourceReversalConsumers.lean  bbec362ed52e655a23003f47443a8319c7e1ec5e2b4d38558dbcaf3653414ed3
AuditSourceReversal.lean      28c1235bda51a3a69b48a99986cfca6cf1ed0810341d4747d8d00a78635bfa2e
```

`SourceReversalTarget.lean`, both harness consumer/audit files, `build.py`, `finalize.py`,
`environment.json`, `SUPPLIER_PINS.json`, `TARGET_FREEZE.json`, `TASK.md` and `.gitignore` were not
modified by this author; the frozen close-out gate hashes them.

## Limits (not claimed)

This packet proves only the source-loop reversal sign above. It does **not** prove
`sourceFrontier` geometric orientation, a global twist insertion, a new Whitney collar, same
prescribed theta transport, relative Euler excision, zero Whitney framing, Casson standardness, DET
or the original Poincaré theorem. It assumes none of them. `integerWinding_conjugateLoop` remains a
separate target-value result and was not reproved or used as a premise. No status is claimed for
`finalize.py` here because it is run after this file, as required.
