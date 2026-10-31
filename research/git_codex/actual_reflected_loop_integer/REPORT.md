# Actual reflected source-marker integer: author complete

Task: `CX-ACTUAL-REFLECTED-LOOP-INTEGER-20261101`. Exclusive author scope `research/git_codex/actual_reflected_loop_integer`, codex-desk. This is a new author packet; the author's earlier independent39 review is a separate completed task. Root owns host commits and acceptance. No other proof scope or frozen checkpoint was changed.

## Exact result

`ReflectedLoopIntegerTarget.lean` defines the literal punctured loop

```
reflectedNormalizedLoop c u
  = conjugate (normalizedValue (c (conjugateCircle u)))
normalizedValue z = z.val / (norm z.val : Complex).
```

Continuity and nonzero are proved from the actual old phase map and complex conjugation. No replacement loop with a desired integer is chosen. The exact raw compiled successfully before Core and was host-frozen at `7bcf255d3934425d2ebd34cb20b0e2b3c24712b5`; its source is unchanged.

The final actual supplier is

```
Poincare4D.ActualReflectedLoopInteger.reflectedLoopIntegerTarget_holds
  : reflectedLoopIntegerTarget
```

For every actual c and every old `D : IntegerLoopData c`, it supplies a genuine `E : IntegerLoopData (reflectedNormalizedLoop c)` with **E.value = D.value**. Core proves the stronger statement `reflected_value` for every genuine E on that literal loop. It also proves

```
integerWinding (reflectedNormalizedLoop c) = integerWinding c.
```

These integers are the existing actual covering-lift endpoint integers, not a logical nullity indicator.

## Real phase/lift calculation

The proof supplies the genuine real continuous argument

```
f(t) = -D.argument(unitInterval.symm t),
unitInterval.symm t = 1 - t.
```

`circleParameter_reverse` proves on the literal original circle parameter that parameter(1-t) is its complex conjugate. The proof uses the actual `Circle.exp` formula, subtraction, and its true 2pi period, so endpoints and the unit-argument reversal are handled correctly.

`exp_negative_argument` uses the real complex exponential-conjugation identity. `normalized_reflected` proves the new output already has norm one and that normalizing it again does not change its value. Together with the old `D.lift_phase`, this proves the exact all-t phase equation for f and the literal reflected loop.

Its endpoints are **f(0) = -D.argument(1)** and **f(1) = -D.argument(0)**. The original initial argument is not assumed to be zero; the reversed endpoint is the correct initial phase modulo the period. Hence

```
f(1) - f(0) = D.argument(1) - D.argument(0).
```

The new package's actual `lift_independent` identifies this displacement with its own real argument displacement. The old and new endpoint laws, cancellation of nonzero 2pi and injectivity of the integer cast give E.value = D.value. A second lift-independence comparison with `realArgument c` gives `loopData_value_eq_integerWinding`, from which canonical integer preservation follows. No new covering theory, winding stub, arbitrary successful zero bound or nullhomotopy assumption is introduced.

## Actual consumer

Root's fixed marker producer `68dd69f0b49a26b08b916342521768154b3ea5fb` proves that the current model source unit marker is

```
conjugate(normalized(D.reading(conjugate(phi)))).
```

Instantiate this packet with the actual continuous punctured loop `c = D.reading` and any genuine old integer package on that reading. The new exact supplier computes the source marker integer as that old package's value. Both the original source conjugation and target conjugation survive: their two sign changes cancel. **They do not make the integer zero.** This is the precise consumer for the current actual marked-cut source marker, not an unrelated wrapper.

No identification of the chosen marking with a prescribed Whitney frame is supplied here. Proving the actual old value zero, or a geometrically valid prescribed-framing repair, remains a separate task. The full original theorem is still unproved.

## Official compilation and evidence

Final official Lean4.35 modules, all ZERO and zero-warning:

| Module | Final successful receipt |
|---|---|
| ReflectedLoopIntegerTarget | `build/ReflectedLoopIntegerTarget-001.json` |
| ReflectedLoopIntegerCore | `build/ReflectedLoopIntegerCore-003.json` |
| ReflectedLoopIntegerMain | `build/ReflectedLoopIntegerMain-001.json` |
| AuditReflectedLoopInteger | `build/AuditReflectedLoopInteger-001.json` |

Actual full-owned gate: **ALL16 / private0 / generated3 / closure21803 / std3**, 16 actual named suppliers and one exact frozen raw. The closure roots include both the raw producer and the canonical winding theorem. Every owned declaration, including generated proof declarations, is checked for standard axioms only and against axioms, unsafe/partial declarations and implementedBy substitutions. Supplier traversal includes actual values and types, requiring the literal phase/argument/endpoint helpers, old genuine lift-independence suppliers and complex exponential conjugation.

`environment/verify_receipts.py` actually passed `PASS4ZERO ALL16 private0 generated3 closure21803 std3`. It binds current source, before/after hashes, archived source, logs, wrapper, environment archives/current bytes and first effective objects. It checks the raw against the host-frozen Git blob and binds five fixed modern source/snapshot/success/object providers: the four existing integer-framing modules at `c2daa40f1ed66b272249af0d8fc0156f51ff9ae3`, and the actual marker Target at `68dd69f0`. Those providers were reused without modification or rebuild.

The environment is the actual marker environment with only this scope's exact owned object prefix prepended. Explicit aliases and the official finite guards are unchanged: **240 seconds / 8 GiB / 8,000,000 heartbeats**. Legacy inherited environment metadata is not a new assignment or raw freeze; the current task and exact raw are recorded in this report and VERIFICATION.

Core001 and Core002 are preserved ordinary compiler failures at the `star` versus `starRingEnd` exponential-conjugation API expression. Core003 uses the correct existing API and passes; no mathematical goal, frozen raw, provider or guard was changed. Failed attempts are not final objects or proof evidence. The final audit ran under its original finite watchdog; the actually observed running Lean PID was 93727, and its successful receipt records completion.

The packet is complete as an **author-compiled candidate**, with independent semantic acceptance still pending. Only this new scope was written, no commits or models were started, and root may host the exact proof/handoff bytes. The author releases its writer scope after this handoff and does not start a successor without a fresh exact contract.
