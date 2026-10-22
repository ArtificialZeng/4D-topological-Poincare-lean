# Actual interval argument lift — scoped proof PASS

For every continuous path `ell : C(unitInterval, Punctured)`, the frozen raw target now produces a continuous real argument `alpha` satisfying `Complex.exp ((alpha t : ℂ) * Complex.I) = normalizedValue (ell t)` for every original parameter `t`. No lift, successful argument, nullhomotopy, or winding value is an input.

`IntervalArgumentTarget-001` compiled before the core was authored; `TARGET_FREEZE.json` records that the core did not exist. The frozen target bytes remain unchanged. `IntervalArgumentCore-001`, the literal expanded `IntervalArgumentConsumer-001`, and `AuditIntervalArgument-001` all actually compiled with official Lean 4.35.0. Four attempts, four successes, zero warnings. All four source/object/log/snapshot/environment/wrapper bindings were checked against the actual receipts.

## Construction and exact meaning

The original path is normalized to `phase`, mapped through the existing `circleParameterInverse` to the period-one circle `Turns`, and lifted by `AddCircle.isCoveringMap_coe (1 : ℝ)` using the actual covering theorem `liftPath`. Surjectivity supplies an initial real preimage. Multiplication by `2*pi` gives radians. `liftPath_lifts` and the actual circle homeomorphism prove the exact original-path phase formula.

For any valid continuous argument of a path with equal endpoints, `argument_endpoint_integral` derives an integer endpoint displacement using the actual kernel of complex exponential. Literal endpoint values one also give literal endpoint exponentials one. The chosen argument is not asserted to start at zero; that normalization is unnecessary for the displacement results.

For an existing circle loop, `circle_winding_from_argument` combines the supplier's `realArgument_independent` and `realArgument_endpoint`. `circle_winding_eq_neg_of_displacements` proves opposite winding integers from actual phase identities and opposite argument displacements. These phase/displacement assumptions are explicit in this comparison lemma and are not assumptions of the path-lift producer. Identifying the physical whole-circle and rectangle paths is downstream work.

## Import and API

Import `IntervalArgumentCore`; namespace `Poincare4D.ActualIntervalArgumentLift`. Prepend this scope's `objects` directory to the existing coherent environment.

- `intervalArgument ell : C(unitInterval, ℝ)` — actual produced lift in radians.
- `intervalArgument_phase ell t` — exact phase identity.
- `intervalArgumentLiftTarget_holds` — frozen universal raw target.
- `argument_endpoint_integral ell alpha ha he` — equal endpoints imply displacement `2*pi*n` for some integer `n`.
- `intervalArgument_unit_endpoints ell h0 h1` — both endpoint exponentials are one.
- `circle_winding_from_argument c alpha ha` — displacement equals `2*pi*integerWinding c`.
- `circle_winding_eq_neg_of_displacements c d alpha beta ha hb hdisp` — opposite integer windings.

`IntervalArgumentConsumer` supplies the literal expanded raw consumer and the same-path unit-endpoint existential consumer.

## Evidence and boundary

`AuditIntervalArgument-001.log` records exact frozen main/expanded type equality and checks all 22 owned mathematical declarations across Target (2), Core (18), Consumer (2), including 5 internal and 0 private declarations. Only `propext`, `Classical.choice`, `Quot.sound` are permitted; new axioms, unsafe/partial definitions, and `implementedBy` are rejected. The audit source is `run_cmd` only and introduces no mathematical declarations. The accepted peak sampled RSS was 4,407,328,768 bytes, under the 5 GiB cap; each compile had a 240-second watchdog.

`SUPPLIER_PINS.json` checks only the two named, first-resolved supplier sources/objects and matching successful receipts: `PuncturedWinding-002` and `CircleLiftWinding-003`. The existing coherent dependency environment is reused. No dependency recompilation or whole-bank rehash was performed. This is a proof packet, not an independent review of the full inherited library.

`RECEIPTS.json`, `FINAL_VERIFICATION.json`, `ACTUAL_VERSION.json`, and the build snapshots bind the accepted evidence. `MANIFEST.json` excludes itself and `host_commit_files.json` to avoid self-reference; the latter inventories all intended Git files, including these administrative files. Objects remain local and their hashes are recorded in receipts.

The actual whole-circle/rectangle phase and parameter identifications, relative Euler excision, prescribed framing and integer vanishing remain outside this packet. No Casson theorem, Whitney move, DET, or full Freedman conclusion is claimed. Human original-Freedman semantic certification: NOT_REVIEWED.
