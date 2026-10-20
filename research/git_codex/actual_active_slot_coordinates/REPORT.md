# Actual active signed-slot affine coordinates

Status: author-compiled candidate, ready for the actual foot-chart pullback consumer. The two mathematical modules passed official Lean 4.35.0 compilation with empty final logs; the single Audit001 passed all 78 owned declarations and the standard-three/safety gate. This is not an independent acceptance claim.

## Exact result

Namespace `Poincare4D.SignedSlotCoordinates` provides a genuine global homeomorphism

`coordinates f hf sign offset hsign : (S → ℝ) ≃ₜ ((A → ℝ) × (Inactive f → ℝ))`.

Here `Inactive f = {j : S // j ∉ Set.range f}`, `hf` is slot injectivity, and `hsign` proves `sign a * sign a = 1`. The forward active coordinate is exactly `sign a * x (f a) + offset a`; the inactive coordinate is exactly `x j.val`. The inverse writes the unique active slot using `sign a * (y.active a - offset a)` and copies unused original slots. Both inverse laws and continuity in both directions are proved. The theorem `coordinates_affine` proves preservation of every real affine combination `u • x + (1-u) • y`, so affinity is proved, not inferred from the existence of an arbitrary homeomorphism. No finiteness or nonempty assumption is needed by this helper.

Namespace `Poincare4D.ActualActiveSlotCoordinates` specializes this to the actual previously chosen active constraints:

- `Active r z₀ = {j : ActiveFoot.Index // j ∈ ActiveFoot.active r z₀}`.
- `activeSlot r z₀ a = ActiveFoot.slot a.val` in `Fin 4`.
- `InactiveSlots r z₀` is the actual complement of that slot range.
- `coordinates r hr z₀ : (Fin 4 → ℝ) ≃ₜ ((Active r z₀ → ℝ) × (InactiveSlots r z₀ → ℝ))`, where `hr : 0 < r` internally supplies `ActiveFoot.active_slot_injective r hr z₀`.

The actual coefficients are `+1` for a positive normal or roof constraint and `-1` for a negative normal constraint. Offsets are `-r` on normal constraints and `-1/2` on the roof. The actual sign-square proof is internal. Thus the seven named inequalities are never treated as seven independent real dimensions. The construction works also for an empty active set; a later concave straightener may independently require nonemptiness.

## Actual real packing and clock laws

`realPackHomeomorph : ((Fin 3 → ℝ) × ℝ) ≃ₜ (Fin 4 → ℝ)` is the genuine global real coordinate homeomorphism with forward `Fin.snoc` and inverse `x ↦ (Fin.init x, x (Fin.last 3))`. The evaluation lemmas `realPack_normal` and `realPack_clock` are exact.

`parameterSlots z` reads the original three normal coordinates and native real clock of an `ArcEndParameters` point, while its separate time coordinate is left for the consumer. It is not a homeomorphism from the entire native domain to real four-space. The actual coordinate law is

`coordinates_parameter_active r hr z₀ z a :`
`(coordinates r hr z₀ (parameterSlots z)).1 a = ActiveFoot.value r z a.val`.

This is precisely `v_i-r`, `-v_i-r`, or `nativeclock-1/2`, with no renamed/replaced constraint. `coordinates_inactive` preserves every unused original slot pointwise; `coordinates_symm_inactive` proves the inverse reconstruction law.

When the roof is inactive, `clock_not_in_range` proves the original slot `3` is in the complement. `inactiveClock r z₀ hroof` names that actual inactive slot. The compiled laws are

`coordinates_clock r hr z₀ z hroof :`
`(coordinates r hr z₀ (parameterSlots z)).2 (inactiveClock r z₀ hroof) = (z.2 : ℝ)`,

and, for arbitrary output data `y`,

`coordinates_symm_clock r hr z₀ hroof y :`
`(coordinates r hr z₀).symm y 3 = y.2 (inactiveClock r z₀ hroof)`.

`physical_zero_clock_inactive` derives inactivity of the roof slot at a native clock-zero point using the existing actual constraint theorem. These are coordinate laws; no new theorem identifying an arbitrary chart's parameter zero with a literal physical end of W is asserted here. If the roof is active, its real clock can change through the active coordinate; the pre-existing active-roof theorem gives original clock `1/2` in the native interior. The downstream author owns the genuine open native restriction/pullback.

## Provenance and validation

The exact dependency is the frozen four-source actual foot-corner checkpoint at full commit `0a93e60b4ac5a46bc8d30c022df3746884311d03`. In particular `ActualActiveFootConstraints.lean` has SHA-256 `12e63108a341badd29918422020fa290fc2e4c25e2dd758b790455eecd9a15cd`. This packet imports its compiled object and does not modify or rebuild it. The existing finite concave/min-max straightener and actual Aplus pullback are not duplicated.

Successful final receipts are SignedSlotCoordinates003, ActualActiveSlotCoordinates003 and Audit001. All source-before/source-after, log, environment and object hashes match current files; exact commands and hashes are frozen in successful-receipts.json. The one audit scans module ownership with exporting disabled, including private and generated/internal declarations, collects transitive axioms and rejects owned axioms, unsafe, partial and implementedBy declarations. Counts are 20 generic + 58 actual = 78 owned, with 14 private and 41 internal/generated (categories can overlap), permitting only propext, Classical.choice and Quot.sound.

Failed compile receipts001/002 of each mathematical module remain preserved. Generic repairs were an explicit Real import, continuity composition reduction, and modern conditional-lemma names; actual repairs were explicit constant-family Fin.snoc type arguments and subtraction normalization. They did not alter the mathematical specification. No test/certificate, inverse or desired-affinity premise was added to the actual producer.

source-manifest.json binds the three Lean sources. host-files.txt is the exact administrative commit allowlist, excluding objects/caches. Root owns Git/index/Engine operations and final commit/acceptance binding. No rounding, C∞ rounding, ambient isotopy, complete Aplus pullback, full exchange, DET or product claim is made by this packet.
