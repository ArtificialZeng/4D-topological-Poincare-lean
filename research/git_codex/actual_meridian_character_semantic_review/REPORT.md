# Independent semantic review: actual meridian character

**Decision: PASS for the exact two-module meridian-character / infinite-order milestone.** No concrete semantic defect was found. The character is constructed from the real global detector on the same original punctured boundary, its actual same-basepoint meridian is computed to the standard positive loop, and integer powers are then proved injective in that actual based fundamental group.

Fixed candidate supplied by root: `8ed7eb7f0e533fccc118679359cb0d2aeb2b168d`. The two mathematical files are `ActualMeridianDetector.lean` and `ActualMeridianCharacter.lean`. Their hashes were checked before reading and again at finalization against `build/READY_MERIDIAN.json`; both match. That manifest's SHA256 is `946e8a29beedc5f5263e87d6899c231d530cfc4bad68854d86c200f7956f4e88`. No Git operation was used to verify the root-supplied commit identity.

This review reuses the independently reviewed six-module actual global-detector baseline (`1ab1c108b21ea26018c5890e7304d01e8f528bf1`, predecessor `d57769cb7dc2b52d56779efe181d5724f9dd03ae`). Its report and six mathematical sources were not changed or re-audited. Only pointed original circle-rotation, based-fundamental-group map and native winding definitions were inspected. No build, full-library review, Git/state/UI/model call or proof-source edit was performed. Only this new report directory was written.

Existing official Lean 4.35.0 author receipts are reused: `ActualMeridianDetector-003` and `ActualMeridianCharacter-005` report exit 0 with empty logs; `AuditMeridian-001` covers 31 newly owned declarations (22+9), including private/generated names, with transitive axioms only `propext`, `Classical.choice`, `Quot.sound` and rejection of owned axiom/unsafe/partial/implementedBy. This is reused author evidence, not a fresh reviewer compilation or combined gate over the old six modules.

## Exact result and actual scope

All new terminal declarations have exactly `s : Bool`, and where relevant `j : ℤ`, as parameters. `oneSign s : Fin 1 → Bool` retains the original one-kink sign. The real source group is

```lean
MeridianGroup s =
  FundamentalGroup (Exterior (oneSign s)) (peripheralBase (oneSign s))
```

where the already reviewed `Exterior` is the original `FiniteKinkBoundary.BoundarySpace` with only the original outer attaching-core range deleted. The element is exactly `FundamentalGroup.fromPath ⟦meridianLoop (oneSign s)⟧`, not a surrogate generator.

The new homomorphism `meridianCharacter s : MeridianGroup s →* Multiplicative ℤ` has actual value `Multiplicative.ofAdd 1` on that element. It maps every integer power to `Multiplicative.ofAdd j`, so `j ↦ meridianElement s ^ j` is injective and `meridianElement s ^ j = 1 ↔ j=0`. Complete types and the actual definitions are in `exact-types.txt`.

This proves infinite order in the actual **based π₁**, for **n=1 and both signs**. There is no exported abelianization/peripheral-longitude theorem in this two-module checkpoint.

## Source-grounded checks

1. **Real original meridian and common basepoint — PASS.** The new code consumes the existing actual `meridianMap`, `meridianLoop`, `outerPunctured` and `peripheralBase`. In the previously reviewed supplier, the angular base is fixed at zero and the positive nonzero complex normal is rotated by exponent 1; both loops share the original peripheral basepoint. `wholeDetector_meridianLoop` retains the actual loop's original endpoint casts (`ActualMeridianDetector.lean:39–44`). No new fake space, path or basepoint is introduced.

2. **Pointwise evaluation comes from the global map, not an assumed degree — PASS.** `wholeDetector_outer_fixedBase` uses the already proved **global** outside restriction on the literal `outerOutsideLift` (`ActualMeridianDetector.lean:15–22`). The base factor consists of the two actual outside port phases at the same fixed outer base coordinate. It is independent of the varying normal coordinate. The positive normal has unit phase, giving `wholeDetector_base` (`:24–28`). The original rotation identity `normalPhase_rotatedNormal` at exponent 1 then gives the exact formula `D(meridianMap θ)=phaseCoordinate θ * D(base)` for every circle parameter, and hence every point of the actual loop (`:30–44`). This works for each sign without a degree or meridian-detection input.

3. **Normalization is genuine and avoids a hidden target-basepoint assumption — PASS.** `basedDetectorCircle s x` is `D(x)/D(base)`, a continuous circle-valued function with base value 1 (`ActualMeridianDetector.lean:46–54`). A Circle element is a group unit, so division here is valid without a separate nonzero certificate. The proof does not assume the original detector's base value already equals 1, nor compute away its sign-dependent outside factors. The actual meridian formula cancels this exact base factor pointwise (`:56–67`).

4. **The target circle coordinate is the actual continuous homeomorphism — PASS.** `basedDetectorAngle` composes with `FiniteOuterTorusTwist.phaseCoordinate.symm : Circle → loopCircle` (`ActualMeridianDetector.lean:69–70`). The original `phaseCoordinate` is exactly `AddCircle.homeomorphCircle one_ne_zero` (`FiniteOuterTorusTwist.lean:45`); it is a homeomorphism to `AddCircle 1`, not a discontinuous real principal argument. Its original zero formula gives the proved target base value 0 (`ActualMeridianDetector.lean:72–78`). The normalized meridian is mapped pointwise to its original circle parameter (`:80–88`).

5. **The actual based path is exactly the standard positive loop — PASS.** `meridianDetectedLoop` maps the same original `meridianLoop` by the actual continuous based map, then casts only by the proved equality `basedDetectorAngle_base` (`ActualMeridianDetector.lean:90–92`). The cast direction is correct: the new endpoint 0 equals the old mapped endpoint by the symmetric base equality. `meridianDetectedLoop_eq_standard` uses path extensionality and the pointwise evaluation to prove literal path equality (`:94–99`), not only equality of winding numbers or a free homotopy.

6. **Based fundamental-group functor is used with the correct endpoint convention — PASS.** `MeridianGroup` and `meridianElement` use the real source space and actual loop (`ActualMeridianCharacter.lean:15–19`). `FundamentalGroup.mapOfEq` is supplied the actual equality `f(base)=0`; its library formula casts the mapped homotopy-class path by the symmetric equality at both endpoints (`Mathlib/.../FundamentalGroup.lean:79–86`). Thus the rewrite to `meridianDetectedLoop` in `basedDetectorAngle_map_meridian` is exact (`ActualMeridianCharacter.lean:21–26`). It does not silently change basepoint via an unproved path.

7. **Native winding isomorphism and sign convention match — PASS.** `meridianCharacter` is explicitly the composition of that real induced group homomorphism with Mathlib's `AddCircle.windingNumberIso` at target basepoint zero (`ActualMeridianCharacter.lean:28–32`). The period is 1, and its positive-period `Fact` is constructed by `zero_lt_one` (`:13`), not an external hypothesis. Mathlib's exact type is `FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ` (`FundamentalGroupCircle.lean:44–57`). The original `baseCircleLoop` is definitionally `AddCircle.zsmulLoop 1 0 1` (`PuncturedNormalWinding.lean:113`). Mathlib proves that loop's native winding is `1` (`FundamentalGroupCircle.lean:74–78`), so `meridianCharacter_meridian` computes **positive** `Multiplicative.ofAdd 1` (`ActualMeridianCharacter.lean:34–44`). No new Circle-π₁ theorem, orientation convention or assumed positive degree replaces this calculation.

8. **All integer powers and infinite order follow correctly — PASS.** `meridianCharacter_zpow` uses the homomorphism's `map_zpow`, the computed meridian value, and the standard conversion of multiplicative integer powers to additive integer scalar multiplication (`ActualMeridianCharacter.lean:46–50`). It covers negative and zero exponents as well as positive ones. Equal powers of the actual meridian therefore give equal `ofAdd` integers after applying the constructed character; applying `Multiplicative.toAdd` proves equality of the exponents (`:52–59`). This does not assume the character is injective on the entire source group. The final equality-to-one iff is exactly the integer-power injection applied to exponent zero (`:61–68`).

## Acceptance boundary

The new result is a constructed character and infinite-order statement for this actual meridian in the actual one-kink boundary-knot exterior π₁, for each Boolean plumbing sign. It depends on the already accepted concrete global detector, rather than treating any outside/local candidate as global.

No longitude relation, exported abelianization statement, preferred-framing identification, arbitrary-parent boundary invariance, raw full-trace no-go, Casson-handle standardness or original Freedman/Poincare completion is supplied or inferred. The original theorem remains incomplete and unsubmitted.

Independent internal AI semantics: **PASS**. Human expert: **NOT_REVIEWED**. Integration acceptance remains separate.

Absolute roots: the two new sources are under `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/preferred_framing_trace_obligation/source/`. Pointed Mathlib source root is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/`; project circle definitions are under `/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/`.
