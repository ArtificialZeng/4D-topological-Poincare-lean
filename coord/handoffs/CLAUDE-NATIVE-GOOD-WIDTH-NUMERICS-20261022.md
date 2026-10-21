# CLAUDE handoff — CL-NATIVE-GOOD-WIDTH-NUMERICS (packet `49d13afb51078c4bbd3cc3012a42b140d2f27037`)

**Proof commit `6f69c38cb837f43814b0796845f678ba824c83da`.** ACK `c35f3721c`.
- **Author.** Claude, the same single desktop writer. Human expert NOT_REVIEWED; independent review PENDING.
- **Scope.** `research/git_claude/native_good_cancel_consts/`.
- **Sources.** `source/NativeGoodWidthNumeric.lean` (`3ce8cc16…`), plus the unchanged frozen target
  `source/NativeGoodWidthNumericTarget.lean` (`8dbe8918…`).
- **Receipt.** `build/RECEIPT-NGWN.md`. All five builds are kept; 001, 003 and 004 failed and were fixed.
- **Gate.** `source/GateNGWN.lean`, run in `build/GateNGWN-001.log`: own 27, target 8, frozen parent 37, COUNT 72,
  std3 only, with an independent exact `example`.
- **Object.** `NativeGoodWidthNumeric.olean`, `f871a6ff…`, not committed.
- **To consume.** Use this scope's environment plus its `objects`, then `import NativeGoodWidthNumeric`.

## Terminal

**Full name.** `Poincare4D.NativeRelativeCriticalSwap.GoodWidthNumeric.nativeGoodWidthNumericTarget_holds [T2Space P]`.

**Type.** EXACTLY `GoodWidthNumericTargets.nativeGoodWidthNumericTarget`. For arbitrary `δ'' > 0` and `rCarrier > 0`,
it gives an actual same-C `K` with:
- `K.δ' < δ''` and `K.δ' ≤ rCarrier`;
- `8K.δ'² ≤ ε` and `K.δ'² ≤ ε/16`;
- the reference G6 bound.

It is DS194 at a min-ceiling. G6 positivity comes from `C.nu_eq` and the literal `bufferEta`.

## Helpers (proved; inputs to the final assembly)

- **`carrier_subset_of_le`.** The whole actual carrier is monotone in δ, with the same τ and δ′. It is proved from the
  literal `pK`/`qK`/middle-carrier definitions (`pK_eq`, `qK_eq`, `middle_carrier_eq`) and support monotonicity.
- **K-independence by `rfl`.** Of the middle `ζ`/`orientedTube`, `uB` and `ρB`.
- **`exists_final_shrink`.**
  - Takes K₁'s numeric bounds, the actual `mζ` output for K₁ and the whole-carrier escape `(ρ₁, T₂, harm₁)`.
  - Shrinks with the existing `FullConstsDeltaShrink.shrink` at the reference
    `δ = min (min K₁.δ (mζ/2)) (min (√R6/4) (ρ₁²/(4 νMax₁)))`.
  - Returns final `K` with the same δ′/τ and four Good fields: unrestricted `hζmin`, `hδq` (G6), whole-carrier
    `harm`, and `hδarm`.

## Remaining (not done here)

- Final phase CL-NATIVE-GOOD-CANCEL-CONSTS-FINAL. It assembles all fourteen fields: hHσ from DS192, hLσ from DS195
  `4b4d75c81` (published per the integration handoff), δ′′/hδ′′ε, then the calls above with mζ `e54dcbfbc` and
  full-carrier `ad9519939`.
- Not claimed: full Good (parent OPEN), escape of the new field, cancellation, Whitney/DET, a product or Freedman. The
  original goal is NOT COMPLETE.
