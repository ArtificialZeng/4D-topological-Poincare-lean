# RECEIPT — CL-NATIVE-GOOD-WIDTH-NUMERICS (packet `49d13afb51078c4bbd3cc3012a42b140d2f27037`; setup `278a734c7`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `c35f3721c`.
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING.
- **Parent.** Full fourteen-field `nativeGoodCancelConstsTarget` is NOT proved by this phase; it stays OPEN.
- **Original theorem.** NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| DS194 `NativeSmallFullCancelConstsTargets.nativeSmallFullCancelConstsTarget_proof` | `21b50022e3873ec2978211865128884150e56703` | actual full constants with `K.δ' < R` on the SAME C |
| Codex `FullConstsDeltaShrink.shrink` | `3e104100` (PROVENANCE pin) | final δ shrink retaining δ′/τ, hdB/hcone |
| canonical definitions `upperEps`, `lowerEps`, `bufferEta`, `CanonicalBufferCone.nu_eq` | fixed canonical sources | G6 positivity, `uB²`, `νm²` |
| literal assembled-field definitions (`pK`, `qK`, `pushCarrier`, `carrier`, middle `carrier`/`ζ`/`orientedTube`, `uB`, `ρB`) | fixed canonical sources | carrier inclusion, K-independence |

- **Not redone.** DS194, the normalized cone, hdB and DS195 sign geometry. DS195 is NOT imported in this phase.
- **Exact target.** `source/NativeGoodWidthNumericTarget.lean`, sha256
  `8dbe8918d875e2c58acaf4106604d1cbf9fcaa837a372cd3acc3910e25cd7517`. It is unchanged since setup `278a734c7`
  (root build `NativeGoodWidthNumericTarget-001`, official435).

## Runtime

- Official Lean 4.35.0.
- Root `environment/build.py` (`7fdfd9d03e0a5347…`) and `environment/environment.json` (`1c8b6749d1cad529…`), unchanged
  since setup.
- No dependency rebuild.
- Self-watchdog: every build ≤ 13 s, peak RSS < 4.1 GB.

## Source and every attempt (all kept under `build/`)

| build | exit | what happened |
|---|---|---|
| `NativeGoodWidthNumeric-001` | 1 | DS194 proof carries implicit `p q` before its unfolded statement; fixed by `(p := p) (q := q)` |
| `NativeGoodWidthNumeric-002` | 0 | numeric terminal only; one unused-`unfold` lint, removed |
| `NativeGoodWidthNumeric-003` | 1 | added helpers; `hε` not included in `νm_sq` (section variable), so its arguments shifted |
| `NativeGoodWidthNumeric-004` | 1 | `include hε in` placed after the doc comment (parse error) |
| `NativeGoodWidthNumeric-005` | 0 | FINAL, empty-warning log; source sha256 `3ce8cc16a0b58c23abd8aaa49d637a664305fa1bcce8606a7563192b57df5207` |
| `GateNGWN-001` | 0 | gate, first run; source sha256 `94525393dece11ae5836ed37e98fa19c6352edf507d240826c6b15e468862fe1` |

The oleans are not committed: `NativeGoodWidthNumeric.olean` sha256
`f871a6ff5c588c574f037afa51fa34e9de9e62fd68f6143ffba0d4c6b68aa560`, `GateNGWN.olean` sha256
`46724e28d51da2c6a8bad54b22b0fee74a855f93cb9edf38699b7713993d2a75`.

## Gate (`build/GateNGWN-001.log`)

- All-owned and module-indexed, including private and generated declarations. It throws on a non-std3 axiom, an owned
  axiom, and an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativeGoodWidthNumeric 27`, `MODULE NativeGoodWidthNumericTarget 8`,
  `MODULE NativeGoodCancelConstsTarget 37` (frozen parent, safety only), `COUNT 72`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives std3 only for the terminal, `carrier_subset_of_le` and `exists_final_shrink`.
- An independent exact `example` re-proves the target, with the explicit `T2Space` binder. The full type is printed.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

**Terminal.** `GoodWidthNumeric.nativeGoodWidthNumericTarget_holds [T2Space P]` proves EXACTLY
`GoodWidthNumericTargets.nativeGoodWidthNumericTarget`.

- **Statement.** For arbitrary `δ'' > 0` and `rCarrier > 0`, it gives an actual
  `K : NativeFullCancelConsts C.data C.σ ε` on the SAME C with:
  - `K.δ' < δ''` and `K.δ' ≤ rCarrier`;
  - `8 K.δ'² ≤ ε` and `K.δ'² ≤ ε/16`;
  - `K.δ'² ≤ 21(2ε − r_q₀²)(2ν − η)/(384ε)`.
- **Proof.**
  - `G6 > 0`. `hchart q` gives `r_q₀² < 2ε`. From `C.nu_eq`, `ν = upperEps`. From the literal `bufferEta`,
    `η ≤ (upperEps − r_q₀²/2)/2`, so `2ν − η > 0` (`two_nu_sub_eta_pos`, `g6_pos`).
  - DS194 is called with `R = min δ'' (min rCarrier (min (√ε/4) (√G6)))`. The bounds follow from `0 < K.δ' < R`.
  - No τ bound beyond `K.hτ1` is used.

**Helpers for the final assembly** (proved, not claimed as Good):

- **K-independence (all `rfl`).**
  - `middle_zeta_indep`, `middle_orientedTube_indep`, `uB_indep`, `ρB_indep`.
  - The literal characterisations `pK_eq`, `qK_eq` and `middle_carrier_eq`. The last is the closed middle flow tube,
    which depends on K only through `δ'`.
- **Monotonicity.** `pSupportRegion_mono` and `qSupportRegion_mono` in δ.
- **`carrier_subset_of_le`.** If `K.δ ≤ K₁.δ`, `K.τ = K₁.τ` and `K.δ' = K₁.δ'`, then the ENTIRE actual carrier of `K`
  is inside that of `K₁`. This is proved from the literal definitions; no subset or avoidance input.
- **Arithmetic.** `uB_sq`, `νm_sq`, `νMax_sq`, `νMax_pos`, `g6_arith` (reference G6 re-proved on reals) and
  `hδq_of_bounds`.
- **`exists_final_shrink`.**
  - Inputs: K₁ with the numeric width bounds, the actual `mζ` statement for K₁ (restricted to `‖ζ‖ ≤ K₁.δ'`), and
    the actual whole-carrier escape family `(ρ₁, T₂, harm₁)` for K₁.
  - Construction: the existing shrink producer at
    `δ = min (min K₁.δ (mζ/2)) (min (√R6/4) (ρ₁²/(4 νMax₁)))`.
  - Output: final K with the same δ′/τ and the Good fields `hζmin` (unrestricted, by the two-case argument), `hδq`,
    whole-carrier `harm` (transported by `carrier_subset_of_le`) and `hδarm`.

Not claimed: the fourteen-field Good, hHσ/hLσ assembly, new-field escape, cancellation, Whitney/DET, a product, or Freedman.
