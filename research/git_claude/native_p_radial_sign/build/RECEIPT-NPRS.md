# RECEIPT — CL-NATIVE-P-RADIAL-SIGN (packet `36673143fd4e5453cc9dd81e52ec66d6c81586ef`; setup `e44b20209`; frozen spec `ee44ff820`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `a17b60669`.
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING.
- **Original theorem.** NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| my `PAngularControl.nativePAngularControlTarget_holds` | `8894c0912` | `ρs`, the cutoff bound, weight `≤ 1/10` on the SAME C/K/G |
| Codex `PChartFlowRates.actualPVelocity` (literal) | `9567a602` | the actual p velocity |
| Codex `NativePChartRadialDefect.radialDefect`, `radialDefectRate`, `radialDefectRate_zero` | `6faf20e7` | the literal rate and the origin |
| actual full constants `K.hdB`, `K.hδδ'`, `K.hδ`, `K.hδ'` | my Good `ebb4c70ef` | `axialDefectDifferential < 0` on `0 < ‖ζ‖ < δ′` |
| my `CancelHdB.pChartZ_orth`, `CancelHdB.axialDefectDifferential_apply` | native hdB lane | `⟨y, Z⟩ = 0`; the differential in coordinates |
| my `TransverseField.Z_eq_zero_iff` | native transverse lane | `ζ = 0 ⇒ Z = 0` |
| my `PBallNonzero.pb_dot_eq_sum` | `3d06fd3f0` | `dot = Σ` |
| my `GoodWidthNumeric.bufferEta_le_upper`, `bufferEta_pos_of_chart` | `6f69c38cb` | `ν − η > 0`, `ρB² < 3ε` |
| Codex native cancel model: `modelField_index_zero`, `pPerturbationField`, `dot`/`axial` algebra, `abs_dot_le`, `morseNorm_pos`, `βp_nonneg`, `ψp_nonneg`, `lt_of_cut_ne_zero`; `ModelField.theta_pos`; middle `β′_nonneg`, `ψ′_nonneg` | fixed sources | the three-term formula and its signs |

- **Not redone.** The p rates, the scalar derivative, angular control, hdB, FullGood.
- **Exact target.** Imported from Codex `native_cancel_p_radial_sign_spec/objects` (`NativePRadialSignTarget.olean`
  `1ac24f31…`; source `9e89bde2…`). Not copied or edited.

## Runtime

- Official Lean 4.35.0.
- Root `environment/build.py` (`7e09c1dded36…`), `environment/environment.json` (`d98fe0bb1b2b…`) and `target/` are
  unchanged since setup `e44b20209`.
- No dependency rebuild. Self-watchdog: every build ≤ 11 s, peak RSS < 4.3 GB.

## Source and every attempt (all kept under `build/`)

| build | exit | what happened |
|---|---|---|
| `NativePRadialSign-001` | 1 | `nativeTransverseField` needs `NativeTransverseFieldTargets.`; deprecated `if_pos` warning |
| `NativePRadialSign-002` | 1 | `simp only [hT]` cannot match the weight's `if` (it is stated on `parameters …`, not on the let-bound `k`) |
| `NativePRadialSign-003` | 0 | FINAL; `split_ifs at` plus a defeq contradiction; the log holds only `#print axioms` (std3). Source sha256 `341fada1e745d36a5ce689c62db86b01c34a8bb3d4caf28b9d72820a0fea4b97` |
| `GateNPRS-001` | 0 | root's template copied byte-identically (`fb2cb0ab…`), first run |

The oleans are not committed: `NativePRadialSign.olean` `1e1b6ff3bef22cd7…`, `GateNPRS.olean` `3eff0c9eea44d087…`.

## Gate (`build/GateNPRS-001.log`)

- Root's unweakened template: all-owned and module-indexed, including private and generated declarations. It throws on
  a non-std3 axiom, an owned axiom, and an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativePRadialSign 10`, `MODULE NativePRadialSignTarget 8`, `COUNT 18`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives std3 only. `#print` shows the exact original target.
- An independent exact `example` re-proves the target, with the explicit `T2Space` binder.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

**Terminal.** `PRadialSign.nativePRadialSignTarget_holds [T2Space P]` proves EXACTLY
`PRadialSignTargets.nativePRadialSignTarget`.

**Statement.** On the raw data, the SAME `C`, `K` and the explicit `G`, with `k = parameters C K …`, there is `ρs`
(from the angular theorem) with:
- `ρA ≤ ρs < ρB`;
- `ψp ≥ 9/10` on `N ≤ ρs`;
- for every `y` with `N(y) ≤ ρs`, or with `ρs ≤ N(y) ≤ ρB` and `τ²/4 ≤ axialDefect`:
  - `pReversalWeight k y ≤ 1/10`;
  - the literal `radialDefectRate e₁ y (actualPVelocity k y) ≤ 0`;
  - `rate = 0 ⇒ radialDefect e₁ y = 0`.

Nothing is excluded: the origin, the axes and the closed angular region are all covered.

**Route.**
- **Linearity of the rate.** `rate_add`, `rate_smul`, `rate_neg`, `rate_zero_vel`.
- **Three explicit rates.** `rate_self = 2N(N − A)`, `rate_axis = −(N − A)²/N`, and `rate_orth = −axial(Z)·N` for
  `⟨y, Z⟩ = 0`.
- **The velocity.** `modelField 0 = −θy` and `pModel = (m′βpψp)e₁`. In the oriented tube there are also the reversal
  term `(2w)(−modelField)` and the transverse term `z·pChartZ`.
- **The formula.** `rate = −2(1 − 2w)θN(N − A) − c(N − A)²/N − z·axial(Z)·N`. Outside the tube, `w = z = 0`.
- **Sign of the transverse term.**
  - `z = 2·lam·β′ψ′ ≥ 0`, using `lam = 1/(ν − η) + 1 > 0`.
  - The literal `β′ ≠ 0` gives `‖ζ‖ < δ′`.
  - If `ζ = 0`, then `Z = 0`.
  - Otherwise the actual `K.hdB` (tube identified via `C.lo_eq`/`hi_eq`, `N² < 3ε`) with `⟨y, Z⟩ = 0` gives
    `axial Z > 0`.
- **Conclusion.** Cauchy–Schwarz gives `A ≤ N`, and `w ≤ 1/10`. `sign_of_formula` then gives `rate ≤ 0`, and
  `rate = 0 ⇒ N = A ⇒ radialDefect = N² − A·N = 0`.

## Not claimed

The finite exit of the p inner-angular region (reference 1784), the p escape, q-side work, cancellation, a product, DET
or Freedman.
