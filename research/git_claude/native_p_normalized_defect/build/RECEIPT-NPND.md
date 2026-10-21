# RECEIPT — CL-NATIVE-P-NORMALIZED-DEFECT (packet `ec37216506cae0faf9d8a4f78d6b0e82de31e121`; setup `c50355d13`; frozen spec `cab196a3b`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `e21edd27f`.
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING.
- **Original theorem.** NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| Codex `PChartFlowRates.actualPVelocity` (literal), `PChartFlowRates.coordinate_rate` | `9567a602` | the velocity; CP2 chart coordinate derivative |
| Codex cancel model: `axialDefectDeriv` (CLM), `axialDefectDeriv_self`, `axialDefectDeriv_e₁`, `perpSq_nonneg`, `hasFDerivAt_axialDefect`, `modelField_index_zero`, `morseNorm_pos`, `βp_nonneg`, `ψp_nonneg`, `lt_of_cut_ne_zero` | native port | CLM expansion and signs |
| actual `K.hdB`, `K.hδδ'`, `K.hδ`, `K.hδ'` | full constants (no Good) | `D Z < 0` on `0 < ‖ζ‖ < δ′` |
| my `PBallNonzero.pb_defect_eq` | `3d06fd3f0` | `axialDefectDeriv = axialDefectDifferential` |
| my `TransverseField.Z_eq_zero_iff` | native transverse lane | `ζ = 0 ⇒ Z = 0` |
| my `GoodWidthNumeric.bufferEta_le_upper` | `6f69c38cb` | `lam > 0` |
| canonical `C.rhoA_eq`/`rhoB_eq`/`lo_eq`/`hi_eq`/`gamma_eq`/`nu_eq`/`e₁_unit`/`e₁_eq` | fixed sources | literal constants and tube identification |

- **Not redone.** The radial R and its sign, the p rates, hdB, the inner-angular exit.
- **No Good input.** The target has none; none was used.
- **Exact target.** Imported from Codex `native_cancel_p_normalized_defect_spec/objects` (`e5f44239…`). Source
  `a72cbbe2…` is byte-identical to `target/NativePNormalizedDefectTarget.lean.txt`.

## Runtime

- Official Lean 4.35.0.
- Root `environment/build.py` (`ff7d11c24fc0…`), `environment/environment.json` (`114ec95603c9…`) and `target/` are
  unchanged since setup `c50355d13`.
- No dependency rebuild. Self-watchdog: main 12 s, gate 11 s, peak RSS < 4.3 GB.

## Source and every attempt (all kept under `build/`)

| build | exit | what happened |
|---|---|---|
| `NativePNormalizedDefect-001` | 1 | outside the tube, `simp` had already reduced `0 = 0` to `True` (`Or.inl rfl` → `Or.inl trivial`) |
| `NativePNormalizedDefect-002` | 0 | FINAL; the log holds only `#print axioms` (std3). Source sha256 `7f32a10b3018f9b07d1492f277d595fbd804c69d33089e75990edca670d9db0e` |
| `GateNPND-001` | 0 | root's template copied byte-identically (`cb267cad…`), first run |

The oleans are not committed: `NativePNormalizedDefect.olean` `ab4e3e3750a65af8…`, `GateNPND.olean` `c88c3d7b5913ccec…`.

## Gate (`build/GateNPND-001.log`)

- Root's unweakened template: all-owned and module-indexed, including private and generated declarations. It throws on
  a non-std3 axiom, an owned axiom, and an `unsafe`, `partial` or `implementedBy` declaration.
- Result: `MODULE NativePNormalizedDefect 2`, `MODULE NativePNormalizedDefectTarget 7`, `COUNT 9`,
  `STD3 #[propext, Classical.choice, Quot.sound]`.
- `#print axioms` gives std3 only.
- An independent exact raw `example` re-proves the target.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

**Terminal.** `PNormalizedDefect.nativePNormalizedDefectTarget_holds [T2Space P]` proves EXACTLY
`PNormalizedDefectTargets.nativePNormalizedDefectTarget`.

**CP1.** For every `y` with `N² < 3ε` and `y ≠ 0`, let `rate = axialDefectDeriv e₁ y (actualPVelocity k y)`. Then
`rate ≤ 0`, and `rate = 0` gives both:
- `βp K.δ K.τ e₁ y · ψp ρA ρB y = 0` or `perpSq = 0`;
- the transverse weight is 0, or `χ_p y` is in the tube with `ζ = 0`.

The route:
- **Radial terms vanish.** The CLM kills both radial terms (`modelField 0 = −θy` and the reversal term `∝ y`) by
  `axialDefectDeriv_self`. No weight bound is needed.
- **The push.** It gives `−c·perpSq/N³` with `c = m′βpψp ≥ 0`.
- **The transverse term `z·D Z`.**
  - If `β′ = 0`, then `z = 0`.
  - Otherwise `‖ζ‖ < δ′`. If `ζ = 0`, then `Z = 0`.
  - Otherwise `K.hdB` gives `D Z < 0`.
- **Zero rate.** Both nonpositive terms vanish:
  - `c = 0` gives `βpψp = 0` (`m′ > 0`, then `C.rhoA_eq`/`rhoB_eq`);
  - `z = 0` gives `β′ψ′ = 0` (`lam > 0`);
  - `D Z = 0` with `β′ ≠ 0` gives `ζ = 0`.

**CP2.** For any actual same-field flow `Φ`, with `Φ s x` in the original `3ε` p-ball and `y s ≠ 0`, `t ↦ B(y t)` has
the literal derivative. This is `hasFDerivAt_axialDefect` composed with Codex's `coordinate_rate`.

## Not claimed

The p axial-annulus exit (reference 1930–1976), p escape, q-side work, cancellation, a product, DET or Freedman.
