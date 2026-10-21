# RECEIPT — CL-NATIVE-P-AXIAL-ANNULUS-EXIT (packet `11b9fcd2007d56111e93875956e887ba4b47aa91`; setup `11419f084`; gate binding `19801a744`)

- **Mathematical author.** Claude, the same single desktop writer. ACK `d0fe0f9b1`.
- **Status.** Human expert NOT_REVIEWED. Independent semantic review PENDING.
- **Original theorem.** NOT_COMPLETE.

## Suppliers called (not reproved)

| supplier | identity | used for |
|---|---|---|
| my `PNormalizedDefect.nativePNormalizedDefectTarget_holds` (CP1 sign/zero clauses, CP2 flow derivative) | `d89311f5c` | first Lyapunov |
| Codex `PAxialAnnulusGeometry.nativePAxialAnnulusGeometryTarget_holds` (second conjunct: tube, `‖ζ‖ < δ′`) | `42f143de` | positive transverse weight |
| Codex `PAxisPositiveVelocity.axial_velocity_positive_of_axis` | `05de…` | strict second Lyapunov |
| Codex `PChartFlowRates.coordinate_rate` | `9567a602` | the coordinate derivative |
| Codex `PInnerAngularExit.rhoB_sq_lt_three` | `a546…` | `ρB² < 3ε` |
| Codex `FlowCompactLyapunov.exists_exit_of_lyapunov_pair` | existing | the finite-exit engine |
| my `PBallNonzero.pb_pi_of_zeta_zero`, `pb_axis_of_pi` | `3d06fd3f0` | `ζ = 0` in the tube gives the positive axis |
| my `LevelTransition.index_zero_level` | earlier lane | `g = g p + N²/2` |
| my `GoodWidthNumeric.bufferEta_pos_of_chart` | `6f69c38cb` | `η > 0` |
| cancel model `cut_pos_of_lt`, `plateau_eq_one`, `contDiffAt_axialDefect`, `continuous_axial`, `hasFDerivAt_axial`, `dotL_apply`; `isCompact_morseNorm_le` | existing | compactness, signs, derivatives |

- **Not redone.** The geometry, calculus, flow existence, the inner-angular exit, first axial entry and qRegion.
- **Fixed witness.** The SAME `ρs`/cut witness is the target's input; it is not rechosen.
- **Exact target.** The frozen `source/NativePAxialAnnulusExitTarget.lean` (`797b531c…`), unchanged since root's
  `19801a744`. Its root-built olean is `80362a0b…`.

## Runtime

- Official Lean 4.35.0.
- Root `environment/build.py` (`d55b81dd2399…`) and `environment/environment.json` (`4d9de3c42369…`), unchanged.
- No dependency rebuild. Self-watchdog: every build ≤ 12 s, peak RSS < 4.3 GB.

## Source and every attempt (all kept under `build/`)

| build | exit | what happened |
|---|---|---|
| `NativePAxialAnnulusExit-001` | 0 | first build; three `unusedSectionVars` lints (`[T2Space P]` in helpers) |
| `NativePAxialAnnulusExit-002` | 0 | three `omit`s added; three more helpers flagged the same lint |
| `NativePAxialAnnulusExit-003` | 0 | FINAL; `[T2Space P]` removed from the helper section; the log holds only `#print axioms` (std3). Source sha256 `2669c3bf37a5f176c72a04bc41d70cb00978ab3116c763deb4c91668b89cb923` |
| `GatePAE-001` | 0 | root's template copied byte-identically (`b2118024…`), first run |

The oleans are not committed: `NativePAxialAnnulusExit.olean` `64334a80d0a895a1…`, `GatePAE.olean` `2a6a6dbc86dab107…`.

## Gate (`build/GatePAE-001.log`)

- Root's unweakened template: ALL-owned, including private and generated declarations.
- Result: `MODULE NativePAxialAnnulusExit 8`, `MODULE NativePAxialAnnulusExitTarget 10`, `COUNT 18`,
  `CL_PAE_ALL_OWNED_STD3_SAFETY_PASS`.
- `#print axioms` gives std3 only.
- `EXACT_EXAMPLE_STD3_SAFETY exact_p_axial_annulus_exit_example #[propext, Classical.choice, Quot.sound]`.
- The source contains no `sorry`, `admit` or `axiom`.

## What is proved

**Terminal.** `NativePAxialAnnulusExitTargets.nativePAxialAnnulusExitTarget_holds [T2Space P]` proves EXACTLY
`nativePAxialAnnulusExitTarget`. Take the SAME `C`, `K`, `G`, the fixed `ρs`/cut witness and any actual flow `Φ` of the
same assembled field. Then every `x ∈ pAxialAnnulus C K ρs` has `t ≥ 0` with `Φ t x ∉ pAxialAnnulus C K ρs`.

**Route.**
- **Compactness and continuity.** The literal coordinate annulus is closed in the compact `ρB` ball, since `B` is
  continuous on `N ≥ ρs > 0`. The original chart and its inverse are continuous on the source and image.
- **`L₁ = B ∘ χ_p⁻¹`.** CP2 gives the true derivative at time 0 (`Φ 0 x = x`, `y ≠ 0`, `N² < 3ε`), and CP1 gives
  `rate ≤ 0`.
- **Zero rate.**
  - Codex's geometry gives tube membership and `‖ζ‖ < δ′`.
  - `β′ = cut((2δ)², δ′², ‖ζ‖²) > 0`, and `ψ′ = plateau(...)(g p + N²/2) = 1`. The bounds come from `ρA ≤ N ≤ ρB`,
    `ρA² = 2·lowerEps − η/2`, `ρB² = 2·lowerEps + η/2`, `γ = lowerEps` and `c₁ < c₂`.
  - The transverse weight is therefore nonzero, so CP1's clause gives `ζ = 0`.
  - `pb_pi_of_zeta_zero` and `pb_axis_of_pi` then give `y = N·e₁`.
- **`L₂ = axial ∘ χ_p⁻¹` on the positive axis.** The derivative is `axial(actualPVelocity) > 0` by Codex's axis lemma.
- **Conclusion.** `exists_exit_of_lyapunov_pair`.

## Not claimed

The whole p-ball-to-middle transition (the next consumer), q-side work, cancellation, a product, DET or Freedman.
