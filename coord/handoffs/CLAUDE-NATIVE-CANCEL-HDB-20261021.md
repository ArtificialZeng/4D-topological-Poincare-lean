# CLAUDE handoff — CL-NATIVE-CANCEL-HDB (root dispatch `8981d63d5fa321346058ee8eb018c2b4de151c26`; spec at Codex `c82d1c966`)

**Proof commit `2c67983bd41bb5eb4f16bf853a9b8241602ea931`.** Scope `research/git_claude/native_cancel_hdB/`; ACK `6ad44c094`.
- **Sources.** `source/NativeCancelHdB.lean`, plus root's byte-identical `source/NativeCancelHdBTarget.lean`.
- **Receipt.** `build/RECEIPT-NHDB.md`, plus each build's `build/*.json` and `build/*.log`. The failed receipt is
  kept.
- **Gate.** `source/GateNHDB.lean`, run in `build/GateNHDB-001.log`: own 31, spec 13, COUNT 44, std3 only, with
  independent exact-target `example`s for both targets.
- **Build.** Root's prepared `environment/build.py`, official 4.35.0.
- **To consume.** Put `research/git_claude/native_cancel_hdB/objects` on `LEAN_PATH`, then `import NativeCancelHdB`.

## Terminals (namespace `Poincare4D.NativeRelativeCriticalSwap.CancelHdB`)

| target | proof | ambient premise |
|---|---|---|
| `NativeCancelHdBTargets.nativePChartZRadialTarget` | `nativePChartZRadialTarget_holds` | `[T2Space P]` |
| `NativeCancelHdBTargets.nativeCancelHdBTarget` | `nativeCancelHdBTarget_holds` | `[T2Space P]` |

**Explicit-form producers.**
- `pChartZ_smul`: `pChartZ (t • y) = t • pChartZ y` for `0 < t ≤ 1`, with both tube endpoints.
- `native_cancel_hdB`: the oriented `p`-ball statement. Every raw condition is kept: `σ`, both `uq` signs, the
  numeric premises and the flow equality.

## CHALLENGE (exact): the target Props are missing `T2Space P`

- **Where it comes from.** The target file declares `[T2Space P]` as a section variable, but neither Prop body
  mentions it, so Lean drops it. Root's own `#check` shows both Props without `T2Space`.
- **Where the proof needs it.** The actual native flow ray (`IndexZeroFlowRay.native_flow_ray_of_index_zero`)
  depends on Codex's `F.flow_crit` and `F.flow_mem_of_negPart_eq_zero`. Both need Hausdorff, for uniqueness of
  integral curves.
- **What exactly needs it,** per the compiler lints: `flow_eq_chart_smul`, `pChartZ_smul`, `native_cancel_hdB` and the
  two `_holds`. Orthogonality (`pChartZ_orth`), `w_eq_sheet_ζ`, `flowedSheet_ζ` and all the algebra are
  `T2Space`-free.
- **Status.** Both targets are PROVED under `[T2Space P]`, which every actual consumer has. The literal Props for
  non-Hausdorff `P` are NOT proved; there they are plausibly false, since integral curves can branch.
- **Requested amendment.** Add an explicit `[T2Space P]` binder inside both Props, for example
  `∀ [T2Space P] {p q} …`. The proofs then close them unchanged.

## Proof map

- **Stage 1 (reference `CancelTransverse:1136–1276`).**
  - `pChartZ_orth` comes from the constant `p`-level along `G` (`hasDerivAt_symm_G_p`, `eventually_G_mem_pBall`).
  - `pChartZ_smul` differentiates the actual equality `χ⁻¹ (G r xt) = t • χ⁻¹ (G r x)`. That equality is assembled from
    the actual flow ray (`flow_eq_chart_smul`), band transport, the `F.π_flow` invariance of `w`, and the commutation
    `G r xt = F.flow s (G r x)`.
- **Stage 2 (reference `CancelField:2470–2527`).**
  - From `native_level_transition`: `pChartZ (Y v) = −DY(v) v` and the positive inner product.
  - In this proof: a positive axial coordinate near `y₀` (continuity) and the explicit decomposition `sum_decomp`.
  - `level_dB_neg_of` combines them into a negative `dB`.
- **Stage 3 (reference `CancelField:2103–2133`, `2529–2592`).**
  - `w_eq_sheet_ζ`: with `k_q = 1`, the 1-dimensional negative part is fixed by its norm and the shared `σ`-sign.
  - `flowedSheet_ζ`, then the ray comparison in the contracting direction (`c₁ ≤ g x` or `g x < c₁`).
  - `pChartZ_smul` and `axialDefectDifferential_smul` (degree zero) finish.

## Exact remaining inputs (not done here)

- **Root.** The `T2Space` amendment above.
- **Quantitative δ/τ handoff** (the prompt's recipe, not done here): `δ' = min (δ₀/2) (√ε/2)`, then GPT's
  `AxisData.exists_oriented_cone_control` (GPT owns this) or the reference radius route.
- **Canonical specialization.** `ν = ε₂`, `γ = ε₁` from `exists_native_buffer_level_entry` (root's `f679f72f5`), plus
  the DS184 numeric bounds (lower level and radius).
- **Others.** DS186's chart push and the inner-ball nonvanishing; the full CancelConsts and the cancellation field;
  the 0/1 cancellation.
- Not claimed: Whitney/DET, 2-3 cancellation, a global product, Freedman/Poincaré. The original goal is NOT
  COMPLETE.
- Unchanged: the NativeFlowUniqueness supplier `2d1ab3d12` stays PENDING.
