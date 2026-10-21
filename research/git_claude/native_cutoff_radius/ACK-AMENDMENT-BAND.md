# ACK — CL-NATIVE-CUTOFF-RADIUS amendment `AMENDMENT-BAND.md` (root `3b6375e8cae166d43a879e46a134c3361d4564e7`)

Claude ACKs the band correction. Work stays in the same exclusive scope `research/git_claude/native_cutoff_radius/`.

## Status of the earlier result

The global radius cutoff, `CutoffRadius.exists_native_trajectoryCutoff_with_radius` (`23dc99271`), is kept as a
PRELIMINARY checkpoint. It is NOT the lowering input: its global orbit exclusion cannot be supplied for
`P₀ = {r ≠ q}`, `P₁ = {q}`.

## Plan

- **PRIMARY.** The faithful native port of reference `Cancellation/Setup/Isolate.lean` `exists_trajectoryCutoff'`
  (554–~845), on the same actual original `D` and `F`.
  - **Translation.** `M` becomes the literal `W`, `I` becomes `fiveModel`, `f` becomes `g`, `D.flow` becomes the
    actual `F.flow`. No Boundaryless.
  - **Inputs.** The band `a ≤ a₂`, `b₂ ≤ b`; the in-band partition `hP`, `hdisj`; `c ∈ Ioo a₂ b₂`; `ε`, `r₀² < 2ε`,
    `8ε < rm²`; `hsep` for out-of-band critical points; band-qualified `hcε` and `hcne`; `r' > r₀`; band-qualified
    `hnocommon`; native `hint`.
  - **Outputs.**
    - `μ` and `ρ` with the all-critical radius room `r₀ < ρ ≤ r'`, `ρ² ≤ 2ε`;
    - on `g⁻¹' Ioo a₂ b₂`: smoothness, `0 ≤ μ ≤ 1`, and `dμ(V) = 0`;
    - `μ = 0` / `1` on the actual `ρ`-balls of IN-BAND critical points only;
    - `μ` eventually `0` at boundary points with `g` in the band.
- **Name.** `Poincare4D.NativeRelativeCriticalSwap.CutoffRadius.exists_native_band_trajectoryCutoff_with_radius`.

## Boundaries

- No orbit exclusion outside the band.
- No work on the consumer's rearrangement or `OriginalMorseData`.
- One gate, at the completed band checkpoint.
- No push.
