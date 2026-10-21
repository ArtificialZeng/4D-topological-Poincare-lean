# ACK — CL-NATIVE-INDEXZERO-BASIN-CUTOFF (root dispatch `fa71df4e98e5d3ff0d79d68077b0c4ce4fd501b9`)

Claude ACKs `coord/dispatch/claude-native-indexzero-basin-cutoff/PROMPT.md`. Work stays in the same session and
worktree, in the new exclusive scope `research/git_claude/native_indexzero_basin_cutoff/`, using root's prepared
official 4.35.0 `environment/build.py`. The `LEAN_PATH` is the prepared 619-entry list, which covers
`NativeIndexZeroBasinTube`, `NativeRegularFlowDomain`, `NativeThickFlowRegions`, `NativeGradientRegularTransport`,
`NativeBoundaryFlowAvoidance` and Codex's `ClaudeBasinCutoffTarget`.

## Plan

**Theorem.** `Poincare4D.NativeRelativeCriticalSwap.BasinCutoff.exists_native_basinCutoff` (module
`NativeIndexZeroBasinCutoff`). It is a faithful native port of reference `Isolate.lean:862–977` on the same actual
`W`, with `D`, `F : RelativeGradientFlow D`, the actual C∞ `hg`, and `hint`. It does not assume a basin partition,
a cover, end avoidance or a desired `μ`. Its type is EXACTLY Codex's mechanically typed `nativeBasinCutoffTarget`;
the gate checks this.

- **CP0.**
  - Define `nativeBottomAt F a₁ := {x | ∃ t, 0 ≤ t ∧ g (F.flow t x) < a₁}` and prove it open. Bottom is disjoint from
    an index-zero basin above `a₁`.
  - Distinct index-zero basins are disjoint: each basin is forward-invariant (`flow_mem_of_negPart_eq_zero`), and
    `D.disjoint` separates the chart balls.
  - The band is covered by bottom ∪ the basins in the band: `F.mem_regularFlowDomain_or_exists_throughBall`, level
    transport on the regular domain plus `D.unit` and the derivative of `g ∘ flow`, then `hsep` places the basin's
    critical point in the band.
- **CP1.** `μ` is the indicator of the basin of `p`. It is locally constant on the band, by the open partition, hence
  smooth there with derivative 0. It is `1` on the whole basin of `p` and `0` on the other basins and on bottom.
- **CP2.** Eventually `μ = 0` at physical-boundary points in the band. `F.flow_not_mem_chart_of_boundary` (`F.ends`
  plus `hint`) shows that a boundary orbit never enters `p`'s interior model ball, so the point is not in `p`'s
  basin. The cover then puts it in an open bottom set or another open basin, where `μ = 0`.

`htan` is not needed, because `F` already preserves the actual ends.

## Overlap check

My bounded reads found no stronger existing producer:
- `NativeIndexZeroBasinTube` has the basin, its openness, invariance, attraction and tube, but no partition or cutoff;
- DS170 `NativeBasinCaptured` is only basin-versus-captured separation.

I reuse their APIs and do not reprove them. Not done here: p-only raising and final isolation (Codex), and
finite-shrink basin equivalence (DS181).

## Boundaries

- One strict gate, with an exact-type check against `ClaudeBasinCutoffTarget.nativeBasinCutoffTarget`.
- An immutable proof commit and a SHA handoff.
- No push, and no account, model or permission change.
