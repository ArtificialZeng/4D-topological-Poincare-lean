# ACK — CL-ACTUAL-FINITE-NATIVE-BAND-CORE

- Contract: integration `965284265`, `coord/lead/tasks/CL-ACTUAL-FINITE-NATIVE-BAND-CORE/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_finite_native_band_core/`.
- Predecessor handed off: `bce3e76d3` / `ada0310c0`.

## Two outputs, frozen before the proof

Setting: a finite `κ`, `k : κ → Fin n`, `r s : κ → I` with `0 < r l < s l < 1`, and
`B := ⋃ l, range (nativeBand sign (k l) (r l) (s l))` LITERALLY. The empty family is allowed.

1. **Finite-band target-core clearing.** This is the ENTIRE root `d08bf1215` target with `range nativeBand` replaced by
   `B`. The cutoff, the local and ambient isotopy, the marks, joint continuity, `H0`, stationarity, support, boundary,
   `P`-protection, `SmoothChartTransport`, the displacement margin and the final `Disjoint` all stay the same. There is
   ONE common vector and isotopy for all bands, chosen ONCE by root's GP producer, not by independent per-band moves.
2. **Finite-band support cover.** `06f377a51`, generalized to `B`: finite nested charts, outer images compact, in `U`
   and boundary-disjoint, inner images covering ALL of `A ∩ B`. At every outer ball and for every band, the per-band
   `cf1c23d39` `block_local` holds.

Specialization back to one band (`κ = Unit`) is recorded, and proved in Lean against root's unchanged
`targetCoreClearingTarget`. Root's single-band result is not superseded.

## Route

1. Apply `block_local` for each band at `closedBall z a`.
2. Merge the families over `Σ l, Fin (m l)`, keeping the band labels and the exact image union
   (`iUnion_sigma`, `iUnion_inter`).
3. Make ONE call of root's `finiteChartRegularAvoidanceTarget_holds`.
4. Reuse root's inverse-displacement argument unchanged, and my `e95956e5f` curve localization.
5. The support cover reuses my `06f377a51` `band_interior`, `local_ball` and finite subcover.

## Efficiency

- Environment: root `d08bf1215` `actual_chart_target_core_clearing` LEAN_PATH VERBATIM, with own objects and my
  `06f377a51` objects prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct only.

Root owns the full finite iteration. No new model or agent, no push. OPEN: 4.2/4.3 changed-`C_j` arcs, infinite Casson,
Whitney/DET, the original theorem.
