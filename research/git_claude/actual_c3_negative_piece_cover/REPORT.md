# CL-RESUME-C3-NEGATIVE-PIECE-COVER: report

## Header

- Contract: integration `3e16b5e9b`. ACK `39d22c594`. Freeze `d98bf8c75`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>`, as the contract requires (per-command `-c`, no config change).
- Owner: Claude-Q alone. No additional model, no other author's scope touched, no push.

## Result

`Poincare4D.ActualC3NegativePieceCover.negativePieceCoverTarget_holds : negativePieceCoverTarget` is PROVED. The frozen raw consumer gives `negativePieceCover_exact`.

### Statement content (Target001)

1. **The branches are the ORIGINAL readout formula.** `negativePhysical x = negLeft x` for `x.2 ≤ 1/8`, and `negativePhysical x = negRight x` for `1/8 ≤ x.2`.
   - `negLeft x = ((1-t)/8 • e^{i(3π/2 + r - 1/8)}, same)` and `negRight x = ((1-t)/8 • e^{i3π/2}, ((1-t)/8 + (1+t)(r - 1/8)) • e^{i3π/2})`, the contract's literal branches.
2. **`K = pieceRect`.** It is `{z | re z ∈ Icc (1/16) (1/4) ∧ im z ∈ Icc (31/256) (33/256)}`, and it is compact.
3. **The pieces.** For every `T`, `w`, `hk` (parent sign `true`), under the ORIGINAL `lChartedSpace (ieFamily T (parent w))`, there are `eLeft = pieceLeft T w hk` and `eRight = pieceRight T w hk`, both `ℂ → ieSet T (parent w)`:
   - both are GLOBALLY `ContMDiff IPlane JFour ∞`;
   - **old chart:** on `K`, `eLeft z = lChartDiffeo … (readoutIndex T w hk) (negLeft (re z, im z) + readoutShift T w)`, and the same for `eRight` with `negRight`;
   - **pointwise labels at the TRUE parameters:** for ALL proofs `h0`, `h1` and `t ∈ Icc (1/16) (1/4)` (`t₁ = 1/4` INCLUDED), `r ∈ Icc (31/256) (33/256)`, the ORIGINAL `truncC3Map (Sum.inr ⟨(⟨t, h0⟩, radialSource (kinkCount 2 w) true r), h1⟩)` equals `eLeft (t + r i)` if `r ≤ 1/8` and `eRight (t + r i)` if `1/8 ≤ r`. Both hold at `r = 1/8`;
   - **literal cover:** `originalWindow T w ⊆ eLeft '' K ∪ eRight '' K`.

### Proof

- **Clamps.** `clamp m ri ro x = m + ψ(x)(x - m)`, with `ψ` a `ContDiffBump` at `m` of radii `ri < ro`.
  - It is `C^∞`, it is the identity on `|x - m| ≤ ri` (`one_of_mem_closedBall`), and `|clamp x - m| < ro` (`0 ≤ ψ ≤ 1`, `zero_of_le_dist`).
  - `clampT` uses `(5/32, 3/32, 7/64)`: the identity on `Icc (1/16) (1/4)`, with values in `(3/64, 17/64)`.
  - `clampR` uses `(1/8, 1/256, 1/192)`: the identity on `Icc (31/256) (33/256)`, with values in `|r - 1/8| < 1/192`.
- **Global chart source (the contract's buffer, all inequalities proved).**
  - The first coordinates have norm `(1-t)/8 ∈ (47/512, 61/512)`.
  - The second RIGHT coordinate has norm `(1-t)/8 + (1+t)(r - 1/8)`. Separate extremes would give `61/512 + (81/64)(1/192) > 1/8`, so the bound is JOINT: it is `< 1/8` because `t > 3/64 > 1/23`, and `> 0` because `t < 23/25`.
  - So root's `leftPortOffSpineTarget_holds` puts every value of both clamped branches in the source of `readoutIndex`.
- **Smoothness.**
  - `pieceLeft = φ ∘ (negLeft ∘ clampPt + readoutShift)` with the SAME `φ = lChartDiffeo … (readoutIndex T w hk)`.
  - The inner map is `C^∞`. `φ` is `ContMDiffAt` at every value, from `contMDiffOn_toFun` on its open source.
  - The same holds for `pieceRight`.
- **Labels.**
  - `window_readout` is the ORIGINAL readout on the WHOLE compact time interval. It uses my all-`t` `negativeCornerTarget_holds` and root's disk-chart pattern (`diskPoint`, `diskChart_diskPoint`). This generalizes my terminal readout `560407abc` from `t₁` to every `t : I` with `0 < r < 1/4`.
  - On `K` the clamps are the identity, so `eLeft (t + r i) = φ (negativePhysical (t, r) + readoutShift) = fMap … ⟨_, _⟩` (`lChartDiffeo_apply`).
- **Not used, and the gate checks it.** The old `readout_explicit`/`negativeNativeTarget_holds` (only `t < 3/16`) are in the environment but not in the closure. The `t < 1/4` source chart `negativeSourceChartTarget_holds` is not even imported.
- **Disclosure.** `chart_reads_track` IS in the closure, but only through the base-point witness `(1/8, 1/8)` inside root's DEFINITION of `readoutIndex`.

### Consumer fit

Root's `compactCrossDiskFamilyPreparationTarget_holds` takes `X` with `[T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]`, a `Fintype` index, `e i : ℂ → X` that are `ContMDiff IPlane JFour ∞`, and compact `K i`.
- For `X = ieSet T (parent w)`, diagnostic run `004` confirms that `T2Space` is inferred and that `lIsManifold` gives `IsManifold`.
- So `κ = Bool`, `e = (pieceLeft, pieceRight)`, `K = fun _ => pieceRect` fits its input shape.
- The consumer itself is NOT applied here, and its other inputs (the disk `d`, `S`, `C`, `U`, `A`, …) are root's.

## Receipts

All receipts: Lean 4.35, environment `b5348beab271…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| C3NegPieceCoverTarget-001 (frozen) | 0 | f63f9de9e684 | 009c1c55ec35 | 4.05 GB |
| C3NegPieceCover-001 | 0 | fd698f939b7a | e043d575ac83 | 4.17 GB |
| AuditC3NegPieceCover-001 | 0 | 77e4728f79b5 | 84b4661b7969 | 4.81 GB |

- **Gate.** ALL77 (16 + 60 + 1; 29 of them generated, 0 private), std3, owned and transitive safety, closure 85991. The target is SUPPLIED twice with the exact frozen type (producer and exact consumer).
- **USES (15 direct suppliers, all in the producer closure).**
  - Root: `leftPortOffSpineTarget_holds`, `negativePhysical`, `readoutIndex`, `readoutShift`.
  - Mine: `negativeCornerTarget_holds`, `norm_real_smul_circle`, `truncC3Map`.
  - Atlas: `diskChart_diskPoint`, `lChartDiffeo`, `lChartDiffeo_apply`, `lChartDiffeo_source`.
  - Mathlib: `PartialDiffeomorph.contMDiffOn_toFun`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `IsCompact.reProdIm`.
- **Environment.**
  - My objects directory, then the committed `actual_c3_terminal_negative_boundary` LEAN_PATH verbatim: its objects, then root's COMMITTED `actual_c3_rounding_native` LEAN_PATH (856 entries).
  - `git status` shows no change under root's direct-supplier `objects/` (`codex-desk` HEAD `01e998a29`) or under my two supplier scopes.
  - No supplier hash census was repeated. The three module names are unused elsewhere on the path.
- **Probes.** See `PROBE_PROVENANCE.md`: 5 runs, one of them failed on a missing instance.

## Scope (NOT claimed)

- This closes the finite smooth plane-image cover of ONE corner window: the negative corner, `t ∈ [1/16, 1/4]`, `r ∈ [31/256, 33/256]`. It covers the ORIGINAL baseline `truncC3Map`, not a replacement.
- Still OPEN as explicit further obligations:
  - the remaining angular pieces and child disks of C3;
  - cap general position;
  - applying root's consumer.
- Not claimed: global C3 smoothness or immersion, finiteness of source pairs, genericity, Whitney/DET, the full theorem. The original theorem remains OPEN.
