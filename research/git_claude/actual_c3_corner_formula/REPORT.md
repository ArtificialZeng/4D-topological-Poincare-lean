# CL-ACTUAL-C3-CORNER-FORMULA: report

## Header

- Contract: integration `510c6e18c`.
- Commits:
  - ACK `f57b85ab7`;
  - Stage 1 freeze `4d30e5cf3`, Stage 1 proof `7dddb35fb`;
  - Stage 2 freeze `1d7e8c31c`;
  - Stage 2 proof: this commit.
- Owner: Claude-Q alone; no new models and no whole-project read.
- Source: Freedman 1982, printed pp. 385 and 388.

## Stage 1: the exact formula (PROVED)

`cornerFormulaTarget_holds : cornerFormulaTarget` is proved, with the contract's raw type verbatim and no notation changes.

**Statement.** Take every original `T` and `w` with POSITIVE plumbing sign (`false`), every `t : I` and EVERY `0 < r < 1/4`: the left side, `r = 1/8` and the right side. At the ORIGINAL `radialSource`, the SAME original quotient track `thirdCoreTrack T w t` is `blockIn T 1 v (localInclusion p)`, where `closedRealization p = (cornerRadii (t, r)).1 • a₁, (cornerRadii (t, r)).2 • a₂`.

Proof route: root's own chain (`2d055245d`), extended through both branches of every `max`.
1. **Local time.** `radialLocalTime false r = 4r ∈ [0, 1]`, since `gap = 1/8`.
2. **Core circle.** The ORIGINAL periodic core circle is `polarMap ∘ localCoordinates ∘ longitudinal`. For the positive sign there is no graph branch, so `localCoordinates (r - 1/8, 0, 0) = (1/8 - r, facePuncture)` for EVERY `r`. `polarMap` then gives the radii `(1/8 + max (1/8-r) 0, 1/8 + max (r-1/8) 0)`.
3. **Attach map.** `explicitAttach_core_eq_block` gives the ORIGINAL attach map.
4. **SDR.** The actual SDR `homotopyFun_local` / `localHomotopy` gives `homotopyAmbient C`, with `C = portRadius/(portRadius - normalRadius) = 2` and `coefficient C a b = min 1 (max 0 (C(a-b)/a))`:
   - `r ≤ 1/8`: radii `(1/4 - r, 1/8)`, coefficients `(2(1/8-r)/(1/4-r), 0)`, result `(1/4 - (1+t)r, (1-t)/8)`;
   - `r ≥ 1/8`: radii `(1/8, r)`, coefficients `(0, 2(r-1/8)/r)`, result `((1-t)/8, (1+t)r - t/4)`, which is root's `trackRadii`.
   Both equal `cornerRadii`, and at `r = 1/8` both give `((1-t)/8, (1-t)/8)`.

The algebra was checked against the actual definitions before the freeze; no contradiction was found.

## Stage 2: diagnosis (PROVED; physical and native are kept separate)

**Physical: `physicalCornerTarget_holds`.** The displayed curve is `r ↦ cornerRadii (1/8, r)` on `a₁`, `a₂`.
- It is EXACTLY the closed realization of the ORIGINAL track at `t = 1/8` on `0 < r < 1/4`. This is the Stage 1 link.
- At `r = 1/8`:
  - left velocity `(-(9/8) a₁, 0)` (`HasDerivWithinAt` on `Iic`);
  - right velocity `(0, (9/8) a₂)` (`HasDerivWithinAt` on `Ici`);
  - both nonzero and linearly independent (`∀ c, left ≠ c • right`);
  - hence `¬ DifferentiableAt ℝ physicalCurve (1/8)`, via `UniqueDiffWithinAt` on `Iic`/`Ici`.

**Native bridge: `nativeCornerTarget_holds`.** This turned out to be cheaply available, so it is PROVED and not just reported as a missing type.
- **Chart.** The parent's ORIGINAL CP3 left-port disk chart `a = (j, false)` is a member `i` of the SAME `ieFamily`, through `WIndex`, with source `wSrc = blockSrc ∖ spine`.
- **Readout.** For `0 < r < 5/36`, the Stage 1 patch point has `diskPoint a p = physicalCurve r + (center a, 0)` (left `portMap = id`), so `diskChart_diskPoint` gives the ORIGINAL track. The point is off the spine by `track_mem`. Hence near `r = 1/8` the ORIGINAL map `nativeCurve r = truncC3Map (Sum.inr (1/8, radialSource r))` equals the literal chart value `fMap i (physicalCurve r + c)`.
- **Conclusion.** `¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (nativeCurve T w) (1/8)`. If it were differentiable, then `ψ.symm ∘ nativeCurve`, with `ψ = lChartDiffeo (ieFamily) i`, would be differentiable. It is eventually `physicalCurve + c`, which contradicts the physical part.

## Interpretation (honest scope)

- **What is proved.** The literal PARAMETRIZATION `(t, r) ↦ original track` has a genuine corner at `r = 1/8`. This holds physically and also natively, in the SAME native chart.
- **What does NOT follow.** Non-differentiability of the physical or original parametrization does NOT mean there is no smooth reparametrization, immersion or rounding of the IMAGE. The track image at fixed angles is `(ρ₁ a₁, ρ₂ a₂)`, which lies in a real 2-plane.
- **Unstarted successor idea (not proved).** Change the source coordinates by
  `t = 1 - 8 min(a, b)`, `r = 1/8 + (b - a)/(2 - 8 min(a, b))`, where `(a, b)` are the physical radii. This inverts `cornerRadii` on its image: `8 min = 1 - t` and `b - a = (1 + t)(r - 1/8)`, on both branches. It may present the image as a plane piece in source coordinates. NOT started in this round.
- **Freedman.** A corner in OUR literal model is NOT a defect of Freedman's theorem.
- **Coverage.** Only the POSITIVE sign is covered; the negative sign has a graph branch, and its corner formula is NOT computed. The derivatives are computed on the `t = 1/8` slice only.

## Receipts

All receipts: Lean 4.35, environment `be57a4f55cf3…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| CornerTarget-001 (frozen) | 0 | 683c6b5ca868 | 4eaed329b0f9 | 3.84 GB |
| CornerFormula-001 | 0 | 01cef430d540 | 1504293f9a18 | 3.91 GB |
| CornerStage2Target-001 (frozen) | 0 | 47bdf1e18f7b | 3ec147978488 | 4.06 GB |
| CornerStage2-001 | 0 | b8fa4b0ac97a | 31bf9b37a0d8 | 4.12 GB |
| AuditCornerFormula-001 | 0 | 0efcf0df83cf | 57c9c36c5ca0 | 4.78 GB |

- **Gate.** ALL69 (6 + 24 + 17 + 19 + 3, 25 of them generated); std3; owned and transitive safety; closure 83246.
- **SUPPLIED.** The three targets are SUPPLIED with exact frozen types, each through its raw consumer.
- **USES (17 direct suppliers).**
  - Track: `thirdCoreTrack`, `radialSource`.
  - Core circle and attach map: `explicitAttach_core_eq_block`, `coreCircle_apply`, `periodicFamily_interval`.
  - SDR: `homotopyFun_local`, `localHomotopy`, `homotopyAmbient`, `coefficient`.
  - Coordinates: `polarMap`, `localCoordinates`.
  - Native bridge: `ieFamily`, `lChartDiffeo`, `diskChart_diskPoint`, `wSrc`, `track_mem`, `truncC3Map`.
- **Pins.** Scope-built supplier oleans equal their committed receipts. The base-library modules are recorded by hash (`SUPPLIER_PINS.json`).
- **Probe history.** 13 runs are archived, failures included (`PROBE_PROVENANCE.md`).

The original theorem remains OPEN.
