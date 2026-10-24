# CL-RESUME-C3-OUTSIDE-TIME-ZERO: report

## Header

- Contract: integration `9ad716513`. ACK `2795f1442`. Freeze `9425df460` and re-freeze `fd9057a5f` (unique module name; `FREEZE.md`).
- Owner: Claude-Q alone. No additional model, no supplier census, no full-library build, no push.

## Results

Both frozen targets are PROVED. Each is also passed through its frozen literal raw consumer.

| target | producer | exact consumer |
|---|---|---|
| `outsideSeamReadoutTarget` | `outsideSeamReadoutTarget_holds` | `outsideSeamReadout_exact` |
| `outsideSeamImmersionTarget` | `outsideSeamImmersionTarget_holds` | `outsideSeamImmersion_exact` |

There is one additional corollary: `zero_branch_track_zero_seam`.

### 1. The two-sided readout in the SAME old outside seam chart

The data:
- `fIndex = Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨w, rfl⟩))))`, the OLD depth 1↔2 outside seam chart.
- The box `-1/64 < d < 1/64`, `1/2 < τ < 1`, and `Q (d, τ) = (τ + i d, 0)`.

For EVERY `T`, `w` and box point:
- `Q x ∈ fSrc` is PROVED (`seamQ_mem`): `|d| < seamEps = 1/16`, `1/2 < τ < 1`, and the normal part is `0 < seamDelta`.
- **Child, `d ≥ 0`.** `fMap fIndex ⟨Q x, _⟩ = truncC3Map T w (Sum.inl ⟨(R - d) • eArg τ, _⟩)`, the ORIGINAL core.
  - `seamChart_child` gives `childCoord = ((R - d) • eArg τ, eArg τ^m · (normalRadius/δ) • 0)`.
  - `child_base_mem` puts the base in the outer piece, so `core_on_outerPiece` applies.
  - The normal is `0 = normalZero`.
- **Parent, `d ≤ 0`.** `fMap fIndex ⟨Q x, _⟩ = truncC3Map T w (Sum.inr ⟨(-d/normalRadius, (circleCoordinate m).symm τ), _⟩)`, the ORIGINAL `thirdCoreTrack`, unfolded and NOT replaced by any collar. This is the genuine positive-time computation:
  - `outsideArcFormula_holds` at `normalZero`: `explicitAttachMap ((circleCoordinate m).symm τ, 0) = outsideInclusion o`, with `(o.1, o.2) = parentCoord (τ, 0)`.
  - `homotopyFun_outside`: the SDR at time `t` keeps `o.1` and sends `o.2 ↦ (1 - t) • o.2` (`normalContraction`).
  - `seamChart_parent` reads `parentCoord (τ + i d, 0)`, whose normal factor is `(normalRadius + d)`. And `(1 - (-d/normalRadius)) · normalRadius = normalRadius + d`, with `normalRadius = 1/8`.
  - The source witnesses `-d/normalRadius ∈ I` and `-d/normalRadius ≤ t₁ = 1/4` are PROVED (`|d| < 1/64`).
- **Zero branch, `d = 0`.** Both clauses hold. `zero_branch_track_zero_seam` derives the actual `track_zero_seam` value `blockIn T 2 w (coreDisk (circleCoordinate m).symm τ)` from the parent clause at time `0`.

### 2. Native smooth immersion of the same real parameter plane

`g = (lChartDiffeo (ieFamily T _) fIndex).toPartialEquiv ∘ Q`. This is the SAME chart under the original `lChartedSpace`/`lIsManifold`. At every box point:
- `g` is `ContMDiffAt 𝓘(ℝ, ℝ × ℝ) JFour ∞` and `MDifferentiableAt`, and `mfderiv g x` is injective:
  - the chart is smooth on its open source (`contMDiffOn_toFun`), and `Q` is `C^∞` (`seamQ_contDiff`);
  - `mfderiv_comp`, then `mfderiv_eq_fderiv`;
  - root's `chart_derivative_injective`, composed with `fderiv Q` injective. `Q` has the continuous linear left inverse `seamP (z, _) = (Im z, Re z)`, so `fderiv seamP ∘ fderiv Q = id`.
- BOTH original-piece equalities hold for this `g`: the child clause for `d ≥ 0` and the parent clause for `d ≤ 0`. This is `lChartDiffeo_apply` combined with the readout.

There is no rank, smoothness or diffeomorphism hypothesis in either target.

## Receipts

All receipts: Lean 4.35, environment `aa04d6c05b34…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| OutsideSeamTarget-001 (history; olean removed) | 0 | df3518ed6f01 | aaec87bbd964 | – |
| C3OutsideTimeZeroTarget-001 (frozen) | 0 | df3518ed6f01 | 44fc90b67a4c | 4.03 GB |
| C3OutsideTimeZeroReadout-001 | 0 | b2bb8cbee5a0 | bc5609a92bea | 4.09 GB |
| C3OutsideTimeZeroImmersion-001 | 0 | 574aef82af15 | 92442918f65d | 4.09 GB |
| AuditC3OutsideTimeZero-001 | 0 | e1dd973291be | c68d9af06fde | 4.79 GB |

- **Gate.**
  - ALL30 (12 + 7 + 9 + 2; 7 of them generated, 0 private), std3, owned and transitive safety, closure 83227.
  - Roots: both producers and `zero_branch_track_zero_seam`.
  - Each target is SUPPLIED twice with the exact frozen type (producer and exact consumer).
- **USES (15 direct suppliers, all checked in the producers' closure).**
  - Seam chart: `seamChart_child`, `seamChart_parent`, `child_base_mem`, `seamDelta_pos`.
  - Original attach formula and SDR: `outsideArcFormula_holds`, `homotopyFun_outside`. Original core: `core_on_outerPiece`.
  - Original track: `track_zero_seam`, `truncC3Map`, `truncC3Map_inl`, `truncC3Map_inr`, `thirdCoreTrack`.
  - Native chart and rank: `lChartDiffeo`, `lChartDiffeo_apply`, `chart_derivative_injective`.
- **Environment.**
  - LEAN_PATH is my objects directory followed VERBATIM by the 844 entries of the `actual_child_core_native_germs` environment (checked: equal list).
  - Per the user's instruction, the supplier hashes already verified there are NOT re-verified, and no whole-library module mapping is repeated.
  - Each owned module name occurs exactly once on the path (checked after the re-freeze).
- **Probes.** See `PROBE_PROVENANCE.md`: the import-cycle diagnosis (runs `002`–`016`), one failed proof run (`019`) and the passing runs `017`, `018`, `020`.

## Scope (NOT claimed)

- This is only the depth 1↔2 OLD outside seam chart, on the box `|d| < 1/64`, `1/2 < τ < 1`.
- No smooth ORIGINAL expanded-disk radial map across `d = 0` is claimed. The child side moves radially at speed 1 in `R - d`, while the parent track's time is `-d/normalRadius`, and the two original source parametrizations differ. Root owns that comparison and the source chart.
- The smooth immersion is of the NATIVE parameter plane `Q`. That the original pieces are its images on `d ≥ 0` and `d ≤ 0` is exactly what is proved; it does not say that an original source map is smooth.
- Not claimed: local arcs/junctions elsewhere, crossing, a whole-disk immersion, Whitney/DET, Poincaré. The original theorem remains OPEN.
