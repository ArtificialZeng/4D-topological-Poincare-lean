# Original positive local arc: finite image cover through time zero

Contract integration `7c07d4fa4`, `CX-RESUME-POSITIVE-LOCAL-ZERO-COVER`.
Frozen target commit `735d675c4`. This is author implementation/verification;
independent review and human semantic acceptance are not claimed.

## Exact scope and consumer

Import `PositiveLocalZeroMain`, namespace
`Poincare4D.ActualPositiveLocalZeroCover`.
`positiveLocalZeroCoverTarget_holds` has exactly the frozen type
`positiveLocalZeroCoverTarget`; `positiveLocalZeroCover_raw` exports its literal
quantified conclusion. Inputs are only original `T`, `hT`, `w`, the actual parent
port sign being `false`, and `τ₀∈(0,1/2)`.

It produces `δ>0`, `δ<t₁`, `δ<τ₀`, `τ₀+δ<1/2`, and finitely many globally
native `ContMDiff IPlane JFour ∞` plane maps with compact parameter sets,
covering the literal original
`truncC3Map T w (Sum.inr ⟨(t,circleCoordinate.symm τ),ht⟩)` whenever
`t:I`, `t≤δ`, and `|τ-τ₀|≤δ`. Every valid truncation-proof `ht` is retained;
its existence already follows from `t≤δ<t₁`. The entire CLOSED rectangle is
covered, including `t=0` and the positive angular crease at `τ₀=1/4`.
The ambient is the SAME original `ieSet T (parent w)` with its SAME `ieFamily`.
No successful readout/source-membership/cover/smoothness input is assumed.

## Actual original coordinate proof

`radii (t,τ) = cornerRadii (t,τ/2)` is the original physical radius pair.
Set `d = (collarRadialInv ρ₁ ρ₂).2`,
`τ'=(1+t)*τ-t/4`, `coord(t,τ)=τ'-i*d`, `Q(t,τ)=(coord(t,τ),0)`.

The new coordinate module proves:

- `radialSource_angle`: original `radialSource m false (τ/2)` is exactly
  `circleCoordinate.symm (τ:loopCircle)`.
- `radii_difference`: `ρ₁-ρ₂=(1+t)*(1/8-τ/2)` on BOTH original max branches.
- `depth_nonneg` for `t≥0`; `continuous_coord` and `continuous_Q` globally.
- `Q_zero`: `Q(0,τ)=((τ:ℂ),0)` exactly.
- `crossParent_positive` expands the OLD positive crossing collar at zero
  normal coordinate into its actual fixed crossing angles.
- `crossParent_Q` uses the proved `collarRadius_radialInv` to establish the
  EXACT original physical coordinates. The regularized collar is not silently
  identified with the original track.

`original_readout` then proves equality in the literal original native
quotient. It uses actual `lcData`, `D.form`, `crossChart_parent` with `im≤0`,
`cornerFormulaTarget_holds`, and injectivity of the actual closed plumbing
homeomorphism. At depth zero, the supplied `crossChart_parent` proof itself
uses `crossChart_child` and the ORIGINAL `cross_seam_agree` quotient identity.
The same readout therefore includes time zero without a smoothness premise.

## Actual source and finite-piece construction

At `(0,τ₀)` choose the existing real crossing chart `crossIndex T w c` with
`c=(τ₀,0)`. `Q_zero` and `centre_mem` put the centre in its genuine open source.
Continuity gives an open parameter ball. The proof chooses a positive `δ`
whose CLOSED time-angle rectangle lies in that ball and meets every stated
angular/time bound.

`K=coord '' (Icc 0 δ × Icc (τ₀-δ) (τ₀+δ))` is compact by the proved joint
continuity. The global plane `g(z)=(z,0)` is smooth and maps this K into the
actual chart source. Claude's actual
`ieChartCompactPieceCoverTarget_holds` (proof `235b98763`, import
`CompactChartPiece`) produces finite GLOBAL smooth pieces. Their exact chart
labels compose with `original_readout` to give the ORIGINAL track labels.
Only continuity of Q is used; Q and the original track are not claimed smooth.

## Direct suppliers

- `ActualC3CornerFormula.cornerFormulaTarget_holds` and `radialLocalTime_pos`,
  claude-q `actual_c3_corner_formula/source/CornerFormula.lean`.
- Old depth-1↔2 `ThreeStageSmoothAtlas.collarRadius_radialInv`,
  `collarRadialInv_nonneg`, `collarRadialInv_radius`, `crossChart_parent`,
  `lcData`, `centre_mem`: claude `actual_three_stage_smooth_atlas/source/`.
- The original `Incoming.ieFamily` integration and literal `truncC3Map_inr`.
- Real `crossIndex` from completed child-boundary proof `fe23e48e9`.
- Actual compact-chart piece producer `235b98763`, claude-q
  `actual_compact_chart_piece_cover/source/CompactChartPiece.lean`.

## Verification and boundaries

Final official receipts: Target001, Coords002, Readout001, Core001, Main001,
Audit001. Each exits zero with zero warnings. Coords001 had only elaboration
errors for `Complex.mk` continuity and a redundant tactic; Coords002 proves
continuity via its real and imaginary components. Coords002 prints four
informational ring-normalization suggestions; it exits zero with no warnings.
All immutable source snapshots/receipts and final raw logs are retained.
No supplier/library rebuild occurred. The watchdog is 240 seconds/5 GiB;
Coords, Readout, Core locally cap heartbeats at 600,000.

The gate checks all owned declarations, including generated/private ones,
standard three axioms only, owned safety, unsafe-free producer dependency
closure, exact frozen target and raw discharge, and actual use of original
track, radial inverse, old crossing chart, Q-zero, and compact-chart producer.
Counts, source hashes, and supplier commit matching are in `VERIFICATION.json`.

The junction angles `0,1/2`, negative-sign local arc, and the rest of the original
parent cylinder remain separate work. The whole original child image cover is
already completed and unchanged. No whole-C3 immersion/cover, cap genericity,
Whitney/DET, or global topological Poincaré completion is claimed here.
