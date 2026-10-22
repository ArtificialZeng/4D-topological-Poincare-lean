# L1 handoff to W11: actual full-cutoff radial root

Status: **CP1 + CP2 proved, compiled, and sealed; ready for parent review and commit.** Official Lean 4.35.0; `AuditCutoffRadial-002` checks ALL81 / 9 mathematical modules with the standard three axioms and declaration safety. Accepted logs have zero warnings. Use the exact accepted environment in `environment/environment.json`, with this scope's `objects` first. No source changes remain in progress.

## Imports and original data

Import `CutoffRadialSmoothConsumer` for the selected-root, differential, and smooth-extension interfaces. Also import `CutoffRadialConsumer` when the expanded CP1 consumer is desired. Namespace: `Poincare4D.ActualCutoffRadialRoot`.

Inputs are the original `q : RoundingData D η` for `D : MorseChart 5 2 (by decide) c I f`, `b : ℝ`, `hb : 0 < b`, and `hq : ActualJointRoundingContract.Ratios q b`. For an original index-two critical point, align the dependent type of the same original `A.qI p` using its index equality, and supply the original `A.ratiosI p`; this task does not choose a replacement Morse chart or rounding record. Its `c` is the original chart critical value, and the model family itself is the original relative sublevel equation.

## Selected root interface

- `Neg = EuclideanSpace ℝ (Fin 2)`, `Pos = EuclideanSpace ℝ (Fin 3)`.
- `radialPoint u y w = recombine (by decide : 2 ≤ 5) u (Real.sqrt w • y)`.
- `radialRoot q b hb hq t a` is the unique scalar root on `0 ≤ a ≤ 3b/4`, `t ∈ Icc 0 1` (totalized to zero outside that domain).
- `radialRoot_spec q hb hq ha0 ha ht` gives membership in `[cap q a,a+b/2]` and `scalar q t a root = 0`.
- `radialRoot_unique q hb hq ha0 ha ht` identifies any scalar zero with this root, without a candidate-root interval hypothesis.
- `radialRoot_zero` and `radialRoot_one` give respectively `cap q a` and `a+b/2`.

For actual negative-coordinate parameters use `jointRoot q b hb hq p`, where `p : ℝ × Neg` and `hp : p ∈ parameterSet b`. The directly compiled helpers are:

- `jointRoot_positive q hb hq p hp`.
- `jointRoot_actual_model q hb hq p hp y hy`: the literal original `modelSublevelFamily` is zero at `radialPoint p.2 y (jointRoot ... p)`.
- `jointRoot_actual_norm_bound q hb hq p hp y hy`: model norm squared is at most `2b` and `2b < q.R₁²`.
- `jointRoot_contDiffOn q b hb hq`: genuine joint `C∞` regularity on all of `parameterSet b`.
- `actualCutoffRadialSmoothTarget_holds q b hb hq p hp`: a positive smooth local extension near `p`, agreeing with the root inside `parameterSet b`, and solving the actual model equation near `p` for every unit positive direction. This is available at `t=0`, `t=1`, and the closed disk rim.

The smooth extension interface is appropriate when an open neighborhood is needed; the totalized root itself is not asserted smooth outside the closed domain.

## Differential and geometry interface

`actual_model_eq_scalar` is the exact full-cutoff model identity. `actual_radial_derivative` computes the spatial derivative on the positive radial vector. `actual_radial_derivative_ge` proves its lower bound `w` for `0 ≤ w`, `t ≤ 1`, and `‖u‖² ≤ 3b/4`; `actual_time_derivative_le` gives the time bound `−b/8`. These are model derivatives, not unproved native-chart transport claims.

The radius partial is exported as `scalar_hasDerivAt_radius`, `scalarSlope_ge`, `jointScalar_partial_radius`, and `jointScalar_partial_invertible`. These prove the full-cutoff denominator positive, including the transition region.

Root trajectories need not lie in the inner cutoff ball. The proved numerical bounds are `8b/5 ≤ q.R₀²` and `18b/5 < q.R₁²`, with the trajectory bound `‖radialPoint‖² ≤ 2b < q.R₁²`. Do not substitute `q.R₀²=2b`, discard the cutoff, or replace the actual root by an affine interpolation in `t`.

## Evidence and remaining work

`VERIFICATION.json` binds every accepted local source/snapshot/object/log; `SUPPLIER_PINS.json` distinguishes separately pinned inherited sources/objects from new local build bindings; `HOST_MANIFEST.json` retains all attempts. Both frozen target files are unchanged. `MANIFEST.json` inventories this scope. The parent owns Git recording.

The next actual producer must still build and patch the normalized native radial field, compare its flow to this root through chart transport and ODE uniqueness, control the actual `S` and `B` choices, and prove the original tube correction statement. No same-level isotopy, prescribed Whitney framing, DET, or full Freedman completion follows merely from this L1 handoff.
