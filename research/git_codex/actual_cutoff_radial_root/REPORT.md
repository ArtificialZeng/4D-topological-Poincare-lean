# Actual full-cutoff radial root: CP1 and CP2 proved

**Author result: PASS for the frozen raw model-root and joint-smoothness statements.** Both expanded original-input consumers compile with official Lean 4.35.0. The final all-owned gate checks 81 declarations across 9 mathematical modules, including private/generated declarations; only `propext`, `Classical.choice`, and `Quot.sound` occur. No owned axioms, unsafe/partial declarations, or `implementedBy` overrides were found. All 10 accepted build logs have zero warnings. Independent peer review and human certification of the full original Freedman semantics were not performed in this author task.

## Exact scope and raw inputs

The task is the model-root component of integration contract `1fa4b804032e078f36ef0efbf39cce65812b9e1e`. Sources are exclusively in this new directory. The original data are an index-two, five-dimensional `MorseChart D`, its actual `RoundingData D η` named `q`, `0 < b`, and `ActualJointRoundingContract.Ratios q b`. For the root, the parameter assumptions are precisely `t ∈ Icc 0 1` and `‖u‖² ≤ 3b/4`, with `u : EuclideanSpace ℝ (Fin 2)`. No root, regularity, field, successful transport, or isotopy is an input.

The frozen statements are [CutoffRadialTarget.lean](source/CutoffRadialTarget.lean) and [CutoffRadialSmoothTarget.lean](source/CutoffRadialSmoothTarget.lean). Their hashes remain respectively:

- `d40c6745f3459d7f4ed8cee495e1ad57627fbb8647110a62bdd3f2048cfdea1d`
- `7050310e79d2f570b75c3531e067f19340c3661c13fef6b7deb6f085c7eec021`

## CP1: the actual full-cutoff model

Write `a = ‖u‖²`, `C = smoothCap q.ε q.r q.δ a`, `Δ = q.R₁² − q.R₀²`, and

```text
χ(a,w) = Real.smoothTransition ((a+w−q.R₀²)/Δ)
β(a) = C−a+2q.ε
F(t,a,w) = (w−((1−t)C+t(a+2q.ε))+(1−t)β(a)χ(a,w))/2.
```

`actual_model_eq_scalar` proves that this is the literal original `modelSublevelFamily` at `radialPoint u y w = recombine u (sqrt w • y)` for every unit `y : EuclideanSpace ℝ (Fin 3)` and `w ≥ 0`. The cutoff term is retained throughout.

The original ratios give `q.ε=b/4`, `q.r²=b/4`, and the cap estimates `b/5 ≤ C ≤ b/4` and `a−b/2 ≤ C`. Hence `β ≥ 0`. The numerical fields of the actual rounding record yield `8b/5 ≤ q.R₀²` and `18b/5 < q.R₁²`; no equality `q.R₀²=2b` is asserted. Monotonicity of the actual transition function gives strict monotonicity of `w ↦ F(t,a,w)` on all real `w` when `t ≤ 1`. Its endpoint signs on `[C,a+b/2]` give existence by the intermediate value theorem and uniqueness by strict monotonicity.

`actualCutoffRadialTarget_holds` in [CutoffRadialRoot.lean](source/CutoffRadialRoot.lean) proves all requested conclusions:

- A single root `w ∈ [C,a+b/2]`, valid for every unit positive direction, with `b/5 ≤ w` and `0 < w`.
- Uniqueness in the frozen target interval for the actual model equation.
- Actual model norm squared at most `2b`, and `2b < q.R₁²`.
- Actual model spatial derivative on the positive radial vector at least `w`.
- Actual model time derivative at most `−b/8`.

The selected root `radialRoot` has its own specification, uniqueness for every scalar zero, and the exact endpoints `radialRoot ... 0 a = C` and `radialRoot ... 1 a = a+b/2`. The expanded `original_rounding_expanded_consumer` repeats the original q/Ratios statement with the literal original model equation.

## CP2: actual parametric IFT

[CutoffRadialDifferential.lean](source/CutoffRadialDifferential.lean) proves joint smoothness of `(t,u,w) ↦ F(t,‖u‖²,w)` and the actual radius partial derivative

```text
∂w F = (1 + (1−t)β(a) smoothTransition'((a+w−q.R₀²)/Δ)/Δ)/2 ≥ 1/2.
```

Its continuous-linear-map inverse is constructed from this nonzero slope. It is then passed to mathlib's genuine `ContDiffAt.implicitFunction`; invertibility is a proved conclusion rather than an additional raw hypothesis.

`actualCutoffRadialSmoothTarget_holds` in [CutoffRadialSmooth.lean](source/CutoffRadialSmooth.lean) supplies a positive smooth local extension near every point of the **closed** parameter domain

```text
parameterSet b = { (t,u) | t ∈ Icc 0 1 ∧ ‖u‖² ≤ 3b/4 }.
```

The local extension solves the literal original model equation in a neighborhood, for every unit positive direction. Strict uniqueness identifies it with the already selected root on the closed domain. This also handles the time endpoints and disk rim. `jointRoot_contDiffOn` proves `ContDiffOn ℝ ∞ (jointRoot q b hb hq) (parameterSet b)`.

The totalized selection is zero outside its domain; global smoothness of that totalization is neither needed nor claimed. The local IFT extensions are the proper neighborhood API. [CutoffRadialSmoothConsumer.lean](source/CutoffRadialSmoothConsumer.lean) supplies the expanded raw smoothness consumer plus selected-root positivity, the actual model equation, and the actual norm bound.

## Reproducible evidence

The accepted receipts are `CutoffRadialTarget-001`, `CutoffRadialScalar-004`, `CutoffRadialModel-002`, `CutoffRadialRoot-002`, `CutoffRadialConsumer-001`, `CutoffRadialSmoothTarget-001`, `CutoffRadialDifferential-003`, `CutoffRadialSmooth-001`, `CutoffRadialSmoothConsumer-001`, and `AuditCutoffRadial-002`. [VERIFICATION.json](VERIFICATION.json) binds each current source, build snapshot, object, log, and environment. The final gate receipt hash is `f82f4cfce69b39087ab528daa03dd82f0398fe567119c5a30a2a56e2f9506e1d`; its log hash is `3091491c83a7a2de932b5cfcbfd6bdf496fc7c746994642abf688d6ede005ef9`.

[SUPPLIER_PINS.json](SUPPLIER_PINS.json) pins the named original rounding/model and mathlib IFT sources and the actual first-resolved inherited objects separately. No dependency rebuild or new source-to-object certificate for those inherited suppliers is claimed. The final all-owned axiom gate follows the actual imported proof dependency closure. [HOST_MANIFEST.json](HOST_MANIFEST.json) records the compiler, accepted local source/object bindings, and all attempt receipts. Six unsuccessful proof-development attempts, the earlier warning-bearing root attempt, and the historical CP1 gate remain preserved. `CHECKPOINT01.json` is historical CP1 evidence; `CHECKPOINT_FINAL.json` is the final CP1+CP2 status.

## Downstream boundary

This task proves the model root component required by W11. Native same-chart field construction and global patching, comparisons with the actual suspension `S` and band transport `B`, ODE uniqueness, and the original unconditional `fullTubeCorrectionTarget` remain downstream obligations. Prescribed Whitney framing, DET, and the full original Freedman theorem are outside this acceptance. No Git operations, new model launches, or foreign source writes were performed.
