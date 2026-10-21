# DS171 genuine eventual shrinking of the actual native stable-slice captured set

Mathematical author DeepSeek, under the DS171 contract. The real consumer is
the `IsClassFun.extend` neighborhood argument in the original
`DG/Morse/Cancellation/Setup/Bridge.lean`: a captured point can be moved by a
real flow time into a common small model-chart neighborhood, whose constant-class
neighborhood is then pulled back by the continuous flow. This scope proves the
genuine eventual shrinking statement for the actual fixed five-model native
flow only. It does not prove the bridge, cancellation, or the original theorem.

Module: `NativeCapturedEventuallySmall`
(`source/NativeCapturedEventuallySmall.lean`).
Namespace: `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow`.

## Exact statement formalized

The context is exactly the DS170 package: `P` topological/charted
`Euclidean4`/smooth/`T2`, `U : Opens P`, `W = CappedCylinder (U : Set P)`,
`g : W → ℝ`, `a b : ℝ`, `crit : Finset W`,
`D : GradientLikeStrip fiveModel g a b crit`, and
`F : RelativeGradientFlow D`. No `Boundaryless fiveModel` instance is created
or imported. The public declaration is

```lean
theorem nativeCaptured_eventually_small
    {r : CappedCylinder (U:Set P)} {hr : r ∈ crit}
    {x : CappedCylinder (U:Set P)} (hx : x ∈ F.nativeCaptured r hr)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ T : ℝ, ∀ t, T ≤ t → F.flow t x ∈ (D.chart r hr).χ ''
      {y | morseNorm 5 y < rho ∧ negPart (D.chart r hr).hk y = 0}
```

This is for every Morse index `(D.chart r hr).k`; no index-zero hypothesis is
added. The only entry input is the literal DS170 stable-slice saturation
`F.nativeCaptured r hr`, which supplies one actual real flow time `T₀` and one
coordinate point `y₀` with
`morseNorm 5 y₀ < D.rm r hr` and `negPart hk y₀ = 0`. No new captured
definition, C∞/SC/Boundaryless hypothesis, desired attraction, terminal
classifier, pair certificate, or arbitrary tube certificate is introduced.
The witness time `T₀ + T` is an arbitrary real, because `T₀` itself is any
real and `T` is only chosen nonnegative.

## Proof method

Write `d = D.chart r hr` and unpack the supplied membership:
`F.flow T₀ x = d.χ y₀`, `morseNorm 5 y₀ < D.rm r hr`, and
`negPart d.hk y₀ = 0`.

1. The inherited actual forward stable-slice confinement
   `F.flow_mem_of_negPart_eq_zero hr hy₀ hu₀` (from the unmodified fixed
   `NativeModelFlowConfinement.lean:45`) keeps the forward orbit of
   `F.flow T₀ x` for every `s ≥ 0` in
   `d.χ '' {z | morseNorm 5 z ≤ morseNorm 5 y₀ ∧ negPart d.hk z = 0}`.
   This closed set is contained in the open `D.rm r hr` model ball. Thus the
   coordinate ODE hypothesis holds on every compact segment
   `Icc 0 (t - T₀)`; `F.hasDerivAt_symm_flow_Icc hr` supplies the actual
   derivative
   `d/dt (d.χ.symm (F.flow s (F.flow T₀ x))) =
     ModelField.modelField d.k d.r₀ (d.χ.symm (F.flow s (F.flow T₀ x)))`.
   No new confinement or compactness claim is assumed.

2. Since `morseNorm 5 y₀ ≤ d.R`, the coordinates stay in the original
   compact coordinate ball. `d.symm_mem` and `ModelField.theta_ge_of_le
   d.hr₀` give the uniform positive rate bound
   `θ₀ = (morseNorm 5 y₀ ^ 2 + d.r₀ ^ 2)⁻¹ ≤
     ModelField.theta d.r₀ (d.χ.symm (F.flow s (F.flow T₀ x)))`
   for every `s ≥ 0`.

3. The private scalar lemma `normSq_posPart_mul_le` is the small calculation
   of the reference `DG/Morse/Strip/Terminal.lean:22-53`, restated for the
   already loaded five-dimensional `ModelField` lemmas and kept at arbitrary
   `d.k`. It integrates the actual derivative estimate
   `d/dt ‖posPart d.hk γ‖² = -2 θ ‖posPart d.hk γ‖²`
   against the uniform rate `θ₀` and yields
   `‖posPart d.hk (γ T)‖² * (1 + 2 θ₀ T) ≤ ‖posPart d.hk (γ 0)‖²`.
   This is a private auxiliary declaration; it does not export a duplicate
   generic terminal layer and does not require `Boundaryless`.

4. Choose `T = morseNorm 5 y₀ ^ 2 / (2 θ₀ rho ^ 2)`. For every
   `t ≥ T₀ + T`, put `s = t - T₀ ≥ T`. The scalar estimate gives
   `‖posPart d.hk z‖² < rho ^ 2` at the coordinate representative `z` of
   `F.flow t x`. The confinement also gives `negPart d.hk z = 0`, so
   `morseNorm_sq_eq_negPart_add_posPart` collapses to
   `morseNorm 5 z ^ 2 = ‖posPart d.hk z‖² < rho ^ 2`, hence
   `morseNorm 5 z < rho`. This is exactly the required chart-image statement,
   including stable-slice membership at the same arbitrary index.

## Evidence and fixed dependencies

- Main build: `build/NativeCapturedEventuallySmall-001.json` / `.log`,
  exit code `0`, empty log, official Lean 4.35.0 with the prepared
  `environment/build.py` and Mathlib pin
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Strict all-owned audit: `build/Audit-001.json` / `.log`, exit code `0`.
  The audit reports `MODULE NativeCapturedEventuallySmall 3`, `COUNT 3`,
  every owned declaration certified with transitive axiom set
  `#[propext, Classical.choice, Quot.sound]`, and no owned axiom,
  `unsafe`, `partial`, or `implementedBy` declaration.
- The audit's `#check` of the terminal declaration prints exactly the
  statement above, including arbitrary `d.k`; `#print axioms` reports
  `[propext, Classical.choice, Quot.sound]`.
- Imported fixed module, unmodified: `NativeBasinCaptured` from DS170 commit
  `11a5c82eb4fa9c703990d0cfa3af24e91c68d41b`, source SHA-256
  `1cbffbc188fcb3e296f891965f950fdb468114a20512fd5e9947dd8d1d501abc`,
  olean SHA-256
  `2f5d5f13de6d7dc0aff0cac83231ecd1ef6af919bbf9fac8ac7682d7e3941fa6`.
- Inherited `NativeModelFlowConfinement` from the fixed native supplier
  `ff37ddebe2440f0f11897ca7529f34c79ab7acb8` (matching the inherited
  `4852636` integration), source SHA-256
  `d58b053efc7f9c2e425464d69c56269b042fc29996c28331cc4793cd81ef006d`,
  olean SHA-256
  `4fc5c8518375433a3e9a34dce5b36401eec0237ccd22b8f25b4d28304544dafd`.
- Read-only guidance only: `NativeIndexZeroBasinTube` from
  `48c3b96468e27f69cbe67cf44f53d1a40f7f71fe`, source SHA-256
  `e263c839bd9b75c48fcc2d686e19452653f65078c66ab284858d4f1257dff272`,
  olean SHA-256
  `333561e4c241be77a54b349e0554aa93c693275cfc1f652bfce94ddbdbe69adc`.
  Its private index-zero scalar estimate was used only as a proof template;
  the present theorem has no index-zero assumption.

Neither supplier source nor any inherited library was modified or rebuilt.
No whole-library rebuild was performed. The first official build attempt
passed; there are no failed build receipts to preserve in this scope.

## Non-claims

This scope does not prove the original `Bridge.lean` bridge, cancellation,
a classifier, an arm/partner, terminal behavior for non-stable points, the
`native_uniform_exit` block owned by Codex, or the Poincaré theorem. It does
not assert openness of `nativeCaptured` and does not add any new assumption
beyond the literal DS170 membership and the fixed actual context. Root owns
all Git action; no Git, Desktop, account, payment, API, model, or permission
operation was performed.
