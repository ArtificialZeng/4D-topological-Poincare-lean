# Resume 004 specification: native integral curves on the same capped W

The frozen supplier is `Poincare4D.RegularSlabFields.exists_compact_native_regular_slab_field`, integrated by `exists_actual_joint_handles_and_regular_fields`. Its witness V is smooth, compactly supported, normalized/nonzero on the entire original regular g-slab, and satisfies `dheight(V)=0` on the two actual ends. All prior sources and evidence, including resume-003, are read-only; independent review remains pending. The actual native model is `J=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)` and W is the literal `CappedCylinder (U:Set P)`.

## Inspected interfaces and exact first producers

Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt` already supplies local existence at genuine interior points. Its `isMIntegralCurveAt_eventuallyEq_of_contMDiffAt` uses an interior assumption to obtain ambient local Lipschitz bounds. However `ContDiffWithinAt.exists_lipschitzOnWith` supplies relative local Lipschitz bounds on the convex `range I`; every real `ModelWithCorners` has `I.convex_range`. Integral curves remain in the model range. This gives the first exact new theorem without any boundaryless or extension premise:

```
[IsManifold I 1 M]
(hV : ContMDiffAt I I.tangent 1 (fun x => ⟨x,V x⟩) (γ t₀))
(hγ : IsMIntegralCurveAt γ V t₀)
(hδ : IsMIntegralCurveAt δ V t₀)
(h₀ : γ t₀ = δ t₀)
: γ =ᶠ[𝓝 t₀] δ
```

This is a uniqueness theorem, not an existence claim. Its actual consumer is uniqueness of trajectories of the frozen same-W V, including boundary trajectories. Extend it to connected time intervals by the standard open/closed equality argument.

For actual end existence, derive smooth trace vector fields from V on original P and U using the actual end inclusions and zero height derivative. Construct actual native integral curves through both ends from the existing boundaryless local ODE on P/U; use the proved uniqueness to show preservation of the actual boundary by any same-W solution. Together with the existing interior theorem, the intended concrete producer is:

```
∀ z : W, ∃ γ : ℝ → W, γ 0 = z ∧ IsMIntegralCurveAt γ V 0
```

No such existence statement, native flow, completeness, or slab product is an input. Original c/hc smoothing is retained by the supplier. Existing nonempty cap and slab-point witnesses are unchanged; trajectories must start at any specified original z, so an empty-domain/empty-stratum replacement cannot satisfy the intended result.

## Joint dependence / product route and limits

The reference `DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary` proves a genuine local smooth extension from `ContDiffOn` on an open subset intersected with a closed halfspace. Its dependency sources must be compiled/audited if used. Such an extension is a viable route to jointly smooth local flows; compatibility with the actual coordinate representative and boundary invariance must be proved. Alternatively the actual end restriction may close existence without that extension. No extension hypothesis will be silently added to the actual consumer.

After local existence/uniqueness/dependence and end preservation, compact support should give completeness and the desired entire-slab product `(g ⁻¹' {a})×Icc a b ≃ₜ g ⁻¹' Icc a b` via `(x,t)↦flow(a-t)x`. Neither completeness nor that product is yet proved. The existing `levelSetCollarHomeomorph`/`exists_regular_band_homeomorph` reference consumers still require a boundaryless flow pipeline. A lower-sublevel union one handle is a different target. Each verified milestone and each remaining obligation will be recorded separately.
