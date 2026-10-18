# Exact remaining native-flow obligation

The proved consumer is `Poincare4D.NativeFlow.exists_actual_joint_handles_and_native_local_dynamics` in `ActualNativeLocalDynamics.lean`. It retains the original field producer and appends `HasAllNativeRegularSlabDynamics` on the very same W and g. The new geometry is produced from smoothness and the original height-tangency equation, not supplied as a flow hypothesis.

The next missing producer, for that same compactly supported V, is:

```
∀ z : W, ∃ O : Set W, IsOpen O ∧ z ∈ O ∧ ∃ ε > 0,
  ∃ Ψ : W → ℝ → W,
    (∀ p ∈ O, Ψ p 0 = p) ∧
    ContMDiffOn (𝓘(ℝ,ℝ).prod J) J ∞
      (fun q : ℝ × W => Ψ q.2 q.1) (Ioo (-ε) ε ×ˢ O) ∧
    (∀ p ∈ O, ∀ t ∈ Ioo (-ε) ε,
      HasMFDerivAt 𝓘(ℝ,ℝ) J (Ψ p) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Ψ p t))))
```

Here `J=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)` with `CappedBoundary.cappedChartedSpace U`. For z at an end, O must be open in **W**, including interior initial points. The new joint end theorems only have O open in P or U. They cannot be substituted for this producer, and this missing signature is not introduced as a Lean assumption anywhere in the new consumer.

`DifferentialGeometry.Analysis.ODE.local_flow_jointSmooth_and_integralCurve` in `Analysis/ODE/TimeDependentFlow/SmoothDependence/Manifold.lean:435` requires `[I.Boundaryless]`. Its proof uses an ambient ball contained in the extended-chart target, unavailable at a native boundary point. The exact existing smooth-extension theorem `DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary` in `Analysis/Calculus/SmoothExtension/HalfSpaceExtension.lean` extends `ContDiffOn` on an open subset intersected with a closed halfspace. To use it here, one must still derive its hypothesis for the coordinate representative of this V in the actual native product chart, identify the native model range with a closed halfspace, and prove extension agreement and flow confinement. None of those missing compatibility steps is assumed or claimed proved by this deliverable.

The new `exists_product_end_trace` already proves zero interval component and smoothness of the end trace through the actual product partial diffeomorphism. The new uniqueness theorem works directly with relative local Lipschitz control on the convex native model range. Thus actual end solutions can establish invariance for a future extended coordinate flow by uniqueness, once that flow and its native restriction have been constructed.

After a full-neighborhood uniform-time producer, finite covering of the original compact `tsupport V` and the proved stationarity outside support should give a uniform local time on W. Mathlib `IntegralCurve/UniformTime.lean` is presently stated with `BoundarylessManifold`; its uses of uniqueness can be replaced by the native uniqueness proved here. This generalization is not yet compiled. Compact trapping alone is not claimed to establish completeness.

Only after native completeness and joint dependence can the existing regular-band construction be ported: `(x,t) ↦ flow (a-t) x`, with inverse `z ↦ (flow (g z-a) z, g z)`. The intended target is the ENTIRE original `g ⁻¹' Icc a b`, with both actual ends respected. It is not the lower sublevel union one handle. Full handle crossing, Freedman product/DET, smoothing, and the original Poincare theorem remain incomplete.
