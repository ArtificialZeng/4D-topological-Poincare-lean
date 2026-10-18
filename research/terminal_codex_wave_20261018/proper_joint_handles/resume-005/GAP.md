# Remaining same-W regular-slab product obligation

The former resume004 full-W-neighborhood gap is now proved by
`Poincare4D.NativeBoundaryFlow.exists_capped_joint_integralCurves`.
`exists_capped_uniform_local_time` takes a finite open cover of the exact
compact `tsupport V`, plus the proved stationary solution off that support.
`exists_capped_global_integralCurve` then applies the native adaptation of
UniformTime, using the already accepted native uniqueness theorem. No
Boundaryless assumption on W appears in these producers.

`exists_capped_complete_solution_family` constructs one actual global family
Φ for that same V. It proves Φ(x,0)=x, the original native differential equation
for all real time, the flow law Φ(x,t+s)=Φ(Φ(x,s),t), both original end membership
iffs, support membership iff, stationarity off support, and joint **smooth**
dependence near (0,p) on an open neighborhood in the full original W, for every
p. Thus neither end-only parameter dependence nor pointwise local existence is
the remaining obstruction.

## First exact missing producer

The complete family has not yet been proved jointly continuous at arbitrary
(t,p). The next producer should strengthen the EXISTING proved family to

```
∃ Φ : W → ℝ → W,
  (∀ x, Φ x 0 = x) ∧
  (∀ x, IsMIntegralCurve (Φ x) V) ∧
  (∀ x s t, Φ x (t+s) = Φ (Φ x s) t) ∧
  Continuous (fun q : ℝ × W => Φ q.2 q.1) ∧
  (∀ x t, (Φ x t ∈ range bottom ↔ x ∈ range bottom) ∧
            (Φ x t ∈ range top ↔ x ∈ range top))
```

The hypotheses remain ONLY the actual native smoothness, actual height
tangency and compact support already proved for V. The displayed output must
not become a new input certificate. Smooth dependence for all time is stronger
than the needed topological conclusion and is not necessary.

A concrete continuation is to use the already proved full-W local smoothness
of the same complete family near (0,p). A finite cover of `tsupport V`, together
with the open stationary complement, gives joint continuity on one uniform
time strip. The proved flow law and a finite subdivision of any time then give
global joint continuity. This argument is not yet formalized in this batch.
No additional deep geometric premise or smoothing input has been identified
for this step; it is an outstanding Lean proof obligation.

## Entire original closed slab consumer

The exact integrated supplier is
`exists_actual_joint_handles_and_native_complete_dynamics h p c hc`.
Its `HasAllNativeRegularSlabCompleteDynamics U g f₀ f₁` retains the original
capped W, native J=(𝓘(ℝ,Euclidean4)).prod(𝓡∂1), original g, all original compact
exhaustions/levels/retractions/controls and joint handles. On each band regular
in all THREE original strata, ONE V has all original field conditions,
`HasNativeLocalDynamics U V`, and `HasNativeCompleteSolutionFamily U V`.
The original compatible puncture smoothing c/hc remains explicit and is not
discharged by this task.

For a<b, the missing homeomorphism is literally

```
{x : W // g x = a} × {t : ℝ // t ∈ Icc a b}
  ≃ₜ {z : W // g z ∈ Icc a b}
```

with forward underlying map `H(x,t)=Φ x (a-t)` and inverse
`z ↦ (Φ z (g z-a), g z)`. Both maps must be proved well-defined and continuous,
mutually inverse, level preserving, and to preserve membership in each
original end separately.

The rate identity still needs to be proved along the complete trajectories:
`g (Φ x s)=g x-s` whenever `g x` and `g x-s` lie in the original closed band.
The retained global derivative bounds -1≤dg(V)≤0 give the intervening band
confinement, and the retained dg(V)=-1 ON THE ENTIRE original closed slab then
gives this identity. The native time derivative, smooth g and all original
normalization data are already available; no curve staying in the slab is to
be assumed. This scalar argument, global joint continuity, and the actual
subtype homeomorphism are not claimed proved here.

This target is the **entire original slab**, not a lower sublevel union one
handle. Full handle crossing, the Freedman product/DET obligations, compatible
smoothing and the original Poincare theorem remain incomplete. This bounded
author gate closes actual full-neighborhood local geometry and native
compact-support completeness; it does not claim the slab product.
