# Resume 005 specification

The unchanged supplier is `Poincare4D.RegularSlabFields.exists_compact_native_regular_slab_field`, integrated into `NativeFlow.exists_actual_joint_handles_and_native_local_dynamics`. Field5 is root accepted; resume004 local native dynamics is frozen and under independent review. All prior sources/evidence are read-only. The same original native W, g, V, both ends, compact support, slab, and all controls are retained. Original c/hc remains the sole compatible-smoothing input.

The target is a uniform-time family of native integral curves on an open neighborhood O of each z **in W**, jointly continuous (preferably smooth) in time and initial point, including interior initial points at an end. End-only neighborhoods do not meet the target. The eventual consumer is the level-preserving homeomorphism from the original a-level × [a,b] onto the entire original closed g-slab, respecting both ends.

## First exact producer and inspected reference

`DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary` takes `ContDiffOn ℝ ∞ f (A ∩ (univ ×ˢ Ici 0))`, with A open in E×ℝ and (p,0)∈A, and produces an actual smooth extension on a smaller open neighborhood agreeing on that halfspace. It is proved in `Analysis/Calculus/SmoothExtension/HalfSpaceExtension.lean` from BorelHalfLine.Parametric. The theorem has no native manifold or flow hypothesis. Its native compiled object is absent, so required reference sources will be rebuilt unchanged only into this task's output and every newly compiled declaration audited.

The original model is J=(𝓘(ℝ,Euclidean4)).prod (𝓡∂1), with ambient space Euclidean4×EuclideanSpace ℝ (Fin 1). Define the explicit continuous linear equivalence L to Euclidean4×ℝ using `PiLp.equivOfUnique` on the last factor. Prove L maps `range J` exactly to `univ×ˢIci 0`, and native boundary points have normal coordinate zero. For the actual extended chart e=extChartAt J z, the coordinate expression is

```
X_z(q) = L ((trivializationAt E (TangentSpace J) z)
  ⟨e.symm (L.symm q), V (e.symm (L.symm q))⟩).2.
```

Derive its smoothness on the actual transformed chart target from native smoothness of V. Derive an ambient open A with A∩halfspace contained in that target using its proved relative openness; **no ambient ball contained in a halfspace chart target is assumed**. Supply these actual hypotheses to HalfSpaceExtension. The intended first result produces G, its smoothness and agreement with this exact X_z, and the actual chart-domain compatibility; none is an input certificate.

Use a smooth cutoff if needed to invoke the existing Euclidean local ODE and joint-dependence producer. Then prove confinement to the halfspace from the actual end solutions and uniqueness, and transport back to the native atlas. Full-neighborhood confinement is an obligation, not an assumption. If a later step cannot be completed in this bounded gate, record its exact signature separately.

Nonvacuity: z is any specified original boundary point, the extension neighborhood contains its actual coordinate, and the halfspace intersection corresponds to an open W-neighborhood containing z and nearby native interior points. No empty or substituted slab/manifold/vector field is permitted. All new source modules must compile with official Lean4.35 and all their private/generated declarations (plus freshly compiled unchanged prerequisites) must pass native collectAxioms with only propext/Classical.choice/Quot.sound; no own axiom, unsafe, partial, or implemented_by.
