# Resume006 specification

Supplier: frozen `Poincare4D.NativeBoundaryFlow.exists_actual_joint_handles_and_native_complete_dynamics` (resume005/ActualNativeCompleteDynamics.lean), from the original h,p,c,hc and the literal native capped W. Its `HasAllNativeRegularSlabCompleteDynamics U g f₀ f₁` provides one smooth compactly supported V on each original band regular in all three strata, with dg(V)=-1 on the ENTIRE closed band, global -1≤dg(V)≤0, actual height tangency, old native dynamics and `HasNativeCompleteSolutionFamily U V`.

The complete family Φ already has all-time original native differential equation, identity, flow law, separate end and support invariance, stationarity outside the EXACT compact support and full-W local joint smoothness near (0,p). No continuity, confinement, flow or homeomorphism certificate is to be added. First derive arbitrary-time joint continuity using a finite cover of the support, its open stationary complement, finite subdivision and the proved flow law. Then derive scalar bounds and exact rate from the ORIGINAL derivative equations, proving trajectory confinement rather than assuming it.

Exact terminal producer: `Poincare4D.NativeRegularSlabProduct.exists_actual_joint_handles_and_native_regular_slab_products h p c hc`. Retain every literal original U,W,g,f₀,f₁,K,ℓ,D,R,S, nonempty cap, all controls, original product boundary formulas and simultaneous handles. Append, for every a<b regular in all THREE original strata, the actual homeomorphism

```
H : ({x : W // g x = a} × {t : ℝ // t ∈ Icc a b})
      ≃ₜ {z : W // g z ∈ Icc a b}
```

with actual underlying map `H(x,t)=Φ x (a-t)` and inverse `z ↦ (Φ z (g z-a),g z)`. Prove both inverses, joint continuity, level formula `g(H(x,t))=t`, and separate bottom/top membership iff. Use the same V and actual complete family; the original native J/atlas stays unchanged. c/hc remains the original genuine smoothing input. This is the whole original slab, never a lower-sublevel-plus-one-handle replacement.

Nonvacuity: a<b is explicit; original nonempty cap and all original witnesses survive. No slab emptiness or new product map is assumed. The a-level and slab subtypes are literal originals; an empty slab, if it occurs for an actual level choice, is not used as a substitute for the uniform theorem over all regular bands.

Only resume006 may be written. Prior mathematical closure is reused read-only, with exact source/object hashes and actual loader resolution. Every new whole source will be compiled with official Lean4.35 into an isolated prefix and every owned declaration, including private/generated/auditor declarations, receives native collectAxioms plus safety checks. Only propext/Classical.choice/Quot.sound are allowed. No sorry/admit/axiom/unsafe/partial/implemented_by, no Boundaryless W, no new smoothing input. Original Poincare remains incomplete; root alone reviews/integrates.
