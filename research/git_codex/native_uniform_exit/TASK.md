# Actual native uniform exit

Root-authorized exclusive scope. The SAME original `W := CappedCylinder (U:Set P)`, original `g`, `D : GradientLikeStrip fiveModel g a b crit`, and its actual end-preserving `F : RelativeGradientFlow D` must be retained. No Boundaryless, desired uniform-exit or all-orbit-control certificate, SC, replacement D/F or generic adapter input.

The intended native reference Terminal:484 target is:

```lean
(hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
(r : W) (hr : r∈crit) {eta : ℝ}
(heta : 0<eta) (hrm : 8*eta<D.rm r hr^2)
{O : Set W} (hO : IsOpen O)
(hSO : F.leftSphere r hr eta (g r-eta) ⊆ O) ⊢
∃rho>0, ∀y, morseNorm 5 y<rho → negPart (D.chart r hr).hk y≠0 →
  ∃t, 0≤t ∧ F.flow t ((D.chart r hr).χ y)∈O ∧
    g (F.flow t ((D.chart r hr).χ y))=g r-eta
```

Before implementing that target, prove the actual trajectory endpoint belongs to the original `leftTube eta width`, including exact normal-form level and product control. Use the existing actual `F.exists_exit_desc`, its controlled trajectory, `F.hasDerivAt_symm_flow_Icc`, and the existing pure-model `normSq_negPart_mul_posPart_const`; then use actual `F.exists_leftThick_subset`. Never supply the desired leftTube/exit membership as a hypothesis.

Direct fixed suppliers are recorded in DIRECT_DEPENDENCIES.json BEFORE source implementation: NativeModelFlowExits at ff37ddebe2440f0f11897ca7529f34c79ab7acb8; NativeThickFlowRegions at 4852636ff04237b0797f7ca9b058712eaa1f99bf. Both exact source blobs match those commits. Reuse their already compiled official435 objects; inherited environment is terminal f36309cd911f2b0d21e12b3fd5b6855eb1fe2f5d. No library rebuild or Git mutation.

The separate general captured_eventually_small block is only specified for root/DS dispatch in DS_STABLE_SLICE_SPEC.md. Do not implement or duplicate that block here. Real Bridge.IsClassFun.extend consumes both it and the actual uniform exit proved here.
