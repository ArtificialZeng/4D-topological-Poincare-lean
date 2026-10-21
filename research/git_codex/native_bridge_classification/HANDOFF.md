# Root handoff

Author internal Codex `/root/proper_next_consumer`; root alone owns Git. Core math and all successful source bindings are frozen. Use exact `host-files.txt` relative to `/Users/zeng/Lean4D-worktrees/codex`.

## Exact terminal contract

Namespace `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow`; actual ambient parameters P/U, W=CappedCylinder(U:Set P), g, original finite crit, a,b, original GradientLikeStrip fiveModel g a b crit and actual RelativeGradientFlow F. Ambient P is smooth charted Euclidean4, T2. No Boundaryless instance.

```lean
theorem exists_cls (hg : ContMDiff fiveModel 𝓘(ℝ, ℝ) ∞ g)
    (hinj : InjOn g (crit : Set (CappedCylinder (U:Set P))))
    (harms : F.nativeArmsAgree) :
    ∃ cls : CappedCylinder (U:Set P) → Option (CappedCylinder (U:Set P)),
      (∀ x∈F.bottom, cls x=none) ∧
      (∀ p hp,(D.chart p hp).k=0 → ∀ x∈F.indexZeroBasin p hp,cls x=some p) ∧
      (∀ x t,cls (F.flow t x)=cls x) ∧
      ∀ x,g x∈Icc a b → ∀ᶠ y in 𝓝 x,cls y=cls x
```

Full elaborated parameter types, all nineteen named declaration types and their axiom sets are in TerminalTypes.txt. Audit001 enumerates ALL46, not just the final theorem. Actual direct dependencies, source paths, source SHA256 and exact fixed Git blobs are recorded in DIRECT_DEPENDENCIES.json / environment/compile-bindings.json. DS171 fixed524622701175c7ae7d752433a85ffc7b165a9c98 is genuinely consumed in NativeBridgeClassExtend both for an eventual small neighborhood and for excluding the new captured set near a lower captured orbit. UniformExit fixedf8f36c3dceaff3b354df075e261d2bd3b3bd5d9a is genuinely consumed for nonstable points.

## Independent immediate consumer and remaining geometry

`native_bridge_consumer/NativeBridgeExistence.lean` will use this frozen classifier in the original Bridge539 logic, first deriving nativeArmsAgree from the noGoodPair alternative. It retains the original substantive geometric inputs, along the already produced terminalEpsilon(D,q):

```lean
(hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ρ : ℝ} (hρ : 0<ρ)
(hidx : ∀ p hp q hq,(D.chart p hp).k<(D.chart q hq).k → g p<g q)
(harm : ∀ p hp q hq,(D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
  ∀ x∈(D.chart q hq).χ '' (D.chart q hq).leftModelSphere (terminalEpsilon D q),
  ∀ t,0≤t → F.flow t x∉(D.chart p hp).χ '' {y | morseNorm 5 y<ρ})
(hinj : InjOn g (crit:Set W))
(hconn : ConnectedSpace (g ⁻¹' Icc a b)) (ha : (g ⁻¹' {a}).Nonempty)
{p₀ : W} (hp₀ : p₀∈crit) (hk₀ : (D.chart p₀ hp₀).k=0)
⊢ ∃ p q hp hq,F.nativeGoodPair p q hp hq
```

`harm` is NOT currently produced from actual R. Reference EqualIndexPosition1581 leftSphere_direct uses the same true geometric avoidance. Current ActualNativeGeneralPosition26 requires a STRICT index inequality, hence cannot supply the 1=1 case. Claude independently owns true CL-NATIVE-EQUAL-INDEX: finite two-point Sard-image avoidance (reference EqualIndexPosition78/87) followed by the real field/flow perturbation (99/326), and then a required finite all-pairs stage. Such a construction changes D/F and must preserve actual physical ends; it cannot be silently attached as a property of today's F.

Compactstrip connectedness, lower resident instantiation, zero-index seed, actual successful pair, isolation/cancellation, and working-level SC remain separate actual inputs/goals. The global original Freedman/Whitney/DET/2–3 cancellation objective remains unchanged.
