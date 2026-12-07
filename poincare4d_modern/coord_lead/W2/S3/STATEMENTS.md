# Full Lean interface statements for the main new/closed links

Only definitions and theorem signatures from successful builds are recorded here; proof bodies are in the listed source. Namespace: Poincare4DModern.Outer.

## Step3UnscaledGeometryResidual5D
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
def Step3UnscaledGeometryResidual5D (χOK : Type → Prop) : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          χOK χ ∧
          Nonempty (Step3UnscaledGeometry5D
            (regular23UpperMiddleRadius (Wctrl := S.Wctrl)
              (reindexRegular23Cobordism5D A'.R A'.eι A'.eκ))
            A'.belt A'.att A'.perm p pairX pairY)
```

## Step3GeometryResidual5D
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
def Step3GeometryResidual5D : Prop :=
  Step3UnscaledGeometryResidual5D (fun _ => True)
```

## Step3GeometricCancellationResidual5D
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
def Step3GeometricCancellationResidual5D : Prop :=
  Step3UnscaledGeometryResidual5D IsEmpty
```

## Step3ControlledGeometryObligation5D
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
def Step3ControlledGeometryObligation5D (χOK : Type → Prop) : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          χOK χ ∧
          ∀ δ_det : ControlRadius,
          ∃ (r : M_mid → HalfLine)
            (_hr : Continuous r)
            (_hr_prop : Filter.Tendsto r (Filter.cocompact M_mid) (Filter.cocompact HalfLine))
            (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) A'.ι A'.κ χ
              A'.belt A'.att A'.perm p pairX pairY)
            (S_sys : AnnularSphereCollarDualSystem r δ_det (A'.ι ⊕ A'.κ) χ)
            (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (A'.ι ⊕ A'.κ) χ),
            (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
              (C.φ l '' whitneyModelOuterThickOpen)) ∧
            S_sys.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
            S_big.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
            (∀ γ : C(BoundaryS1, M_mid),
              ∃ G : C(ClosedD2, M_mid),
                (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
                ∀ u : ClosedD2, ∃ z : BoundaryS1,
                  dist (r (G u)) (r (γ z)) <
                    min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                      (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
            (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
```

## BKKPR20Step3Obligation5D_regularNecks
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
def BKKPR20Step3Obligation5D_regularNecks : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∀ δ_det : ControlRadius,
          ∃ (r : M_mid → HalfLine)
            (_hr : Continuous r)
            (_hr_prop : Filter.Tendsto r (Filter.cocompact M_mid) (Filter.cocompact HalfLine))
            (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) A'.ι A'.κ χ
              A'.belt A'.att A'.perm p pairX pairY)
            (S_sys : AnnularSphereCollarDualSystem r δ_det (A'.ι ⊕ A'.κ) χ)
            (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (A'.ι ⊕ A'.κ) χ),
            (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
              (C.φ l '' whitneyModelOuterThickOpen)) ∧
            S_sys.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
            S_big.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
            (∀ γ : C(BoundaryS1, M_mid),
              ∃ G : C(ClosedD2, M_mid),
                (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
                ∀ u : ClosedD2, ∃ z : BoundaryS1,
                  dist (r (G u)) (r (γ z)) <
                    min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                      (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
            (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) ∧
            Step3RegularNeckBuilder5D orient C S_big
```

## Step3RegularNeckProduction5D
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
def Step3RegularNeckProduction5D : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr : Continuous r)
    (hp : Tendsto r (cocompact M) (cocompact HalfLine))
    {δ_det : ControlRadius} {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY)
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ),
    (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ l '' whitneyModelOuterThickOpen)) →
    S_sys.sph = SmoothOuterCollarSystem.sph belt att →
    (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) →
    S_big.sph = SmoothOuterCollarSystem.sph belt att →
    (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) →
    (∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) →
    (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) →
    Step3RegularNeckBuilder5D orient C S_big
```

## step3_controlled_geometry_of_unscaled
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
theorem step3_controlled_geometry_of_unscaled
    {χOK : Type → Prop} (h : Step3UnscaledGeometryResidual5D χOK) :
    Step3ControlledGeometryObligation5D χOK
```

## step3_regular_obligation_of_residuals
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
theorem step3_regular_obligation_of_residuals
    (hGeom : Step3GeometryResidual5D) (hNeck : Step3RegularNeckProduction5D) :
    BKKPR20Step3Obligation5D_regularNecks
```

## step3_frozen_of_geometric_cancellation
File: `BKKPR20_Step3_ObligationReduction5D.lean`

```lean
theorem step3_frozen_of_geometric_cancellation
    (hGeom : Step3GeometricCancellationResidual5D) : BKKPR20Step3Obligation5D
```

## Step3UnscaledGeometry5D
File: `BKKPR20_Step3_ControlledGeometryReduction5D.lean`

```lean
structure Step3UnscaledGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (base : M → ℝ) {ι κ χ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (perm : ι ≃ κ) (p : ι → M) (pairX : χ → ι) (pairY : χ → κ) where
  C : SmoothOuterCollarSystem (fun _ : M => (0 : HalfLine))
    (ControlRadius.const 1 (by norm_num)) ι κ χ belt att perm p pairX pairY
  dual : ι ⊕ κ → AnnularCInfFramedSphere M ∅
  s_dual : ι ⊕ κ → SphereS2
  pole : ι ⊕ κ → SphereS2
  hit : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) = (dual i).core (pole i)
  hit_out : ∀ i, (SmoothOuterCollarSystem.sph belt att i).core (s_dual i) ∉
    (⋃ j ∈ ({j : ι ⊕ κ | j ≠ i} : Set (ι ⊕ κ)),
      Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
      ⋃ k : χ, closure (C.φ k '' whitneyModelOuterThickOpen)
  unique_hit : ∀ (i : ι ⊕ κ) (x : SphereS2),
    (dual i).core x ∈
      ((⋃ j, Set.range (SmoothOuterCollarSystem.sph belt att j).core) ∪
        (⋃ k, C.φ k '' whitneyModelOuterThickOpen)) → x = pole i
  transverse : ∀ i : ι ⊕ κ, IsManifoldTransverseAt 4
    (fun u : Euc 2 => (SmoothOuterCollarSystem.sph belt att i).extMap
      (sphereReflectTo (s_dual i) (sphereS2HemispherePlus u), 0))
    (fun v : Euc 2 => (dual i).extMap
      (sphereReflectTo (pole i) (sphereS2HemispherePlus v), 0)) 0 0
  B : ℝ
  collar_spread : ∀ k x, x ∈ C.φ k '' whitneyModelOuterThickOpen →
    ∀ y, y ∈ C.φ k '' whitneyModelOuterThickOpen → |base x - base y| ≤ B
  sphere_spread : ∀ i x, x ∈ Set.range (SmoothOuterCollarSystem.sph belt att i).framing →
    ∀ y, y ∈ Set.range (SmoothOuterCollarSystem.sph belt att i).framing → |base x - base y| ≤ B
  dual_spread : ∀ i x, x ∈ Set.range (dual i).framing →
    ∀ y, y ∈ Set.range (dual i).framing → |base x - base y| ≤ B
```

## Step3UnscaledGeometry5D.assemble
File: `BKKPR20_Step3_ControlledGeometryReduction5D.lean`

```lean
theorem Step3UnscaledGeometry5D.assemble
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {base : M → ℝ} {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (J : Step3UnscaledGeometry5D base belt att perm p pairX pairY)
    (hSP : IsSmoothStablyParallelizable4D M)
    {r : M → HalfLine} (hr : Continuous r) (δ_det : ControlRadius)
    (hpair : ∀ x y, |base x - base y| ≤ J.B →
      dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
        (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x)))
    (hsph_inj : ∀ i, Function.Injective (SmoothOuterCollarSystem.sph belt att i).core)
    (hsph_bij : ∀ (i : ι ⊕ κ) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((SmoothOuterCollarSystem.sph belt att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (SmoothOuterCollarSystem.sph belt att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    (hsph_lf : LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph belt att i).core))
    (hsph_inter_fin : ∀ i j, i ≠ j →
      (Set.range (SmoothOuterCollarSystem.sph belt att i).core ∩
        Set.range (SmoothOuterCollarSystem.sph belt att j).core).Finite) :
    ∃ (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY)
      (S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ)
      (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ),
      (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen)) ∧
      S_sys.sph = SmoothOuterCollarSystem.sph belt att ∧
      (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
      S_big.sph = SmoothOuterCollarSystem.sph belt att ∧
      (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
      (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
```

## Step3RegularNeckBuilder5D
File: `BKKPR20_Step3_RegularNeckConsumer5D.lean`

```lean
def Step3RegularNeckBuilder5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) : Prop :=
  Nonempty (∀ (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
      (L : χ → AnnularCInfFramedSphere M ∅),
      (∀ k, HasControlDiameter r δ_det (Set.range (discCInf k).framing)) →
      (∀ (k : χ) (q : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((discCInf k).extMap (handleToEuc4 q)) ∘ (discCInf k).extMap)
          (handleToEuc4 q))) →
      (∀ (k : χ) (x y : ClosedD2), x ≠ y →
        (discCInf k).core x = (discCInf k).core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) →
      (∀ k : χ, {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (discCInf k).core q.1 = (discCInf k).core q.2}.Finite) →
      (∀ k l : χ, l ≠ k → Disjoint (Set.range (discCInf k).framing) (Set.range (C.b_int l).map)) →
      (∀ k : χ, Disjoint ((discCInf k).framing '' handleInterior) (Set.range (C.b_int k).map)) →
      (∀ k : χ, ∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
        discCoreMap4D (discCInf k) u = C.φ k (whitneyInnerCoreEuc4 u)) →
      (∀ (k : χ) (u : ClosedD2), 63 / 64 ≤ ‖(u : Euc 2)‖ →
        (discCInf k).core u = C.φ k (whitneyInnerCoreEuc4 u.1)) →
      (∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll) →
      (∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) →
      (∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen) →
      (∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (L k).framing)) →
      (∀ k, Function.Injective (L k).framing) →
      (∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) →
      (∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) →
      (∀ (k l : χ), Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) →
      Pairwise (Disjoint on fun k : χ => Set.range (L k).framing) →
      (∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
        |w₀.1 2| < 3 / 4 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
          (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) →
      (∀ k₁ k₂ : χ, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) →
      DoubleTubedCliffordNeckFamily orient C discCInf L)
```

## exists_annularGeomData_of_step2_collars_and_regular_necks_4d
File: `BKKPR20_Step3_RegularNeckConsumer5D.lean`

```lean
theorem exists_annularGeomData_of_step2_collars_and_regular_necks_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (hr_prop : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    (hp_in : ∀ x, p x ∈ Set.range (att (perm x)).core ∩ Set.range (belt x).core)
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hBuilder : Step3RegularNeckBuilder5D orient C S_big) :
    ∃ G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ,
      G.perm = perm ∧ G.p = p ∧ G.S_sys = S_sys
```

## BKKPR20Step2Data5D.combinedSphere_injective
File: `BKKPR20_Step3_SphereCoreControl5D.lean`

```lean
theorem BKKPR20Step2Data5D.combinedSphere_injective :
    ∀ i, Function.Injective (SmoothOuterCollarSystem.sph A.belt A.att i).core
```

## BKKPR20Step2Data5D.combinedSphere_bijective_fderiv
File: `BKKPR20_Step3_SphereCoreControl5D.lean`

```lean
theorem BKKPR20Step2Data5D.combinedSphere_bijective_fderiv :
    ∀ (i : A.ι ⊕ A.κ) (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((SmoothOuterCollarSystem.sph A.belt A.att i).framing (s, v)) ∘
          annularSphereLocalFramedMap4D (SmoothOuterCollarSystem.sph A.belt A.att i) s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1)))
```

## BKKPR20Step2Data5D.combinedSphere_core_locallyFinite
File: `BKKPR20_Step3_SphereCoreControl5D.lean`

```lean
theorem BKKPR20Step2Data5D.combinedSphere_core_locallyFinite :
    LocallyFinite (fun i => Set.range (SmoothOuterCollarSystem.sph A.belt A.att i).core)
```

## BKKPR20Step2Data5D.combinedSphere_core_inter_finite
File: `BKKPR20_Step3_SphereCoreControl5D.lean`

```lean
theorem BKKPR20Step2Data5D.combinedSphere_core_inter_finite :
    ∀ i j, i ≠ j →
      (Set.range (SmoothOuterCollarSystem.sph A.belt A.att i).core ∩
        Set.range (SmoothOuterCollarSystem.sph A.belt A.att j).core).Finite
```

## extract_excess_pairs_of_kronecker_delta_at_given_diagonal_4d
File: `BKKPR20_Step3_ArbitraryDiagonalPairs5D.lean`

```lean
theorem extract_excess_pairs_of_kronecker_delta_at_given_diagonal_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {ι₁ ι₂ : Type} [DecidableEq ι₂]
    (belt : ι₁ → AnnularCInfFramedSphere M ∅)
    (att : ι₂ → AnnularCInfFramedSphere M ∅)
    (hbelt_inj : ∀ i, Function.Injective (belt i).core)
    (hatt_inj : ∀ j, Function.Injective (att j).core)
    (perm : ι₁ ≃ ι₂)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hkronecker : ∀ i j,
      letI : Fintype {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2} :=
        (hfin i j).fintype
      (∑ q : {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2},
        manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (belt i) q.1.1)
          (annularSphereLocalCoreMap4D (att j) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) =
        if perm i = j then 1 else 0)
    (θ_S θ_T : ι₁ → SphereS2) (p : ι₁ → M)
    (hp_S : ∀ i, (belt i).core (θ_S i) = p i)
    (hp_T : ∀ i, (att (perm i)).core (θ_T i) = p i)
    (hdiag_given : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (att (perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    ∃ (χ : Type) (pairX : χ → ι₁) (pairY : χ → ι₂)
      (posS posT negS negT : χ → SphereS2) (posPt negPt : χ → M),
      (∀ k : χ, (belt (pairX k)).core (posS k) = posPt k ∧
                (att (pairY k)).core (posT k) = posPt k ∧
                manifoldTransverseSign4D orient
                  (annularSphereLocalCoreMap4D (belt (pairX k)) (posS k))
                  (annularSphereLocalCoreMap4D (att (pairY k)) (posT k))
                  (sphereLocalCoord4D (posS k)) (sphereLocalCoord4D (posT k)) = 1) ∧
      (∀ k : χ, (belt (pairX k)).core (negS k) = negPt k ∧
                (att (pairY k)).core (negT k) = negPt k ∧
                manifoldTransverseSign4D orient
                  (annularSphereLocalCoreMap4D (belt (pairX k)) (negS k))
                  (annularSphereLocalCoreMap4D (att (pairY k)) (negT k))
                  (sphereLocalCoord4D (negS k)) (sphereLocalCoord4D (negT k)) = -1) ∧
      (∀ k : χ, posPt k ≠ negPt k) ∧
      (∀ (k : χ) (i : ι₁), perm i = pairY k → pairX k = i → posPt k ≠ p i ∧ negPt k ≠ p i) ∧
      (∀ i j m, m ∈ Set.range (att j).core ∩ Set.range (belt i).core →
        ¬ (perm i = j ∧ m = p i) →
        ∃ k : χ, pairX k = i ∧ pairY k = j ∧ (m = posPt k ∨ m = negPt k))
```

## isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
File: `BKKPR20_Step3_MiddleLevelParallelizable5D.lean`

```lean
theorem isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {F : CappedCylinder U → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ (F ∘ Subtype.val : CappedInterior U → ℝ))
    {c : ℝ} (hreg : ∀ w : CappedInterior U, F w.1 = c → ¬ IsCriticalPt 5 (F ∘ Subtype.val) w) :
    letI : ChartedSpace Euc4 {w : CappedInterior U // F w.1 = c} :=
      regularLevelChartedSpace (g := F ∘ Subtype.val) hF hreg
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {w : CappedInterior U // F w.1 = c} :=
      (regular_level_is_smooth_4manifold (g := F ∘ Subtype.val) hF hreg).1
    IsSmoothStablyParallelizable4D {w : CappedInterior U // F w.1 = c} :=
  isSmoothStablyParallelizable4D_regularLevel_cappedInterior (g := F ∘ Subtype.val) hF hreg
```

## Acceptance theorem (continuation 1, adopted regular target)

```lean
import Poincare4DModern.Outer.BKKPR20_Step3_RegularOffDiskConsequence5D

theorem Poincare4DModern.Accept.step3_closed
    (hGeom : Poincare4DModern.Outer.Step3CompactGeometricCancellationResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_regularNecks :=
  Poincare4DModern.Outer.step3_regular_of_locallyFinite_cancellation hGeom

#print axioms Poincare4DModern.Accept.step3_closed

```

## exists_cappedCylinder_product_preserving_bottom_regularNecks
File: `BKKPR20_Step3_RepairedPipeline5D.lean`

```lean
theorem exists_cappedCylinder_product_preserving_bottom_regularNecks
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D)
    (hStep2 : BKKPR20Step2Obligation5D)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0)
```

## cappedCylinder_product_of_active_BKKPR20_regularNecks_pipeline_5d
File: `BKKPR20_Step3_RepairedPipeline5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_regularNecks_pipeline_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D)
    (hStep2 : BKKPR20Step2Obligation5D)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

## no_annularNeckData_of_degenerateNormalFraming
File: `BKKPR20_Step3_DegenerateNeckObstruction5D.lean`

```lean
theorem no_annularNeckData_of_degenerateNormalFraming
    (g G : AnnularCInfFramedSphere M K)
    (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1) :
    ¬ Nonempty (DoubleTubedAnnularNeckData g.degenerateNormalFraming G v₁ v₂ r₀ hr₀ hb₁ hb₂)
```

## isEmpty_of_frozenNeckBuilder_4d
File: `BKKPR20_Step3_DegenerateNeckObstruction5D.lean`

```lean
theorem isEmpty_of_frozenNeckBuilder_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hBuilder : Step3FrozenNeckBuilder5D orient C S_big)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅)
    (hdisc_avoid_big : ∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 →
      (discCInf k).core u ∉ S_big.ObsAll)
    (hL_sub_big : ∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar)
    (hL_mid_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 →
      (L k).framing (w, v) ∉ C.K_W)
    (hL_disj_bdy : ∀ (k l : χ), Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map))
    (hL_pw : Pairwise (Disjoint on fun k : χ => Set.range (L k).framing))
    (hL_disc_diag : ∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0)
    (hL_disc_off : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
      Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) :
    IsEmpty χ
```

## frozenNeckBuilder_forces_empty_4d
File: `BKKPR20_Step3_FrozenNeckConsequence5D.lean`

```lean
theorem frozenNeckBuilder_forces_empty_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (hr_prop : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    (hp_in : ∀ x, p x ∈ Set.range (att (perm x)).core ∩ Set.range (belt x).core)
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hBuilder : Step3FrozenNeckBuilder5D orient C S_big) :
    IsEmpty χ
```

## step3_frozen_implies_geometricKronecker
File: `BKKPR20_Step3_FrozenNeckConsequence5D.lean`

```lean
theorem step3_frozen_implies_geometricKronecker
    (hStep3 : BKKPR20Step3Obligation5D) : Step3GeometricKroneckerConsequence5D
```

## Step3GeometricKroneckerConsequence5D
File: `BKKPR20_Step3_FrozenNeckConsequence5D.lean`

```lean
def Step3GeometricKroneckerConsequence5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∀ i j m, m ∈ Set.range (A'.att j).core ∩ Set.range (A'.belt i).core →
          A'.perm i = j ∧ m = p i
```

## Step3FrozenNeckBuilder5D
File: `BKKPR20_Step3_DegenerateNeckObstruction5D.lean`

```lean
def Step3FrozenNeckBuilder5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) : Prop :=
  Nonempty (∀ (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
      (L : χ → AnnularCInfFramedSphere M ∅),
      (∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll) →
      (∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) →
      (∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) →
      (∀ (k l : χ), Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) →
      Pairwise (Disjoint on fun k : χ => Set.range (L k).framing) →
      (∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
        |w₀.1 2| < 3 / 4 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
          (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) →
      (∀ k₁ k₂ : χ, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) →
      DoubleTubedCliffordNeckFamily orient C discCInf L)
```

## step3_frozen_iff_controlled_geometry_empty
File: `BKKPR20_Step3_ExactFrozenReduction5D.lean`

```lean
theorem step3_frozen_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D ↔ Step3ControlledGeometryObligation5D IsEmpty
```

## exists_slow_coarsening_of_bounded_relation
File: `BKKPR20_Step3_LocallyFiniteControlCoarsening5D.lean`

```lean
theorem exists_slow_coarsening_of_bounded_relation
    {M : Type*} (b : M → HalfLine) (Rel : M → M → Prop)
    (hex : ∀ t : ℝ, ∃ B : ℝ, ∀ x y, (b y).1 ≤ t → Rel x y → (b x).1 ≤ B) :
    ∃ τ : HalfLine → HalfLine, LipschitzWith 1 τ ∧ IsProperMap τ ∧
      ∀ x y, Rel x y → (τ (b x)).1 ≤ (τ (b y)).1 + 2
```

## exists_slow_coarsening_for_locallyFinite_compact_family
File: `BKKPR20_Step3_LocallyFiniteControlCoarsening5D.lean`

```lean
theorem exists_slow_coarsening_for_locallyFinite_compact_family
    {M ι : Type*} [TopologicalSpace M]
    (b : M → HalfLine) (hb : IsProperMap b)
    (K : ι → Set M) (hc : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K) :
    ∃ τ : HalfLine → HalfLine, LipschitzWith 1 τ ∧ IsProperMap τ ∧
      ∀ i x, x ∈ K i → ∀ y, y ∈ K i →
        |(τ (b x)).1 - (τ (b y)).1| ≤ 2
```

## exists_step3_control_for_locallyFinite_compact_family
File: `BKKPR20_Step3_LocallyFiniteControlCoarsening5D.lean`

```lean
theorem exists_step3_control_for_locallyFinite_compact_family
    {M ι : Type*} [TopologicalSpace M]
    (b : M → HalfLine) (hb : IsProperMap b)
    (K : ι → Set M) (hc : ∀ i, IsCompact (K i)) (hlf : LocallyFinite K)
    (C : ℝ) (δ_det : ControlRadius) :
    ∃ r : M → HalfLine, Continuous r ∧ Tendsto r (cocompact M) (cocompact HalfLine) ∧
      (∀ i x, x ∈ K i → ∀ y, y ∈ K i →
        dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
          (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x))) ∧
      (∀ x y, |(b x).1 - (b y).1| ≤ C →
        dist (r x) (r y) < min (chainControlRadius δ_det 4 (by omega) (r x))
          (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r x)))
```

## step3_controlled_geometry_of_locallyFinite
File: `BKKPR20_Step3_LocallyFiniteGeometryReduction5D.lean`

```lean
theorem step3_controlled_geometry_of_locallyFinite
    {χOK : Type → Prop} (h : Step3LocallyFiniteGeometryResidual5D χOK) :
    Step3ControlledGeometryObligation5D χOK
```

## step3_regular_obligation_of_locallyFinite_residuals
File: `BKKPR20_Step3_LocallyFiniteGeometryReduction5D.lean`

```lean
theorem step3_regular_obligation_of_locallyFinite_residuals
    (hGeom : Step3CompactGeometryResidual5D) (hNeck : Step3RegularNeckProduction5D) :
    BKKPR20Step3Obligation5D_regularNecks
```

## Step3LocallyFiniteGeometry5D
File: `BKKPR20_Step3_LocallyFiniteGeometryReduction5D.lean`

```lean
structure Step3LocallyFiniteGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι κ χ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (perm : ι ≃ κ) (p : ι → M) (pairX : χ → ι) (pairY : χ → κ) where
  J : Step3UnscaledGeometry5D (fun _ : M => 0) belt att perm p pairX pairY
  τ : Type
  K : τ → Set M
  compact : ∀ i, IsCompact (K i)
  lf : LocallyFinite K
  coll : χ → τ
  sph : ι ⊕ κ → τ
  dual : ι ⊕ κ → τ
  coll_sub : ∀ k, J.C.φ k '' whitneyModelOuterThickOpen ⊆ K (coll k)
  sph_sub : ∀ i, Set.range (SmoothOuterCollarSystem.sph belt att i).framing ⊆ K (sph i)
  dual_sub : ∀ i, Set.range (J.dual i).framing ⊆ K (dual i)
```

## Step3LocallyFiniteGeometryResidual5D
File: `BKKPR20_Step3_LocallyFiniteGeometryReduction5D.lean`

```lean
def Step3LocallyFiniteGeometryResidual5D (χOK : Type → Prop) : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          χOK χ ∧
          Nonempty (Step3LocallyFiniteGeometry5D A'.belt A'.att A'.perm p pairX pairY)
```

## Step3CompactGeometryResidual5D
File: `BKKPR20_Step3_LocallyFiniteGeometryReduction5D.lean`

```lean
def Step3CompactGeometryResidual5D : Prop :=
  Step3LocallyFiniteGeometryResidual5D (fun _ => True)
```

## Step3CompactGeometricCancellationResidual5D
File: `BKKPR20_Step3_LocallyFiniteGeometryReduction5D.lean`

```lean
def Step3CompactGeometricCancellationResidual5D : Prop :=
  Step3LocallyFiniteGeometryResidual5D IsEmpty
```

## Step3PreparedNeckInput5D
File: `BKKPR20_Step3_PreparedNeckWitness5D.lean`

```lean
structure Step3PreparedNeckInput5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) where
  discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k)
  L : χ → AnnularCInfFramedSphere M ∅
  H_L : χ → C(Metric.closedBall (0 : Euc 3) 1, M)
  disc_small : ∀ k, HasControlDiameter r δ_det (Set.range (discCInf k).framing)
  disc_bij : ∀ (k : χ) (q : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((discCInf k).extMap (handleToEuc4 q)) ∘ (discCInf k).extMap)
      (handleToEuc4 q))
  disc_dp_open : ∀ (k : χ) (x y : ClosedD2), x ≠ y →
    (discCInf k).core x = (discCInf k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  disc_fin_dp : ∀ k : χ,
    {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (discCInf k).core q.1 = (discCInf k).core q.2}.Finite
  disc_disj_ne : ∀ k l : χ, l ≠ k →
    Disjoint (Set.range (discCInf k).framing) (Set.range (C.b_int l).map)
  disc_int_disj : ∀ k : χ,
    Disjoint ((discCInf k).framing '' handleInterior) (Set.range (C.b_int k).map)
  disc_core_ext : ∀ k : χ, ∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
    discCoreMap4D (discCInf k) u = C.φ k (whitneyInnerCoreEuc4 u)
  disc_core_col : ∀ (k : χ) (u : ClosedD2), 63 / 64 ≤ ‖(u : Euc 2)‖ →
    (discCInf k).core u = C.φ k (whitneyInnerCoreEuc4 u.1)
  disc_avoid_big : ∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 →
    (discCInf k).core u ∉ S_big.ObsAll
  L_sub_big : ∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar
  L_sub_thick : ∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen
  L_small : ∀ k,
    HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (L k).framing)
  L_inj : ∀ k, Function.Injective (L k).framing
  L_bij : ∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))
  L_mid_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 →
    (L k).framing (w, v) ∉ C.K_W
  L_disj_bdy : ∀ (k l : χ),
    Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)
  L_pw : Pairwise (Disjoint on fun k : χ => Set.range (L k).framing)
  L_disc_diag : ∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
    |w₀.1 2| < 3 / 4 ∧
    (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
      (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0
  L_disc_off : ∀ k₁ k₂ : χ, k₁ ≠ k₂ →
    Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)
  HL_bdy : ∀ k (w : SphereS2), H_L k ⟨w.1, mem_closedBall_zero_iff.mpr
    (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w
```

## Step3PreparedNeckWitness5D
File: `BKKPR20_Step3_PreparedNeckWitness5D.lean`

```lean
structure Step3PreparedNeckWitness5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) where
  I : Step3PreparedNeckInput5D orient C S_big
  F : DoubleTubedCliffordNeckFamily orient C I.discCInf I.L
```

## exists_preparedNeckInput_4d
File: `BKKPR20_Step3_PreparedNeckWitness5D.lean`

```lean
theorem exists_preparedNeckInput_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    : Nonempty (Step3PreparedNeckInput5D orient C S_big)
```

## exists_annularGeomData_of_step2_collars_and_prepared_necks_4d
File: `BKKPR20_Step3_PreparedNeckWitness5D.lean`

```lean
theorem exists_annularGeomData_of_step2_collars_and_prepared_necks_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (hr_prop : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    (hp_in : ∀ x, p x ∈ Set.range (att (perm x)).core ∩ Set.range (belt x).core)
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hWitness : Nonempty (Step3PreparedNeckWitness5D orient C S_big)) :
    ∃ G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ,
      G.perm = perm ∧ G.p = p ∧ G.S_sys = S_sys
```

## Step3ChosenScaleGeometry5D
File: `BKKPR20_Step3_PreparedGeometryResidual5D.lean`

```lean
structure Step3ChosenScaleGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (δ_det : ControlRadius) {ι κ χ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (perm : ι ≃ κ) (p : ι → M) (pairX : χ → ι) (pairY : χ → κ) where
  r : M → HalfLine
  hr : Continuous r
  hp : Tendsto r (cocompact M) (cocompact HalfLine)
  C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY
  S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ
  S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ
  hφ : ∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
    (C.φ l '' whitneyModelOuterThickOpen)
  hs : S_sys.sph = SmoothOuterCollarSystem.sph belt att
  hc : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar
  hbs : S_big.sph = SmoothOuterCollarSystem.sph belt att
  hbc : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar
  hfill : ∀ γ : C(BoundaryS1, M),
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        dist (r (G u)) (r (γ z)) <
          min (chainControlRadius δ_det 4 (by omega) (r (G u)))
            (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))
  hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)
```

## Step3PreparedProducerResidual5D
File: `BKKPR20_Step3_PreparedGeometryResidual5D.lean`

```lean
def Step3PreparedProducerResidual5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∃ F : Step3LocallyFiniteGeometry5D A'.belt A'.att A'.perm p pairX pairY,
          ∀ δ_det : ControlRadius,
            let X := step3ChosenScaleGeometry A' F
              (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
                S.F_self_smooth_int S.regular_level_five_halves) δ_det
            Nonempty (Step3PreparedNeckWitness5D orient X.C X.S_big)
```

## BKKPR20Step3Obligation5D_preparedNecks
File: `BKKPR20_Step3_PreparedGeometryResidual5D.lean`

```lean
def BKKPR20Step3Obligation5D_preparedNecks : Prop :=
∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∀ δ_det : ControlRadius,
          ∃ (r : M_mid → HalfLine)
            (_hr : Continuous r)
            (_hr_prop : Filter.Tendsto r (Filter.cocompact M_mid) (Filter.cocompact HalfLine))
            (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) A'.ι A'.κ χ
              A'.belt A'.att A'.perm p pairX pairY)
            (S_sys : AnnularSphereCollarDualSystem r δ_det (A'.ι ⊕ A'.κ) χ)
            (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (A'.ι ⊕ A'.κ) χ),
            (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
              (C.φ l '' whitneyModelOuterThickOpen)) ∧
            S_sys.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
            S_big.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
            (∀ γ : C(BoundaryS1, M_mid),
              ∃ G : C(ClosedD2, M_mid),
                (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
                ∀ u : ClosedD2, ∃ z : BoundaryS1,
                  dist (r (G u)) (r (γ z)) <
                    min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                      (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
            (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) ∧
            Nonempty (Step3PreparedNeckWitness5D orient C S_big)
```

## exists_chosenScaleGeometry_of_locallyFinite
File: `BKKPR20_Step3_PreparedGeometryResidual5D.lean`

```lean
theorem exists_chosenScaleGeometry_of_locallyFinite :
    Nonempty (Step3ChosenScaleGeometry5D δ_det A.belt A.att A.perm p pairX pairY)
```

## step3ChosenScaleGeometry_preparedInput
File: `BKKPR20_Step3_PreparedGeometryResidual5D.lean`

```lean
theorem step3ChosenScaleGeometry_preparedInput :
    let X := step3ChosenScaleGeometry A F hSP δ_det
    Nonempty (Step3PreparedNeckInput5D orient X.C X.S_big)
```

## step3_prepared_obligation_of_producer
File: `BKKPR20_Step3_PreparedGeometryResidual5D.lean`

```lean
theorem step3_prepared_obligation_of_producer
    (h : Step3PreparedProducerResidual5D) : BKKPR20Step3Obligation5D_preparedNecks
```

## cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_5d
File: `BKKPR20_Step3_PreparedPipeline5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D)
    (hStep2 : BKKPR20Step2Obligation5D)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

## exists_local_transverse_persistence_8d
File: `BKKPR20_Step3_ImmersedPushoffAndArc5D.lean`

```lean
theorem exists_local_transverse_persistence_8d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (G₁ : AnnularCInfFramedSphere M K₁) (G₂ : AnnularCInfFramedSphere M K₂)
    {V₁ V₂ : Set SphereS2} (hV₁_o : IsOpen V₁) (hV₂_o : IsOpen V₂)
    (x₀ y₀ : SphereS2) (hx₀_V₁ : x₀ ∈ V₁) (hy₀_V₂ : y₀ ∈ V₂)
    (hpt : G₁.core x₀ = G₂.core y₀)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
      (annularSphereLocalCoreMap4D G₂ y₀) (sphereLocalCoord4D x₀) (sphereLocalCoord4D y₀) ≠ 0) :
    ∃ (W₁ W₂ : Set SphereS2) (r₀ : ℝ),
      IsOpen W₁ ∧ x₀ ∈ W₁ ∧ W₁ ⊆ V₁ ∧
      IsOpen W₂ ∧ y₀ ∈ W₂ ∧ W₂ ⊆ V₂ ∧
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (v w : Euc 2) (_hv : ‖v‖ < r₀) (_hw : ‖w‖ < r₀)
        (ρ₁ ρ₂ : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
        (hb₁ : ‖v‖ + ρ₁ ≤ 1) (hb₂ : ‖w‖ + ρ₂ ≤ 1),
        let S₁ := G₁.shiftFrame v ρ₁ hρ₁ hb₁
        let S₂ := G₂.shiftFrame w ρ₂ hρ₂ hb₂
        (∃! q : SphereS2 × SphereS2, q.1 ∈ W₁ ∧ q.2 ∈ W₂ ∧ S₁.core q.1 = S₂.core q.2) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ∈ W₁ → q.2 ∈ W₂ → S₁.core q.1 = S₂.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D S₁ q.1)
              (annularSphereLocalCoreMap4D S₂ q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) =
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
              (annularSphereLocalCoreMap4D G₂ y₀) (sphereLocalCoord4D x₀) (sphereLocalCoord4D y₀))
```

## exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d
File: `BKKPR20_Step3_ImmersedPushoffAndArc5D.lean`

```lean
theorem exists_oppositeSign_annular_parallelPushoff_pair_immersed_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hG_self_fin : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ G.core p.1 = G.core p.2}.Finite)
    (hG_self_tr : ∀ p : SphereS2 × SphereS2, p.1 ≠ p.2 → G.core p.1 = G.core p.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G p.1)
        (annularSphereLocalCoreMap4D G p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0)
    (hG_self_zone : ∀ p : SphereS2 × SphereS2, p.1 ≠ p.2 → G.core p.1 = G.core p.2 →
      -1 / 4 < p.1.1 2 ∧ -1 / 4 < p.2.1 2)
    -- Closed obstacles avoided by `G.core` on compact subsets `C_obs r ⊆ SphereS2`
    {k_obs : ℕ} (C_obs : Fin k_obs → Set SphereS2) (hC_cpt : ∀ r, IsCompact (C_obs r))
    (S_obs : Fin k_obs → Set M) (hS_closed : ∀ r, IsClosed (S_obs r))
    (hS_disj : ∀ r, ∀ x ∈ C_obs r, G.core x ∉ S_obs r)
    -- External finite transverse `AnnularCInfFramedSphere` targets
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_fin : ∀ b : Fin m, {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2}.Finite)
    (hT_tr : ∀ (b : Fin m) (y x : SphereS2), (T b).core y = G.core x →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) y)
        (annularSphereLocalCoreMap4D G x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) ≠ 0)
    (hT_zone : ∀ (b : Fin m) (y x : SphereS2), (T b).core y = G.core x → -1 / 4 < x.1 2)
    -- External finite transverse `CInfFramedDisc` targets
    {n : ℕ} {K_D : Set M} {b_D : Fin n → FramedDiskBoundary M K_D}
    (F : ∀ j : Fin n, CInfFramedDisc (b_D j))
    (hF_fin : ∀ j : Fin n, {p : ClosedD2 × SphereS2 | (F j).core p.1 = G.core p.2}.Finite)
    (hF_open : ∀ (j : Fin n) (u : ClosedD2) (x : SphereS2), (F j).core u = G.core x → (u : Euc 2) ∈ OpenD2)
    (hF_tr : ∀ (j : Fin n) (u : ClosedD2) (x : SphereS2), (F j).core u = G.core x →
      manifoldTransverseSign4D orient (discCoreMap4D (F j))
        (annularSphereLocalCoreMap4D G x) u.1 (sphereLocalCoord4D x) ≠ 0)
    (hF_zone : ∀ (j : Fin n) (u : ClosedD2) (x : SphereS2), (F j).core u = G.core x → -1 / 4 < x.1 2)
    {η_max : ℝ} (hη_max : 0 < η_max) :
    ∃ (v₁ v₂ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀)
      (hb₁ : ‖v₁‖ + r₀ ≤ 1) (hb₂ : ‖v₂‖ + r₀ ≤ 1),
      ‖v₁‖ < η_max ∧ ‖v₂‖ < η_max ∧ r₀ < η_max ∧ v₁ ≠ v₂ ∧
      let gPos := G.shiftFrame v₁ r₀ hr₀ hb₁
      let gNeg := (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D
      Set.range gPos.framing ⊆ Set.range G.framing ∧
      Set.range gNeg.framing ⊆ Set.range G.framing ∧
      (∀ (x : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (gPos.framing (x, u)) ∘ annularSphereLocalFramedMap4D gPos x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)))) ∧
      (∀ (x : SphereS2) (u : ClosedD2),
        Function.Bijective (fderiv ℝ (chartAt Euc4 (gNeg.framing (x, u)) ∘ annularSphereLocalFramedMap4D gNeg x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, u.1)))) ∧
      -- Obstacle avoidance on `C_obs r` for ALL `v ∈ ClosedD2` (on `gPos` and on `reflectZ C_obs` for `gNeg`!)
      (∀ (r : Fin k_obs) (x : SphereS2) (v : ClosedD2), x ∈ C_obs r → gPos.framing (x, v) ∉ S_obs r) ∧
      (∀ (r : Fin k_obs) (x : SphereS2) (v : ClosedD2), reflectZSphereS2 x ∈ C_obs r → gNeg.framing (x, v) ∉ S_obs r) ∧
      -- External sphere targets `T b`
      (∀ b : Fin m,
        ∃ (hfinP : {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2}.Finite)
          (hfinN : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2}.Finite),
          (∀ y x : SphereS2, (T b).core y = gPos.core x → -1 / 4 < x.1 2) ∧
          (∀ y x : SphereS2, (T b).core y = gNeg.core x → x.1 2 < 1 / 4) ∧
          (∀ p : SphereS2 × SphereS2, (T b).core p.1 = gPos.core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1)
              (annularSphereLocalCoreMap4D gPos p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (∀ p : SphereS2 × SphereS2, (T b).core p.1 = gNeg.core p.2 →
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1)
              (annularSphereLocalCoreMap4D gNeg p.2) (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2} := hfinP.fintype
           letI : Fintype {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2} := hfinN.fintype
           (∑ p : {p : SphereS2 × SphereS2 | (T b).core p.1 = gPos.core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) p.1.1)
                (annularSphereLocalCoreMap4D gPos p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) +
            (∑ q : {p : SphereS2 × SphereS2 | (T b).core p.1 = gNeg.core p.2},
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1.1)
                (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) ∧
      -- External disc targets `F j`
      (∀ j : Fin n,
        ∃ (hfinP : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2}.Finite)
          (hfinN : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2}.Finite),
          (∀ u x, (F j).core u = gPos.core x → -1 / 4 < x.1 2) ∧
          (∀ u x, (F j).core u = gNeg.core x → x.1 2 < 1 / 4) ∧
          (∀ p : ClosedD2 × SphereS2, (F j).core p.1 = gPos.core p.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gPos p.2) p.1.1 (sphereLocalCoord4D p.2) ≠ 0) ∧
          (∀ p : ClosedD2 × SphereS2, (F j).core p.1 = gNeg.core p.2 →
            manifoldTransverseSign4D orient (discCoreMap4D (F j))
              (annularSphereLocalCoreMap4D gNeg p.2) p.1.1 (sphereLocalCoord4D p.2) ≠ 0) ∧
          (letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2} := hfinP.fintype
           letI : Fintype {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2} := hfinN.fintype
           (∑ p : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gPos.core p.2},
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                (annularSphereLocalCoreMap4D gPos p.1.2) p.1.1.1 (sphereLocalCoord4D p.1.2)) +
            (∑ q : {p : ClosedD2 × SphereS2 | (F j).core p.1 = gNeg.core p.2},
              manifoldTransverseSign4D orient (discCoreMap4D (F j))
                (annularSphereLocalCoreMap4D gNeg q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0)) ∧
      -- Self- and mutual-crossings of `(gPos, gNeg)` with exact cancellation!
      (∃ (hfinPP : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2}.Finite)
         (hfinNN : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2}.Finite)
         (hfinPN : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2}.Finite),
        (∀ w₁ w₂, w₁ ≠ w₂ → gPos.core w₁ = gPos.core w₂ → -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2) ∧
        (∀ w₁ w₂, w₁ ≠ w₂ → gNeg.core w₁ = gNeg.core w₂ → w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4) ∧
        (∀ wP wN, gPos.core wP = gNeg.core wN → -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gPos.core q.1 = gPos.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1)
            (annularSphereLocalCoreMap4D gPos q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → gNeg.core q.1 = gNeg.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1)
            (annularSphereLocalCoreMap4D gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ q : SphereS2 × SphereS2, gPos.core q.1 = gNeg.core q.2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1)
            (annularSphereLocalCoreMap4D gNeg q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2} := hfinPP.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2} := hfinNN.fintype
         letI : Fintype {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2} := hfinPN.fintype
         (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gPos.core q.1 = gPos.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
              (annularSphereLocalCoreMap4D gPos q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ gNeg.core q.1 = gNeg.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gNeg q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
          2 * (∑ q : {q : SphereS2 × SphereS2 | gPos.core q.1 = gNeg.core q.2},
            manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D gPos q.1.1)
              (annularSphereLocalCoreMap4D gNeg q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0))
```

## smoothDoubleTube_nullhomotopic_4d
File: `BKKPR20_Step3_SmoothDoubleTubeNullhomotopy5D.lean`

```lean
theorem smoothDoubleTube_nullhomotopic_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    ∃ H : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, H ⟨w.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = N.toAnnularCInfFramedSphere.core w
```

## smoothDoubleTube_to_cinfFramedSphere_4d
File: `BKKPR20_Step3_SmoothDoubleTubeNullhomotopy5D.lean`

```lean
theorem smoothDoubleTube_to_cinfFramedSphere_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀} {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (H_L : C(Metric.closedBall (0 : Euc 3) 1, M))
    (hHL_bdy : ∀ w : SphereS2, H_L ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = L.core w)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z) :
    let D := N.toAnnularCInfFramedSphere
    ∃ g : CInfFramedSphere M K,
      g.framing = D.framing ∧ g.core = D.core ∧
      (∀ y : SphereS2, sphereLocalCoreMap4D g y = annularSphereLocalCoreMap4D D y) ∧
      (∀ y : SphereS2, sphereLocalFramedMap4D g y = annularSphereLocalFramedMap4D D y)
```

## swirl2D_bijective_fderiv
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma swirl2D_bijective_fderiv (θ r₀ : ℝ) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (swirl2D θ r₀) u)
```

## strictMono_neckHeightReparam
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma strictMono_neckHeightReparam {δ c₀ c₁ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hsmall : δ * (c₀ + c₁) ≤ 1 / 2) : StrictMono (neckHeightReparam δ c₀ c₁) :=
  strictMono_of_deriv_pos fun x =>
    lt_of_lt_of_le (lt_min (by positivity) (by positivity)) (deriv_neckHeightReparam_ge hδ hc₀ hc₁ hsmall x).1

end Part2NeckHeightReparam

/-! ## Part 3 — Radial Cap Blowup Diffeomorphisms (`southCapBlowupScale`, `northCapBlowupScale`) -/

section Part3CapBlowups

/-- Exact `δ → 0⁺` tangent blowup scale for `mobiusBoostZ (-(1 - δ²)/(1 + δ²)) ∘ smoothSouthCapDisk`:
`g_S(t) = (2 / (1 - smoothSouthCapLat t)) * smoothSouthCapScale t` (`t = ‖w‖² < 9`). -/
def southCapBlowupScale (t : ℝ) : ℝ :=
  (2 / (1 - smoothSouthCapLat t)) * smoothSouthCapScale t

/-- Exact `δ → 0⁺` tangent blowup scale for `sphereLatStretch δ ∘ smoothNorthCapDiskL`:
`g_N(t) = (1 / smoothNorthCapLatL t) * smoothNorthCapScaleL t` (`t = ‖w‖² < 9`). -/
def northCapBlowupScale (t : ℝ) : ℝ :=
  (1 / smoothNorthCapLatL t) * smoothNorthCapScaleL t

lemma deriv_smoothSouthCapLat_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < deriv smoothSouthCapLat t
```

## southCapBlowupScale_radDeriv_pos
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma southCapBlowupScale_radDeriv_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < southCapBlowupScale t + 2 * t * deriv southCapBlowupScale t
```

## northCapBlowupScale_radDeriv_pos
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma northCapBlowupScale_radDeriv_pos {t : ℝ} (ht0 : 0 ≤ t) (ht9 : t < 9) :
    0 < northCapBlowupScale t + 2 * t * deriv northCapBlowupScale t
```

## blendCapMap_injOn
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma blendCapMap_injOn {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Set.InjOn (blendCapMap lam) {w : Euc 2 | ‖w‖ < 3}
```

## blendCapMap_det_pos
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma blendCapMap_det_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {w : Euc 2} (hw : ‖w‖ < 3) :
    0 < LinearMap.det (fderiv ℝ (blendCapMap lam) w).toLinearMap
```

## mobiusBoostZ_smoothSouthCapDisk_xy
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma mobiusBoostZ_smoothSouthCapDisk_xy {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := mobiusBoostZ (mobiusSouthParam δ) (smoothSouthCapDisk w)
    let z := smoothSouthCapLat (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 ![u 0, u 1] =
      (δ * ((1 - z) / ((1 - z) + δ ^ 2 * (1 + z)))) • blendCapMap 0 w
```

## sphereLatStretch_smoothNorthCapDiskL_xy
File: `BKKPR20_Step3_EuclideanNeckPrimitives5D.lean`

```lean
lemma sphereLatStretch_smoothNorthCapDiskL_xy {δ : ℝ} (hδ : 0 < δ) {w : Euc 2} (hw : ‖w‖ < 3) :
    let u := sphereLatStretch δ⁻¹ (smoothNorthCapDiskL w)
    let z := smoothNorthCapLatL (w 0 ^ 2 + w 1 ^ 2)
    WithLp.toLp 2 ![u 0, u 1] =
      (δ * (z / Real.sqrt (δ ^ 2 * (1 - z ^ 2) + z ^ 2))) • blendCapMap 1 w
```

## radialBallSquash4D_eq_self
File: `BKKPR20_Step3_RadialBallSquash4D.lean`

```lean
lemma radialBallSquash4D_eq_self {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    {x : Euc 4} (hx : x ∈ Metric.closedBall (0 : Euc 4) r₁) :
    radialBallSquash4D r₁ r₂ x = x
```

## radialBallSquash4D_mem_ball
File: `BKKPR20_Step3_RadialBallSquash4D.lean`

```lean
lemma radialBallSquash4D_mem_ball {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (x : Euc 4) :
    radialBallSquash4D r₁ r₂ x ∈ Metric.ball (0 : Euc 4) r₂
```

## contDiff_radialBallSquash4D
File: `BKKPR20_Step3_RadialBallSquash4D.lean`

```lean
lemma contDiff_radialBallSquash4D {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (_hr : r₁ < r₂) :
    ContDiff ℝ ∞ (radialBallSquash4D r₁ r₂)
```

## Section context for chosen-scale producer signatures

```lean
section Chosen
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  {χ : Type} {p : A.ι → M} {pairX : χ → A.ι} {pairY : χ → A.κ}
  (F : Step3LocallyFiniteGeometry5D A.belt A.att A.perm p pairX pairY)
  (hSP : IsSmoothStablyParallelizable4D M) (δ_det : ControlRadius)

include F hSP


```

# Continuation 1: new compiled statements

## AnnularCInfFramedSphere.offDiskCutoff_framing
File: `BKKPR20_Step3_OffDiskCutoff5D.lean`

```lean
theorem AnnularCInfFramedSphere.offDiskCutoff_framing
    (L : AnnularCInfFramedSphere M K) : L.offDiskCutoff.framing = L.framing
```

## AnnularCInfFramedSphere.offDiskCutoff_core
File: `BKKPR20_Step3_OffDiskCutoff5D.lean`

```lean
theorem AnnularCInfFramedSphere.offDiskCutoff_core
    (L : AnnularCInfFramedSphere M K) : L.offDiskCutoff.core = L.core
```

## AnnularCInfFramedSphere.offDiskCutoff_coreMap
File: `BKKPR20_Step3_OffDiskCutoff5D.lean`

```lean
theorem AnnularCInfFramedSphere.offDiskCutoff_coreMap
    (L : AnnularCInfFramedSphere M K) (w : SphereS2) :
    annularSphereLocalCoreMap4D L.offDiskCutoff w = annularSphereLocalCoreMap4D L w
```

## AnnularCInfFramedSphere.offDiskCutoff_fderiv
File: `BKKPR20_Step3_OffDiskCutoff5D.lean`

```lean
theorem AnnularCInfFramedSphere.offDiskCutoff_fderiv
    (L : AnnularCInfFramedSphere M K) (w : SphereS2) (v : ClosedD2) :
    fderiv ℝ (chartAt Euc4 (L.offDiskCutoff.framing (w, v)) ∘
      annularSphereLocalFramedMap4D L.offDiskCutoff w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)) =
    fderiv ℝ (chartAt Euc4 (L.framing (w, v)) ∘ annularSphereLocalFramedMap4D L w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))
```

## AnnularCInfFramedSphere.offDiskCutoff_extMap_large
File: `BKKPR20_Step3_OffDiskCutoff5D.lean`

```lean
theorem AnnularCInfFramedSphere.offDiskCutoff_extMap_large
    (L : AnnularCInfFramedSphere M K) (w : SphereS2) (v : Euc 2) (hv : 2 ≤ ‖v‖) :
    L.offDiskCutoff.extMap (w.1, v) = L.core w
```

## offDiskNeckCollision_intersects_deletedCap
File: `BKKPR20_Step3_OffDiskNeckCollision5D.lean`

```lean
theorem offDiskNeckCollision_intersects_deletedCap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hOff : ∀ (w : SphereS2) (v : Euc 2), 2 ≤ ‖v‖ → L.extMap (w.1,v) = L.core w) :
    ∃ (wL wG : SphereS2),
      L.core wL = (G.shiftFrame v₁ r₀ hr₀ hb₁).core wG ∧ wG.1 2 ≤ -1 / 4
```

## no_doubleTubedCliffordNeckFamily_of_offDiskCore
File: `BKKPR20_Step3_OffDiskNeckCollision5D.lean`

```lean
theorem no_doubleTubedCliffordNeckFamily_of_offDiskCore
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅)
    (F : DoubleTubedCliffordNeckFamily orient C discCInf L)
    (k : χ)
    (hOff : ∀ (w : SphereS2) (v : Euc 2), 2 ≤ ‖v‖ → (L k).extMap (w.1,v) = (L k).core w) :
    False
```

## isEmpty_of_regularNeckBuilder_and_preparedInput_4d
File: `BKKPR20_Step3_RegularOffDiskConsequence5D.lean`

```lean
theorem isEmpty_of_regularNeckBuilder_and_preparedInput_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hBuilder : Step3RegularNeckBuilder5D orient C S_big) :
    IsEmpty χ
```

## regularNeckBuilder_forces_empty_4d
File: `BKKPR20_Step3_RegularOffDiskConsequence5D.lean`

```lean
theorem regularNeckBuilder_forces_empty_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hBuilder : Step3RegularNeckBuilder5D orient C S_big) : IsEmpty χ
```

## step3_regular_iff_controlled_geometry_empty
File: `BKKPR20_Step3_RegularOffDiskConsequence5D.lean`

```lean
theorem step3_regular_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D_regularNecks ↔ Step3ControlledGeometryObligation5D IsEmpty
```

## step3_regular_iff_frozen
File: `BKKPR20_Step3_RegularOffDiskConsequence5D.lean`

```lean
theorem step3_regular_iff_frozen :
    BKKPR20Step3Obligation5D_regularNecks ↔ BKKPR20Step3Obligation5D
```

## step3_regular_of_locallyFinite_cancellation
File: `BKKPR20_Step3_RegularOffDiskConsequence5D.lean`

```lean
theorem step3_regular_of_locallyFinite_cancellation
    (hGeom : Step3CompactGeometricCancellationResidual5D) :
    BKKPR20Step3Obligation5D_regularNecks
```

## exists_cappedCylinder_product_preserving_bottom_v2
File: `BKKPR20_ActiveEndToEndBridgeV2_5D.lean`

```lean
theorem exists_cappedCylinder_product_preserving_bottom_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0)
```

## cappedCylinder_product_of_active_BKKPR20_pipeline_v2_5d
File: `BKKPR20_ActiveEndToEndBridgeV2_5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_pipeline_v2_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

## exists_cappedCylinder_product_preserving_bottom_preparedNecks_v2
File: `BKKPR20_ActiveEndToEndBridgeV2_5D.lean`

```lean
theorem exists_cappedCylinder_product_preserving_bottom_preparedNecks_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0)
```

## cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d
File: `BKKPR20_ActiveEndToEndBridgeV2_5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

## cappedCylinder_product_of_active_BKKPR20_pipeline_and_prop16_and_ch17_18_v2_5d
File: `BKKPR20_ActiveEndToEndBridgeV2_5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_pipeline_and_prop16_and_ch17_18_v2_5d
    (hP1A : hP1A_v2) (hP1B : hP1B_v2)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

## cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_and_prop16_and_ch17_18_v2_5d
File: `BKKPR20_ActiveEndToEndBridgeV2_5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_and_prop16_and_ch17_18_v2_5d
    (hP1A : hP1A_v2) (hP1B : hP1B_v2)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

# Continuation 2 — compiled statements (adopted prepared target and candidate smooth repair)

## DoubleTubedAnnularNeckData.false_of_regular_L_cap_seam
File: `BKKPR20_Step3_CapSeamObstruction5D.lean`

```lean
theorem DoubleTubedAnnularNeckData.false_of_regular_L_cap_seam
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {L G : AnnularCInfFramedSphere M K}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : DoubleTubedAnnularNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (hL_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective (fderiv ℝ (chartAt Euc4 (L.framing (x, v)) ∘ annularSphereLocalFramedMap4D L x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) :
    False
```

## Step3PreparedNeckWitness5D.isEmpty_excess
File: `BKKPR20_Step3_CapSeamObstruction5D.lean`

```lean
theorem Step3PreparedNeckWitness5D.isEmpty_excess
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    {orient : SmoothOrientation4D M}
    {C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY}
    {S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ}
    (W : Step3PreparedNeckWitness5D orient C S_big) : IsEmpty χ
```

## step3_prepared_iff_controlled_geometry_empty
File: `BKKPR20_Step3_PreparedSeamConsequence5D.lean`

```lean
theorem step3_prepared_iff_controlled_geometry_empty :
    BKKPR20Step3Obligation5D_preparedNecks ↔ Step3ControlledGeometryObligation5D IsEmpty
```

## step3_prepared_iff_frozen
File: `BKKPR20_Step3_PreparedSeamConsequence5D.lean`

```lean
theorem step3_prepared_iff_frozen :
    BKKPR20Step3Obligation5D_preparedNecks ↔ BKKPR20Step3Obligation5D
```

## SmoothDoubleTubedCliffordNeckFamily
File: `BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean`

```lean
structure SmoothDoubleTubedCliffordNeckFamily
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅) where
  G : χ → AnnularCInfFramedSphere M ∅
  G_bij : ∀ (k : χ) (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((G k).framing (x, v)) ∘ annularSphereLocalFramedMap4D (G k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  G_disj_bdy : ∀ k l : χ, Disjoint (Set.range (G k).framing) (Set.range (C.b_int l).map)
  v₁ : χ → Euc 2
  v₂ : χ → Euc 2
  r₀ : χ → ℝ
  hr₀ : ∀ k, 0 < r₀ k
  hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1
  hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1
  -- Only the retained caps avoid the original sphere cores. The removed
  -- cap of a geometrically transverse partner is allowed to meet its sphere.
  gPos_retained_disj_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), -1 / 4 < w.1 2 →
    ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).framing (w, v) ∉ C.K_W
  gNeg_retained_disj_KW : ∀ (k : χ) (w : SphereS2) (v : ClosedD2), w.1 2 < 1 / 4 →
    (((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D).framing (w, v) ∉ C.K_W
  N : ∀ k : χ, SmoothDoubleTubeNeckData (L k) (G k)
    (v₁ k) (v₂ k) (r₀ k) (hr₀ k) (hb₁ k) (hb₂ k)
  neck₁_disj_KW : ∀ (k : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 - 1 / 2| ≤ 1 / 8 →
    (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∉ C.K_W
  neck₂_disj_KW : ∀ (k : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 + 1 / 2| ≤ 1 / 8 →
    (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∉ C.K_W
  neck₁_disj_bdy : ∀ (k l : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 - 1 / 2| ≤ 1 / 8 →
    (N k).ψ₁ (neckModelMapZ (1 / 2) (N k).ε₁ (q.1.1, q.2.1)) ∉ Set.range (C.b_int l).map
  neck₂_disj_bdy : ∀ (k l : χ) (q : SphereS2 × ClosedD2), |q.1.1 2 + 1 / 2| ≤ 1 / 8 →
    (N k).ψ₂ (neckModelMapZ (-1 / 2) (N k).ε₂ (q.1.1, q.2.1)) ∉ Set.range (C.b_int l).map
  D_small : ∀ k : χ, HasControlDiameter r δ_det (Set.range (N k).toAnnularCInfFramedSphere.framing)
  lf_family : LocallyFinite (fun k : χ =>
    Set.range (discCInf k).framing ∪ Set.range (N k).toAnnularCInfFramedSphere.framing)
  -- Disc vs dual neck avoidance and opposite-sign pushoff cancellation:
  disc_avoid_neck₁ : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2), |w.1 2 - 1 / 2| ≤ 1 / 8 →
    (discCInf k₁).core u ≠ (N k₂).toAnnularCInfFramedSphere.core w
  disc_avoid_neck₂ : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2), |w.1 2 + 1 / 2| ≤ 1 / 8 →
    (discCInf k₁).core u ≠ (N k₂).toAnnularCInfFramedSphere.core w
  disc_gPos_north : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2),
    (discCInf k₁).core u = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w →
    -1 / 4 < w.1 2
  disc_gNeg_south : ∀ (k₁ k₂ : χ) (u : ClosedD2) (w : SphereS2),
    (discCInf k₁).core u = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w →
    w.1 2 < 1 / 4
  disc_gPos_fin : ∀ k₁ k₂ : χ,
    {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  disc_gNeg_fin : ∀ k₁ k₂ : χ,
    {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite
  disc_gPos_tr : ∀ (k₁ k₂ : χ) (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_gNeg_tr : ∀ (k₁ k₂ : χ) (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
      q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_g_cancel : ∀ k₁ k₂ : χ,
    let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2} := (disc_gPos_fin k₁ k₂).fintype
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2} := (disc_gNeg_fin k₁ k₂).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D gP q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (annularSphereLocalCoreMap4D gN q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  -- Clifford torus `L k₁` vs `G k₂` pushoffs (covers BOTH `dual_dual_sum` and `dual_self_sum`!):
  L_avoid_neck₁ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 - 1 / 2| ≤ 1 / 8 →
    (L k₁).core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  L_avoid_neck₂ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
    (L k₁).core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  L_gPos_zone : ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
    (L k₁).core w₁ = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ →
    |w₁.1 2| < 3 / 4 ∧ -1 / 4 < w₂.1 2
  L_gNeg_zone : ∀ (k₁ k₂ : χ) (w₁ w₂ : SphereS2),
    (L k₁).core w₁ = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ →
    |w₁.1 2| < 3 / 4 ∧ w₂.1 2 < 1 / 4
  L_gPos_fin : ∀ k₁ k₂ : χ,
    {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  L_gNeg_fin : ∀ k₁ k₂ : χ,
    {q : SphereS2 × SphereS2 | (L k₁).core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite
  L_gPos_tr : ∀ (k₁ k₂ : χ) (q : SphereS2 × SphereS2),
    (L k₁).core q.1 = ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1)
      (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  L_gNeg_tr : ∀ (k₁ k₂ : χ) (q : SphereS2 × SphereS2),
    (L k₁).core q.1 = (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
    manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1)
      (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  L_g_cancel : ∀ k₁ k₂ : χ,
    let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2} := (L_gPos_fin k₁ k₂).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2} := (L_gNeg_fin k₁ k₂).fintype
    (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
        (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | (L k₁).core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (L k₁) q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  -- Dual vs dual (`k₁ ≠ k₂`) neck avoidance and pushoff cancellation:
  dual_avoid_neck₁ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 - 1 / 2| ≤ 1 / 8 →
    (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  dual_avoid_neck₂ : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2), |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
    (N k₁).toAnnularCInfFramedSphere.core w₁ ≠ (N k₂).toAnnularCInfFramedSphere.core w₂
  dual_L_mid : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core w₁ = (L k₂).core w₂ → |w₂.1 2| < 3 / 4
  dual_gPos_north : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core w₁ =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core w₂ → -1 / 4 < w₂.1 2
  dual_gNeg_south : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (w₁ w₂ : SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core w₁ =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core w₂ → w₂.1 2 < 1 / 4
  dual_gPos_fin : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2}.Finite
  dual_gNeg_fin : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ →
    {q : SphereS2 × SphereS2 | (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2}.Finite
  dual_gPos_tr : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (q : SphereS2 × SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core q.1 =
      ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
      (annularSphereLocalCoreMap4D ((G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_gNeg_tr : ∀ (k₁ k₂ : χ), k₁ ≠ k₂ → ∀ (q : SphereS2 × SphereS2),
    (N k₁).toAnnularCInfFramedSphere.core q.1 =
      (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (N k₁).toAnnularCInfFramedSphere q.1)
      (annularSphereLocalCoreMap4D (((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_g_cancel : ∀ (k₁ k₂ : χ) (hne : k₁ ≠ k₂),
    let D1 := (N k₁).toAnnularCInfFramedSphere
    let gP := (G k₂).shiftFrame (v₁ k₂) (r₀ k₂) (hr₀ k₂) (hb₁ k₂)
    let gN := ((G k₂).shiftFrame (v₂ k₂) (r₀ k₂) (hr₀ k₂) (hb₂ k₂)).reverseOrientZ4D
    letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2} := (dual_gPos_fin k₁ k₂ hne).fintype
    letI : Fintype {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2} := (dual_gNeg_fin k₁ k₂ hne).fintype
    (∑ q : {q : SphereS2 × SphereS2 | D1.core q.1 = gP.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1.1)
        (annularSphereLocalCoreMap4D gP q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
    (∑ q : {q : SphereS2 × SphereS2 | D1.core q.1 = gN.core q.2},
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D1 q.1.1)
        (annularSphereLocalCoreMap4D gN q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  -- Neck embeddings and intersections of retained immersed caps within a single sphere.
  hNeck₁_inj : ∀ k : χ,
    Set.InjOn (fun w : SphereS2 => (N k).toAnnularCInfFramedSphere.core w) {w | |w.1 2 - 1 / 2| ≤ 1 / 8}
  hNeck₂_inj : ∀ k : χ,
    Set.InjOn (fun w : SphereS2 => (N k).toAnnularCInfFramedSphere.core w) {w | |w.1 2 + 1 / 2| ≤ 1 / 8}
  hNecks_disj : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 → |w₂.1 2 + 1 / 2| ≤ 1 / 8 →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂
  hNeck₁_avoid_rest : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, |w₁.1 2 - 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂
  hNeck₂_avoid_rest : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, |w₁.1 2 + 1 / 2| ≤ 1 / 8 →
      (|w₂.1 2| < 3 / 8 ∨ 5 / 8 < w₂.1 2 ∨ w₂.1 2 < -5 / 8) →
      (N k).toAnnularCInfFramedSphere.core w₁ ≠ (N k).toAnnularCInfFramedSphere.core w₂
  hPP_zone : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core w₁ = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core w₂ →
      -1 / 4 < w₁.1 2 ∧ -1 / 4 < w₂.1 2
  hNN_zone : ∀ k : χ,
    ∀ w₁ w₂ : SphereS2, w₁ ≠ w₂ →
      ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core w₁ = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core w₂ →
      w₁.1 2 < 1 / 4 ∧ w₂.1 2 < 1 / 4
  hPN_zone : ∀ k : χ,
    ∀ wP wN : SphereS2,
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core wP = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core wN →
      -1 / 4 < wP.1 2 ∧ wN.1 2 < 1 / 4
  hfin_PP : ∀ k : χ,
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2}.Finite
  hfin_NN : ∀ k : χ,
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2}.Finite
  hfin_PN : ∀ k : χ,
    {q : SphereS2 × SphereS2 | ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2}.Finite
  htr_PP : ∀ k : χ,
    ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1)
        (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_NN : ∀ k : χ,
    ∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 →
      ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1)
        (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  htr_PN : ∀ k : χ,
    ∀ q : SphereS2 × SphereS2,
      ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1)
        (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hsum_G : ∀ k : χ,
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2} := (hfin_PP k).fintype
      letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2} := (hfin_NN k).fintype
      letI : Fintype {q : SphereS2 × SphereS2 | ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2} := (hfin_PN k).fintype
      (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1.1)
          (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1.1)
          (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) +
      2 * (∑ q : {q : SphereS2 × SphereS2 | ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)).core q.1 = ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D.core q.2},
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₁ k) (r₀ k) (hr₀ k) (hb₁ k)) q.1.1)
          (annularSphereLocalCoreMap4D ((G k).shiftFrame (v₂ k) (r₀ k) (hr₀ k) (hb₂ k)).reverseOrientZ4D q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0

set_option maxHeartbeats 800000 in
```

## buildSmoothDoubleTubedCliffordDuals_4d
File: `BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean`

```lean
theorem buildSmoothDoubleTubedCliffordDuals_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅)
    (H_L : χ → C(Metric.closedBall (0 : Euc 3) 1, M))
    (hL_inj : ∀ k, Function.Injective (L k).framing)
    (hL_bij : ∀ k (w : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))))
    (hL_mid_KW : ∀ k (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W)
    (hL_disj_bdy : ∀ k l, Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map))
    (hL_pw : Pairwise (Disjoint on fun k => Set.range (L k).framing))
    (hL_disc_diag : ∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
      |w₀.1 2| < 3 / 4 ∧
      (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0)
    (hL_disc_off : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core))
    (hHL_bdy : ∀ k (w : SphereS2), H_L k ⟨w.1, mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w)
    (hfill_loop : ∀ γ : C(BoundaryS1, M),
      ∃ D_loop : C(ClosedD2, M), ∀ z : BoundaryS1, D_loop (boundaryS1ToD2 z) = γ z)
    (F : SmoothDoubleTubedCliffordNeckFamily orient C discCInf L) :
    ∃ dualCInf : χ → CInfFramedSphere M C.K_W,
      (∀ k, HasControlDiameter r δ_det (Set.range (dualCInf k).framing)) ∧
      (∀ k₁ k₂, Disjoint (Set.range (dualCInf k₁).framing) (Set.range (C.b_int k₂).map)) ∧
      (∀ (k : χ) (x : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((dualCInf k).framing (x, v)) ∘ sphereLocalFramedMap4D (dualCInf k) x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      LocallyFinite (fun k : χ => Set.range (discCInf k).framing ∪ Set.range (dualCInf k).framing) ∧
      (∀ k₁ k₂, {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite) ∧
      (∀ k₁ k₂ (q : ClosedD2 × SphereS2), (discCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
          (sphereLocalCoreMap4D (dualCInf k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0) ∧
      (∀ k, ∃ (hfin : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2}.Finite),
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2} := hfin.fintype
        (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2},
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
            (sphereLocalCoreMap4D (dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → ∃ (hfin : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite),
        letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin.fintype
        (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2},
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
            (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        ∃ (hfin : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite),
          (∀ q : SphereS2 × SphereS2, (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1)
              (sphereLocalCoreMap4D (dualCInf k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (letI : Fintype {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2} := hfin.fintype
           (∑ q : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2},
             manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1.1)
               (sphereLocalCoreMap4D (dualCInf k₂) q.1.2)
               (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0)) ∧
      (∀ k,
        ∃ (hfin : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}.Finite),
          (∀ q : SphereS2 × SphereS2, q.1 ≠ q.2 → (dualCInf k).core q.1 = (dualCInf k).core q.2 →
            manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1)
              (sphereLocalCoreMap4D (dualCInf k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
          (letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2} := hfin.fintype
           (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2},
             manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1.1)
               (sphereLocalCoreMap4D (dualCInf k) q.1.2)
               (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0))
```

## Step3PreparedSmoothNeckWitness5D
File: `BKKPR20_Step3_PreparedSmoothNeckWitness5D.lean`

```lean
structure Step3PreparedSmoothNeckWitness5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine}
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ) where
  I : Step3PreparedNeckInput5D orient C S_big
  F : SmoothDoubleTubedCliffordNeckFamily orient C I.discCInf I.L
```

## exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d
File: `BKKPR20_Step3_PreparedSmoothNeckWitness5D.lean`

```lean
theorem exists_annularGeomData_of_step2_collars_and_prepared_smooth_necks_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r)
    (hr_prop : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine))
    (orient : SmoothOrientation4D M)
    {δ_det : ControlRadius} {ι₁ ι₂ χ : Type} [DecidableEq ι₂]
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M}
    (hp_in : ∀ x, p x ∈ Set.range (att (perm x)).core ∩ Set.range (belt x).core)
    {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) χ)
    (hS_sph : S_sys.sph = SmoothOuterCollarSystem.sph belt att)
    (hS_colCore : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_sph : S_big.sph = SmoothOuterCollarSystem.sph belt att)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u))))
    (hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))
    (hWitness : Nonempty (Step3PreparedSmoothNeckWitness5D orient C S_big)) :
    ∃ G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ χ,
      G.perm = perm ∧ G.p = p ∧ G.S_sys = S_sys
```

## Step3PreparedSmoothProducerResidual5D
File: `BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean`

```lean
def Step3PreparedSmoothProducerResidual5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∃ F : Step3LocallyFiniteGeometry5D A'.belt A'.att A'.perm p pairX pairY,
          ∀ δ_det : ControlRadius,
            let X := step3ChosenScaleGeometry A' F
              (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
                S.F_self_smooth_int S.regular_level_five_halves) δ_det
            Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big)
```

## BKKPR20Step3Obligation5D_preparedSmoothNecks
File: `BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean`

```lean
def BKKPR20Step3Obligation5D_preparedSmoothNecks : Prop :=
∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∀ δ_det : ControlRadius,
          ∃ (r : M_mid → HalfLine)
            (_hr : Continuous r)
            (_hr_prop : Filter.Tendsto r (Filter.cocompact M_mid) (Filter.cocompact HalfLine))
            (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) A'.ι A'.κ χ
              A'.belt A'.att A'.perm p pairX pairY)
            (S_sys : AnnularSphereCollarDualSystem r δ_det (A'.ι ⊕ A'.κ) χ)
            (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (A'.ι ⊕ A'.κ) χ),
            (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
              (C.φ l '' whitneyModelOuterThickOpen)) ∧
            S_sys.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
            S_big.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
            (∀ γ : C(BoundaryS1, M_mid),
              ∃ G : C(ClosedD2, M_mid),
                (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
                ∀ u : ClosedD2, ∃ z : BoundaryS1,
                  dist (r (G u)) (r (γ z)) <
                    min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                      (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
            (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) ∧
            Nonempty (Step3PreparedSmoothNeckWitness5D orient C S_big)
```

## step3_prepared_smooth_obligation_of_producer
File: `BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean`

```lean
theorem step3_prepared_smooth_obligation_of_producer
    (h : Step3PreparedSmoothProducerResidual5D) : BKKPR20Step3Obligation5D_preparedSmoothNecks
```

## exists_cappedCylinder_product_preserving_bottom_preparedSmoothNecks_v2
File: `BKKPR20_Step3_PreparedSmoothPipelineV2_5D.lean`

```lean
theorem exists_cappedCylinder_product_preserving_bottom_preparedSmoothNecks_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedSmoothNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0)
```

## cappedCylinder_product_of_active_BKKPR20_preparedSmoothNecks_pipeline_v2_5d
File: `BKKPR20_Step3_PreparedSmoothPipelineV2_5D.lean`

```lean
theorem cappedCylinder_product_of_active_BKKPR20_preparedSmoothNecks_pipeline_v2_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedSmoothNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval)
```

## BKKPR20Step2Data5D.isotopyUpperHalfSlabControl
File: `BKKPR20_Step3_IsotopySlabControl5D.lean`

```lean
def BKKPR20Step2Data5D.isotopyUpperHalfSlabControl
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient)
    (F : GlobalIsotopy M_mid) (L : ℕ)
    (hΨ : ∀ y : A.R.C.upper,
      |(Wctrl.r (upperCollarTwistHomeo A.R.U_bot F.symm y).1).1 -
        (Wctrl.r y.1).1| ≤ (L : ℝ)) :
    Regular23SlabControl5D Wctrl
      (reindexRegular23Cobordism5D (A.R.isotopyUpperHalf F) A.eι A.eκ)
```

## Current acceptance (adopted decision 6)
File: `Accept/S3.lean`

```lean
import Poincare4DModern.Outer.BKKPR20_Step3_PreparedGeometryResidual5D

theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3PreparedProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedNecks :=
  Poincare4DModern.Outer.step3_prepared_obligation_of_producer h

#print axioms Poincare4DModern.Accept.step3_closed

```

# Continuation 2 — decision 8 local non-vacuity prerequisites

## exists_excess_partition_finite_incidence_4d
File: `BKKPR20_Step3_ExcessPairPartition5D.lean`

```lean
theorem exists_excess_partition_finite_incidence_4d
    (θ_S θ_T : A.ι → SphereS2) (p : A.ι → M)
    (hpS : ∀ i, (A.belt i).core (θ_S i) = p i)
    (hpT : ∀ i, (A.att (A.perm i)).core (θ_T i) = p i)
    (hdiag : ∀ i, manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (A.belt i) (θ_S i))
      (annularSphereLocalCoreMap4D (A.att (A.perm i)) (θ_T i))
      (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) :
    ∃ (χ : Type) (pairX : χ → A.ι) (pairY : χ → A.κ)
      (x y : χ → Bool → SphereS2),
      (∀ k s, (A.belt (pairX k)).core (x k s) = (A.att (pairY k)).core (y k s)) ∧
      (∀ k s, manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A.belt (pairX k)) (x k s))
        (annularSphereLocalCoreMap4D (A.att (pairY k)) (y k s))
        (sphereLocalCoord4D (x k s)) (sphereLocalCoord4D (y k s)) = signToInt s) ∧
      (∀ k s, x k s ≠ θ_S (pairX k)) ∧
      (∀ k s, y k s ≠ θ_T (A.perm.symm (pairY k))) ∧
      (∀ i j (a b : SphereS2), (A.belt i).core a = (A.att j).core b →
        (A.perm i = j → (a, b) ≠ (θ_S i, θ_T i)) →
        ∃ k s, (pairX k, x k s) = (i, a) ∧ (pairY k, y k s) = (j, b)) ∧
      Function.Injective (fun q : χ × Bool => (pairX q.1, x q.1 q.2)) ∧
      Function.Injective (fun q : χ × Bool => (pairY q.1, y q.1 q.2)) ∧
      (∀ i, {k : χ | pairX k = i}.Finite) ∧
      (∀ j, {k : χ | pairY k = j}.Finite)
```

## collarNvSystem
File: `BKKPR20_Step3_Collar_NonVacuity5D.lean`

```lean
def collarNvSystem :
    SmoothOuterCollarSystem collarNvR collarNvDelta Unit Unit Unit
      (fun _ => collarNvBelt) (fun _ => collarNvAtt) (Equiv.refl Unit) collarNvP
      (fun _ => ()) (fun _ => ())
```

## collarNvCross_eq
File: `BKKPR20_Step3_Collar_NonVacuity5D.lean`

```lean
theorem collarNvCross_eq (x : Euc4) :
    x ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core ↔
      x 0^2=1/2 ∧ x 1=1 ∧ x 2=0 ∧ x 3=0
```

## collarNv_inner_disjoint
File: `BKKPR20_Step3_Collar_NonVacuity5D.lean`

```lean
theorem collarNv_inner_disjoint :
    Disjoint (Set.range whitneyInnerParam) (Set.range collarNvBelt.core ∪ Set.range collarNvAtt.core)
```

## smoothOuterCollarSystem_euc4_nonvacuous
File: `BKKPR20_Step3_Collar_NonVacuity5D.lean`

```lean
theorem smoothOuterCollarSystem_euc4_nonvacuous :
    ∃ C : SmoothOuterCollarSystem collarNvR collarNvDelta Unit Unit Unit
      (fun _ => collarNvBelt) (fun _ => collarNvAtt) (Equiv.refl Unit) collarNvP
      (fun _ => ()) (fun _ => ()),
      ∃ x y : Euc4, x ≠ y ∧
        x ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core ∧
        y ∈ Set.range collarNvBelt.core ∩ Set.range collarNvAtt.core ∧
        x ∈ C.φ () '' whitneyModelOuterCollar ∧ y ∈ C.φ () '' whitneyModelOuterCollar
```

## collarNvDisc
File: `BKKPR20_Step3_DiscClifford_NonVacuity5D.lean`

```lean
def collarNvDisc : CInfFramedDisc (collarNvSystem.b_int ())
```

## whitneyDiscClifford_euc4_nonvacuous
File: `BKKPR20_Step3_DiscClifford_NonVacuity5D.lean`

```lean
theorem whitneyDiscClifford_euc4_nonvacuous :
    ∃ (d : CInfFramedDisc (collarNvSystem.b_int ()))
      (L : AnnularCInfFramedSphere Euc4 ∅),
      Function.Injective d.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (d.extMap (handleToEuc4 p)) ∘ d.extMap)
          (handleToEuc4 p))) ∧
      Function.Injective L.framing ∧
      (∀ (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (L.framing (w, v)) ∘ annularSphereLocalFramedMap4D L w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      Set.range L.framing ⊆ whitneyModelBigCollar ∧
      (∀ (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 →
        L.framing (w, v) ∉ collarNvSystem.K_W) ∧
      Disjoint (Set.range L.framing) (Set.range (collarNvSystem.b_int ()).map) ∧
      (∃ (u₀ : ClosedD2) (w₀ : SphereS2), |w₀.1 2| < 3 / 4 ∧
        ∀ u w, d.core u = L.core w ↔ u = u₀ ∧ w = w₀)
```

## Current acceptance (adopted decision 8)
File: `Accept/S3.lean`

```lean
import Poincare4DModern.Outer.BKKPR20_Step3_PreparedSmoothGeometryResidual5D

theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3PreparedSmoothProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Outer.step3_prepared_smooth_obligation_of_producer h

#print axioms Poincare4DModern.Accept.step3_closed

```

## neckFramedProfile_bijective_fderiv_zero
File: `BKKPR20_Step3_NeckModelRegularity5D.lean`

```lean
theorem neckFramedProfile_bijective_fderiv_zero (s : ℝ) :
    Function.Bijective (fderiv ℝ neckFramedProfile (s,0))
```

## exists_neckFramedProfile_regular_width
File: `BKKPR20_Step3_NeckModelRegularity5D.lean`

```lean
theorem exists_neckFramedProfile_regular_width {a b : ℝ} :
    ∃ η > (0:ℝ), ∀ s ∈ Icc a b, ∀ n : ℝ, |n| < η →
      0 < (neckFramedProfile (s,n)).1 ∧
        Function.Bijective (fderiv ℝ neckFramedProfile (s,n))
```

## neckModelMapZ_bijective_fderiv_of_profile
File: `BKKPR20_Step3_NeckModelRegularity5D.lean`

```lean
theorem neckModelMapZ_bijective_fderiv_of_profile
    {c ε : ℝ} (hε : 0 < ε) (w : SphereS2) (v : Euc 2)
    (hw : |w.1 2| < 1)
    (hP : 0 < (neckFramedProfile (2*(w.1 2-c),ε*v 1)).1)
    (hPbij : Function.Bijective (fderiv ℝ neckFramedProfile (2*(w.1 2-c),ε*v 1))) :
    Function.Bijective (fderiv ℝ (fun z : Euc4 =>
      neckModelMapZ c ε (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v)))
```

## exists_neckModelMapZ_regular_width
File: `BKKPR20_Step3_NeckModelRegularity5D.lean`

```lean
theorem exists_neckModelMapZ_regular_width :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ (c : ℝ), (c = 1/2 ∨ c = -1/2) →
      ∀ (p : SphereS2 × ClosedD2), |p.1.1 2-c| ≤ 1/8 →
        Function.Bijective (fderiv ℝ (fun z : Euc4 =>
          neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
          (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1)))
```

## neckModelMapZ_core_injOn
File: `BKKPR20_Step3_NeckModelRegularity5D.lean`

```lean
theorem neckModelMapZ_core_injOn (c ε : ℝ) :
    Set.InjOn (fun w : SphereS2 => neckModelMapZ c ε (w.1,0)) {w | |w.1 2|<1}
```

## Continuation 4 — later compiled statements

## neckCapHeight_lip
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
lemma neckCapHeight_lip (K : Euc 2 →L[ℝ] Euc 2) (e : ℝ) (x y : Euc4) :
    |neckCapHeight K e x - neckCapHeight K e y| ≤ (1+‖K‖)*‖x-y‖
```

## exists_neckCap_taylor
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
lemma exists_neckCap_taylor
    (H : Euc4 → Euc4) (P : Euc 2 →L[ℝ] Euc 2) (K : Euc 2 →L[ℝ] Euc 2)
    {e r : ℝ} (hr : 0<r)
    (hHcd : ContDiffOn ℝ ∞ H (Metric.ball 0 r))
    (hH0 : H 0 = WithLp.toLp 2 ![(0:ℝ),0,0,e])
    (hJ : ∀ q : Euc 2, fderiv ℝ H 0 (euc4IncL_A6 q) =
      euc2ProdToEuc4 (P q,K (P q)))
    {η : ℝ} (hη : 0<η) :
    ∃ a > 0, a ≤ r ∧ ∀ q : Euc 2, ‖q‖<a →
      ‖euc4PrjL_A6 (H (euc4IncL_A6 q)) - P q‖ ≤ η*‖q‖ ∧
      |neckCapHeight K e (H (euc4IncL_A6 q))| ≤ (1+‖K‖)*η*‖q‖
```

## exists_core_lin_bounds
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
lemma exists_core_lin_bounds (D : NeckBlendData_A6) :
    ∃ B : ℝ, 1≤B ∧ ∀ δ>0, ∀ z∈D.B_cyl, z 2=0 →
      ‖euc4PrjL_A6 (D.Φ_lin δ z)‖≤δ*B ∧
      ‖D.K_x (z 3)‖≤B ∧
      |(D.Φ_lin δ z) 3-neckHeightReparam δ D.c₀ D.c₁ (z 3)|≤δ*B^2
```

## height_gap_lower
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
lemma height_gap_lower (D : NeckBlendData_A6) {δ : ℝ} (hδ : 0<δ)
    (hδsm : δ*(D.c₀+D.c₁)≤1/2) {t : ℝ} (ht : -1/4≤t) :
    Real.smoothTransition (1/4) ≤ neckHeightReparam δ D.c₀ D.c₁ t+1
```

## height_gap_upper
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
lemma height_gap_upper (D : NeckBlendData_A6) {δ : ℝ} (hδ : 0<δ)
    (hδsm : δ*(D.c₀+D.c₁)≤1/2) {t : ℝ} (ht : t≤1/4) :
    1-Real.smoothTransition (3/4) ≤ 1-neckHeightReparam δ D.c₀ D.c₁ t
```

## exists_core_collision_in_endpoint_strip
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
theorem exists_core_collision_in_endpoint_strip (D : NeckBlendData_A6)
    (H : Euc4 → Euc4) (P : Euc 2 →L[ℝ] Euc 2) (K : Euc 2 →L[ℝ] Euc 2)
    {e : ℝ} (he : e=-1 ∨ e=1)
    (hH_cd : ContDiffOn ℝ ∞ H (Metric.ball 0 D.r_H))
    (hH0 : H 0 = WithLp.toLp 2 ![(0:ℝ),0,0,e])
    (hJ : ∀ q : Euc 2, fderiv ℝ H 0 (euc4IncL_A6 q) =
      euc2ProdToEuc4 (P q,K (P q)))
    (hP : Function.Bijective P)
    (hKe : ∀ t : ℝ, 1/4≤e*t → D.K_x t=K) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=H (euc4IncL_A6 q) → |z 3-e|≤2*D.ε
```

## exists_lower_core_collision_strip
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
theorem exists_lower_core_collision_strip (D : NeckBlendData_A6) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₀ (euc4IncL_A6 q) → |z 3+1|≤2*D.ε
```

## exists_upper_core_collision_strip
File: `BKKPR20_Step3_SmoothNeckCapIsolation5D.lean`

```lean
theorem exists_upper_core_collision_strip (D : NeckBlendData_A6) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₁ (euc4IncL_A6 q) → |z 3-1|≤2*D.ε
```

## exists_concrete_blend_of_data
File: `BKKPR20_Step3_SmoothNeckConcreteBlend5D.lean`

```lean
theorem exists_concrete_blend_of_data (D : NeckBlendData_A6) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
        let Φ := D.Φ_final δ;
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 + 1| ≤ 2 * D.ε →
            Φ z = D.H₀ (euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 - 1| ≤ 2 * D.ε →
            Φ z = D.H₁ (euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * D.ε ∧ |z 3| ≤ 1 + 2 * D.ε} ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3| ≤ 1 + 2 * D.ε →
            Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3| ≤ 1 + 2 * D.ε →
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < D.r_box ∧ |(Φ z) 2| < D.r_box ∧ |(Φ z) 3| < 1 + D.r_box) ∧
          (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * D.ε → |z 3| ≤ 1 + 2 * D.ε →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0)
```

## exists_concrete_blend_arbitrary_box
File: `BKKPR20_Step3_SmoothNeckConcreteBlend5D.lean`

```lean
theorem exists_concrete_blend_arbitrary_box (D : NeckBlendData_A6)
    {ρ : ℝ} (hρ : 0<ρ) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
        let Φ := D.Φ_final δ;
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 + 1| ≤ 2 * D.ε →
            Φ z = D.H₀ (euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 - 1| ≤ 2 * D.ε →
            Φ z = D.H₁ (euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ D.B_cyl ∧
          (∀ z ∈ D.B_cyl, Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z ∈ D.B_cyl,
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < ρ ∧ |(Φ z) 2| < ρ ∧ |(Φ z) 3| < 1 + ρ) ∧
          (∀ z ∈ D.B_cyl, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0)
```

## exists_exact_neckBlendData
File: `BKKPR20_Step3_SmoothNeckConcreteBlend5D.lean`

```lean
theorem exists_exact_neckBlendData
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Euc4 → Euc4)
    (hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2)
    (K₀ K₁ : Euc 2 →L[ℝ] Euc 2)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]))
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1)
    : ∃ D : NeckBlendData_A6, D.r_H=r_H ∧ D.r_box=r_box ∧ D.H₀=H₀ ∧ D.H₁=H₁ ∧
        D.cap₀=(fun δ w => δ • blendCapMap lam₀ w) ∧
        D.cap₁=(fun δ w => δ • blendCapMap lam₁ w)
```

## exists_lower_core_collision_cap
File: `BKKPR20_Step3_SmoothNeckConcreteBlend5D.lean`

```lean
theorem exists_lower_core_collision_cap (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₀ (Metric.ball 0 D.r_H)) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₀ (euc4IncL_A6 q) →
        z 3 = -1 ∧ q = D.cap₀ δ (euc4ToEuc2Prod z).1
```

## exists_upper_core_collision_cap
File: `BKKPR20_Step3_SmoothNeckConcreteBlend5D.lean`

```lean
theorem exists_upper_core_collision_cap (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₁ (Metric.ball 0 D.r_H)) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₁ (euc4IncL_A6 q) →
        z 3 = 1 ∧ q = D.cap₁ δ (euc4ToEuc2Prod z).1
```

## neckModelMapZ_core_radius
File: `BKKPR20_Step3_SmoothNeckRemovedCaps5D.lean`

```lean
theorem neckModelMapZ_core_radius {c ε : ℝ} (hc : c=1/2 ∨ c= -1/2)
    (w : SphereS2) (hw : |w.1 2-c|≤1/8) :
    let z := neckModelMapZ c ε (w.1,0)
    z 2 = 0 ∧ |z 3|≤1 ∧ ‖(euc4ToEuc2Prod z).1‖≤7/4
```

## smoothSouthCapDisk_removed_zone
File: `BKKPR20_Step3_SmoothNeckRemovedCaps5D.lean`

```lean
theorem smoothSouthCapDisk_removed_zone {u : Euc 2} (hu : ‖u‖≤7/4) :
    (smoothSouthCapDisk u) 2≤ -1/4
```

## smoothNorthCapDiskL_removed_zone
File: `BKKPR20_Step3_SmoothNeckRemovedCaps5D.lean`

```lean
theorem smoothNorthCapDiskL_removed_zone {u : Euc 2} (hu : ‖u‖≤7/4) :
    3/4≤(smoothNorthCapDiskL u) 2
```

## smoothSouthCapDiskL_removed_zone
File: `BKKPR20_Step3_SmoothNeckRemovedCaps5D.lean`

```lean
theorem smoothSouthCapDiskL_removed_zone {u : Euc 2} (hu : ‖u‖≤7/4) :
    (smoothSouthCapDiskL u) 2≤ -3/4
```

## mobiusBoostZ_eq_iff_sphere
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
lemma mobiusBoostZ_eq_iff_sphere {μ : ℝ} (hμ : |μ|<1) {a b : SphereS2} :
    mobiusBoostZ μ a.1=mobiusBoostZ μ b.1 ↔ a=b
```

## sphereLatStretch_eq_iff_sphere
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
lemma sphereLatStretch_eq_iff_sphere {d : ℝ} (hd : 0<d) {a b : SphereS2} :
    sphereLatStretch d a.1=sphereLatStretch d b.1 ↔ a=b
```

## neckRetained_G_coord_ne
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
lemma neckRetained_G_coord_ne {δ : ℝ} (hδ : 0<δ) {u q : Euc 2}
    (hu : ‖u‖≤7/4) (b : SphereS2) (hb : -1/4<b.1 2)
    (hchart : neckSouthStereoInv q=mobiusBoostZ (mobiusSouthParam δ) b.1) :
    q ≠ δ • blendCapMap 0 u
```

## neckRetained_L_north_coord_ne
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
lemma neckRetained_L_north_coord_ne {δ : ℝ} (hδ : 0<δ) {u q : Euc 2}
    (hu : ‖u‖≤7/4) (b : SphereS2) (hb : b.1 2<3/4)
    (hchart : neckGnomonicInv 1 q=sphereLatStretch δ⁻¹ b.1) :
    q ≠ δ • blendCapMap 1 u
```

## neckRetained_L_south_coord_ne
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
lemma neckRetained_L_south_coord_ne {δ : ℝ} (hδ : 0<δ) {u q : Euc 2}
    (hu : ‖u‖≤7/4) (b : SphereS2) (hb : -3/4<b.1 2)
    (hchart : neckGnomonicInv (-1) q=sphereLatStretch δ⁻¹ b.1) :
    q ≠ δ • blendCapMap 1 u
```

## exists_neck1_avoid_retained_G
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
theorem exists_neck1_avoid_retained_G (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₀ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₀ δ u=δ • blendCapMap 0 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2-1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → -1/4<b.1 2 →
      neckSouthStereoInv q=mobiusBoostZ (mobiusSouthParam δ) b.1 →
      D.Φ_final δ (neckModelMapZ (1/2) ε (w.1,0)) ≠ D.H₀ (euc4IncL_A6 q)
```

## exists_neck2_avoid_retained_G
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
theorem exists_neck2_avoid_retained_G (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₁ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₁ δ u=δ • blendCapMap 0 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2+1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → -1/4<b.1 2 →
      neckSouthStereoInv q=mobiusBoostZ (mobiusSouthParam δ) b.1 →
      D.Φ_final δ (neckModelMapZ (-1/2) ε (w.1,0)) ≠ D.H₁ (euc4IncL_A6 q)
```

## exists_neck1_avoid_retained_L
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
theorem exists_neck1_avoid_retained_L (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₁ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₁ δ u=δ • blendCapMap 1 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2-1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → b.1 2<3/4 →
      neckGnomonicInv 1 q=sphereLatStretch δ⁻¹ b.1 →
      D.Φ_final δ (neckModelMapZ (1/2) ε (w.1,0)) ≠ D.H₁ (euc4IncL_A6 q)
```

## exists_neck2_avoid_retained_L
File: `BKKPR20_Step3_SmoothNeckRetainedCaps5D.lean`

```lean
theorem exists_neck2_avoid_retained_L (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₀ (Metric.ball 0 D.r_H))
    (hcap : ∀ δ u, D.cap₀ δ u=δ • blendCapMap 1 u) :
    ∃ a>0, a≤D.r_H ∧ ∃ d>0, ∀ δ, 0<δ → δ≤d →
      ∀ ε, 0<ε → ε≤D.ε → ∀ w : SphereS2, |w.1 2+1/2|≤1/8 →
      ∀ (q : Euc 2) (b : SphereS2), ‖q‖<a → -3/4<b.1 2 →
      neckGnomonicInv (-1) q=sphereLatStretch δ⁻¹ b.1 →
      D.Φ_final δ (neckModelMapZ (-1/2) ε (w.1,0)) ≠ D.H₀ (euc4IncL_A6 q)
```

## step3CanonicalArchPt_thick
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
lemma step3CanonicalArchPt_thick {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (b : Bool) :
    step3CanonicalArchPt R b ∈ whitneyModelOuterThickOpen
```

## step3CanonicalArchPt_not_small
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
lemma step3CanonicalArchPt_not_small {R : ℝ} (hR : 1<R) (b : Bool) :
    step3CanonicalArchPt R b ∉ whitneyModelOuterCollar
```

## step3CanonicalArchPt_in_att
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
lemma step3CanonicalArchPt_in_att {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (k : χ) (b : Bool) :
    C.φ k (step3CanonicalArchPt R b) ∈ Set.range (att (pairY k)).core
```

## step3CanonicalArchPt_avoid_other
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
lemma step3CanonicalArchPt_avoid_other {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (k : χ) (b : Bool) :
    C.φ k (step3CanonicalArchPt R b) ∉
      (⋃ j ∈ ({j : ι ⊕ κ | j ≠ Sum.inr (pairY k)} : Set (ι ⊕ κ)),
        Set.range (SmoothOuterCollarSystem.sph belt att j).core)
```

## step3CanonicalArchPt_avoid_small
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
lemma step3CanonicalArchPt_avoid_small {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) (k : χ) (b : Bool) :
    C.φ k (step3CanonicalArchPt R b) ∉ ⋃ l, C.φ l '' whitneyModelOuterCollar
```

## step3CanonicalArchPt_global_injective
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
theorem step3CanonicalArchPt_global_injective {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) :
    Function.Injective (fun q : χ × Bool => C.φ q.1 (step3CanonicalArchPt R q.2))
```

## exists_step3CanonicalArchGuidePoints
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
theorem exists_step3CanonicalArchGuidePoints {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096) :
    ∃ x : χ → Bool → SphereS2,
      (∀ k b, (S.sph (Sum.inr (pairY k))).core (x k b) = C.φ k (step3CanonicalArchPt R b)) ∧
      (∀ k b, x k b ∈ step3GuideRegion S (Sum.inr (pairY k))) ∧
      Function.Injective (fun q : χ × Bool => ((Sum.inr (pairY q.1) : ι ⊕ κ),x q.1 q.2))
```

## step3CanonicalL_only_hits
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
theorem step3CanonicalL_only_hits
    (L : χ → AnnularCInfFramedSphere M ∅) (lp : χ×Bool → SphereS2)
    {R : ℝ} (hR : 1<R) (hRmax : R<1+1/4096)
    (hKW : ∀ k w, (L k).core w ∈ C.K_W → (L k).core w ∈ Set.range (att (pairY k)).core)
    (hL_hit : ∀ q : χ×Bool, (L q.1).core (lp q)=C.φ q.1 (step3CanonicalArchPt R q.2))
    (hL_att : ∀ k w, (L k).core w∈Set.range (att (pairY k)).core → ∃ b : Bool, w=lp (k,b))
    (k : χ) (w : SphereS2) (i : ι⊕κ)
    (hh : (L k).core w∈Set.range (SmoothOuterCollarSystem.sph belt att i).core) :
    i=Sum.inr (pairY k) ∧ ∃ b : Bool, w=lp (k,b)
```

## Step3PreparedNeckInput5D.disc_core_avoid_originalSpheres
File: `BKKPR20_Step3_GuideEndpointGeometry5D.lean`

```lean
theorem Step3PreparedNeckInput5D.disc_core_avoid_originalSpheres
    (k : χ) (u : ClosedD2) :
    (I.discCInf k).core u ∉ (⋃ i : ι ⊕ κ,Set.range (SmoothOuterCollarSystem.sph belt att i).core)
```

## step3NeckEndpoint_injective
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
theorem step3NeckEndpoint_injective {L G : χ × Bool → M}
    (hL : Injective L) (hG : Injective G) (hLG : ∀ q t, L q ≠ G t) :
    Injective (fun a : (χ×Bool)×Bool => step3NeckEndpoint L G a.1 a.2)
```

## exists_step3NeckGuideEndpointParams
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
theorem exists_step3NeckGuideEndpointParams
    (L G : χ × Bool → M)
    (hL : ∀ q, L q ∈ Set.range (S.sph (pair q.1)).core)
    (hG : ∀ q, G q ∈ Set.range (S.sph (pair q.1)).core)
    (hLgood : ∀ q, L q ∉ ((⋃ j ∈ ({j : ι | j ≠ pair q.1} : Set ι), Set.range (S.sph j).core) ∪ S.ObsCol))
    (hGgood : ∀ q, G q ∉ ((⋃ j ∈ ({j : ι | j ≠ pair q.1} : Set ι), Set.range (S.sph j).core) ∪ S.ObsCol))
    (hpts : Injective (fun a : (χ×Bool)×Bool => step3NeckEndpoint L G a.1 a.2)) :
    ∃ x : χ×Bool → Bool → SphereS2,
      (∀ q b, (S.sph (pair q.1)).core (x q b)=step3NeckEndpoint L G q b) ∧
      (∀ q b, x q b ∈ step3GuideRegion S (pair q.1)) ∧
      Injective (fun a : (χ×Bool)×Bool => (pair a.1.1,x a.1 a.2))
```

## step3NeckGuide_hitSet_finite
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
theorem step3NeckGuide_hitSet_finite
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q) (i : ι) :
    {w : SphereS2 | (S.sph i).core w ∈ ((⋃ k,Set.range (L k).core) ∪ ⋃ q,Set.range (G q).core)}.Finite
```

## step3NeckGuideObstacle_closed
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
lemma step3NeckGuideObstacle_closed
    (Disc : Set M) (hDisc : IsClosed Disc)
    (hLlf : LocallyFinite (fun k => Set.range (L k).core))
    (hGlf : LocallyFinite (fun q => Set.range (G q).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, IsOpen (UL q)) (hUG : ∀ q, IsOpen (UG q))
    (q : χ×Bool) : IsClosed (step3NeckGuideObstacle S pair L G Disc UL UG q)
```

## step3_neck_incidence_finite
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
lemma step3_neck_incidence_finite (hfin : ∀ i, {k : χ | pair k=i}.Finite) (i : ι) :
    {q : χ×Bool | pair q.1=i}.Finite
```

## step3NeckGuideArc_avoids_obstacle
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
lemma step3NeckGuideArc_avoids_obstacle
    {Z : ι → Set SphereS2}
    (X : Step3SphereArcStrips5D (fun q : χ×Bool => pair q.1) x
      (fun i => (step3GuideRegion S i)ᶜ ∪ Z i))
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q)
    (Disc : Set M) (hDisc : ∀ i, Disjoint Disc (Set.range (S.sph i).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, lp q∈UL q) (hUG : ∀ q, gp q∈UG q)
    (q : χ×Bool) :
    step3GuideArcImage S X q ⊆ (step3NeckGuideObstacle S pair L G Disc UL UG q)ᶜ
```

## exists_step3NeckGuideTubes_of_endpoints
File: `BKKPR20_Step3_NeckGuideClearance5D.lean`

```lean
theorem exists_step3NeckGuideTubes_of_endpoints
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hinj : Function.Injective (fun a : (χ×Bool)×Bool => (pair a.1.1,x a.1 a.2)))
    (hx : ∀ q b, x q b∈step3GuideRegion S (pair q.1))
    (hne : ∀ i, (step3GuideRegion S i).Nonempty) (hproper : ∀ i, (step3GuideRegion S i)ᶜ.Nonempty)
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q)
    (hLlf : LocallyFinite (fun k => Set.range (L k).core))
    (hGlf : LocallyFinite (fun q => Set.range (G q).core))
    (Disc : Set M) (hDiscClosed : IsClosed Disc) (hDisc : ∀ i, Disjoint Disc (Set.range (S.sph i).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, IsOpen (UL q)) (hUG : ∀ q, IsOpen (UG q))
    (hULhit : ∀ q, lp q∈UL q) (hUGhit : ∀ q, gp q∈UG q) :
    ∃ (V : χ×Bool → Set M) (ρ : χ×Bool → ℝ) (E : χ×Bool → Euc4 → M) (inv : χ×Bool → M → Euc4),
      (∀ q, IsCompact (closure (V q))) ∧ Pairwise (Disjoint on fun q => closure (V q)) ∧
      LocallyFinite (fun q => closure (V q)) ∧
      (∀ q, Disjoint (closure (V q)) (step3NeckGuideObstacle S pair L G Disc UL UG q)) ∧
      ∀ q, 0<ρ q ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (E q) ∧
        Set.InjOn (E q) (Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (E q z) ∘ E q) z)) ∧
        E q '' Metric.thickening (ρ q) step3GuideAxis ⊆ V q ∧
        IsOpen (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (inv q) (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis, inv q (E q z)=z) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, E q (inv q y)=y) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, inv q y ∈ Metric.thickening (ρ q) step3GuideAxis) ∧
        E q (step3GuideAxisParam (if q.2 then 1 else -1)) = (L q.1).core (lp q) ∧
        E q (step3GuideAxisParam (if q.2 then -1 else 1)) = (G q).core (gp q) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          E q z ∈ Set.range (S.sph (pair q.1)).core ↔ z 0=0 ∧ z 1=0)
```

## SmoothDoubleTubeNeckData.external_zone_of_parts
File: `BKKPR20_Step3_DoubleTubeCrossTransport5D.lean`

```lean
theorem SmoothDoubleTubeNeckData.external_zone_of_parts
    (T : AnnularCInfFramedSphere M ∅) (Z : SphereS2 → Prop)
    (hL : Disjoint (Set.range L.core) (Set.range T.core))
    (h₁ : Disjoint N.core_neckBand₁ (Set.range T.core))
    (h₂ : Disjoint N.core_neckBand₂ (Set.range T.core))
    (hP : ∀ a w : SphereS2, (G.shiftFrame v₁ r₀ hr₀ hb₁).core a = T.core w → Z w)
    (hN : ∀ a w : SphereS2,
      (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core a = T.core w → Z w) :
    ∀ a w : SphereS2, N.toAnnularCInfFramedSphere.core a = T.core w → Z w
```

## step3_endpointSchur
File: `BKKPR20_Step3_EndpointSchur5D.lean`

```lean
theorem step3_endpointSchur
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (hJ : Function.Bijective J)
    (P : Euc 2 →L[ℝ] Euc 2) (hP : Function.Bijective P)
    (hP_eq : ∀ w, (J (w,0)).1 = P w) :
    ∃ (B K Q : Euc 2 →L[ℝ] Euc 2),
      Function.Bijective Q ∧
      ∀ w v : Euc 2, J (w,v) = (P w+B v,K (P w+B v)+Q v)
```

## step3_endpointSchur_triangular
File: `BKKPR20_Step3_EndpointSchur5D.lean`

```lean
theorem step3_endpointSchur_triangular
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (P B K Q : Euc 2 →L[ℝ] Euc 2)
    (hJ : ∀ w v : Euc 2, J (w,v) = (P w+B v,K (P w+B v)+Q v))
    (ha : 0 < Q (WithLp.toLp 2 ![(1:ℝ),0]) 0)
    (hc : 0 < Q (WithLp.toLp 2 ![(0:ℝ),1]) 1)
    (ht : Q (WithLp.toLp 2 ![(0:ℝ),1]) 0=0) :
    ∃ (Bx Bt : Euc 2) (a b c : ℝ), 0<a ∧ 0<c ∧
      ∀ (w v : Euc 2),
        let X := P w + v 0 • Bx + v 1 • Bt
        J (w,v)=(X,K X+WithLp.toLp 2 ![a*(v 0),b*(v 0)+c*(v 1)])
```

## Step3OuterCollarAvoidingDuals_A7.att_incidence_finite
File: `BKKPR20_Step3_PartnerDualClearance5D.lean`

```lean
theorem Step3OuterCollarAvoidingDuals_A7.att_incidence_finite
    (j : κ) : {k : Col.χ | Col.pairY k = j}.Finite
```

## exists_step3_alignedPartnerDuals
File: `BKKPR20_Step3_PartnerDualClearance5D.lean`

```lean
theorem exists_step3_alignedPartnerDuals
    (hreg : ∀ (j : κ) (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.dual (Sum.inr j)).framing (w,v)) ∘
        annularSphereLocalFramedMap4D (D.dual (Sum.inr j)) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    ∃ G : Col.χ → AnnularCInfFramedSphere M ∅,
      (∀ k, Set.range (G k).framing ⊆ Set.range (D.dual (Sum.inr (Col.pairY k))).framing) ∧
      LocallyFinite (fun k => Set.range (G k).framing) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((G k).framing (w,v)) ∘ annularSphereLocalFramedMap4D (G k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      (∀ k, (G k).core southPoleS2 = (att (Col.pairY k)).core (D.s_dual (Sum.inr (Col.pairY k)))) ∧
      (∀ k w, (G k).core w ∈ (⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core) →
        w = southPoleS2) ∧
      (∀ k, Disjoint (Set.range (G k).framing)
        (⋃ l, closure (Col.C.φ l '' whitneyModelOuterThickOpen))) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), -1/4 ≤ w.1 2 →
        (G k).framing (w,v) ∉ ⋃ i, Set.range (SmoothOuterCollarSystem.sph belt att i).core)
```

## step3_annularAlgInter_zero_of_disjoint
File: `BKKPR20_Step3_PartnerIntersectionTransport5D.lean`

```lean
theorem step3_annularAlgInter_zero_of_disjoint
    (L T : AnnularCInfFramedSphere M ∅)
    (hd : Disjoint (Set.range L.core) (Set.range T.core)) :
    ∃ hfin : {q : SphereS2 × SphereS2 | L.core q.1 = T.core q.2}.Finite,
      annularAlgInter orient L T hfin = 0
```

## smoothDoubleTube_partner_intersections_transport
File: `BKKPR20_Step3_PartnerIntersectionTransport5D.lean`

```lean
theorem smoothDoubleTube_partner_intersections_transport
    {L G : AnnularCInfFramedSphere M ∅}
    {v₁ v₂ : Euc 2} {r₀ : ℝ} {hr₀ : 0 < r₀}
    {hb₁ : ‖v₁‖ + r₀ ≤ 1} {hb₂ : ‖v₂‖ + r₀ ≤ 1}
    (N : SmoothDoubleTubeNeckData L G v₁ v₂ r₀ hr₀ hb₁ hb₂)
    (T : AnnularCInfFramedSphere M ∅)
    (hL : Disjoint (Set.range T.core) (Set.range L.core))
    (havoid₁ : ∀ (a w : SphereS2), |w.1 2 - 1/2| ≤ 1/8 →
      T.core a ≠ N.toAnnularCInfFramedSphere.core w)
    (havoid₂ : ∀ (a w : SphereS2), |w.1 2 + 1/2| ≤ 1/8 →
      T.core a ≠ N.toAnnularCInfFramedSphere.core w)
    (hPzone : ∀ (a w : SphereS2), T.core a = (G.shiftFrame v₁ r₀ hr₀ hb₁).core w →
      -1/4 < w.1 2)
    (hNzone : ∀ (a w : SphereS2),
      T.core a = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core w →
      w.1 2 < 1/4)
    (hfinP : {q : SphereS2 × SphereS2 | T.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2}.Finite)
    (hfinN : {q : SphereS2 × SphereS2 |
      T.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2}.Finite)
    (htrP : ∀ q : SphereS2 × SphereS2, T.core q.1 = (G.shiftFrame v₁ r₀ hr₀ hb₁).core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₁ r₀ hr₀ hb₁) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (htrN : ∀ q : SphereS2 × SphereS2,
      T.core q.1 = (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core q.2 →
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D T q.1)
        (annularSphereLocalCoreMap4D (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) :
    let D := N.toAnnularCInfFramedSphere
    ∃ hfin : {q : SphereS2 × SphereS2 | D.core q.1 = T.core q.2}.Finite,
      (∀ q : SphereS2 × SphereS2, D.core q.1 = T.core q.2 →
        manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D D q.1)
          (annularSphereLocalCoreMap4D T q.2)
          (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
      annularAlgInter orient D T hfin =
        annularAlgInter orient T (G.shiftFrame v₁ r₀ hr₀ hb₁) hfinP +
        annularAlgInter orient T (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D hfinN
```

## SmoothDoubleTubeNeckData.range_core_subset_step3
File: `BKKPR20_Step3_DoubleTubeCoreDecomposition5D.lean`

```lean
theorem SmoothDoubleTubeNeckData.range_core_subset_step3 :
    Set.range N.toAnnularCInfFramedSphere.core ⊆
      Set.range L.core ∪ Set.range (G.shiftFrame v₁ r₀ hr₀ hb₁).core ∪
      Set.range (G.shiftFrame v₂ r₀ hr₀ hb₂).reverseOrientZ4D.core ∪
      N.core_neckBand₁ ∪ N.core_neckBand₂
```

## step3_locallyFinite_of_proper_control_anchors
File: `BKKPR20_Step3_PreparedInputLocalFiniteness5D.lean`

```lean
theorem step3_locallyFinite_of_proper_control_anchors
    {M : Type*} [TopologicalSpace M] {χ : Type*}
    (r : M → HalfLine) (hr : IsProperMap r)
    (δ : ControlRadius) (hδ : ∀ t, δ t ≤ 1)
    (A F : χ → Set M)
    (hAlf : LocallyFinite A) (hAne : ∀ k, (A k).Nonempty)
    (hAF : ∀ k, A k ⊆ F k)
    (hFsmall : ∀ k, HasControlDiameter r δ (F k)) :
    LocallyFinite F
```

## Step3PreparedNeckInput5D.disc_framing_locallyFinite
File: `BKKPR20_Step3_PreparedInputLocalFiniteness5D.lean`

```lean
theorem Step3PreparedNeckInput5D.disc_framing_locallyFinite
    {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {orient : SmoothOrientation4D M}
    {r : M → HalfLine} {δ : ControlRadius} {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅} {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    {C : SmoothOuterCollarSystem r (step3CollarRadius δ) ι κ χ belt att perm p pairX pairY}
    {Sbig : AnnularSphereCollarDualSystem r (step3CollarRadius δ) (ι ⊕ κ) χ}
    (I : Step3PreparedNeckInput5D orient C Sbig)
    (hr : IsProperMap r) (hδ : ∀ t, δ t ≤ 1) :
    LocallyFinite (fun k => Set.range (I.discCInf k).framing)
```

## exists_step3_fixedRawPreparedInput_locallyFinite
File: `BKKPR20_Step3_PreparedInputLocalFiniteness5D.lean`

```lean
theorem exists_step3_fixedRawPreparedInput_locallyFinite :
    let X := step3_fixedRawGeometry A F hSP
    ∃ I : Step3PreparedNeckInput5D orient X.C X.S_big,
      LocallyFinite (fun k => Set.range (I.discCInf k).framing)
```

## step3_locallyFinite_union
File: `BKKPR20_Step3_FinalNeckLocalFiniteness5D.lean`

```lean
theorem step3_locallyFinite_union
    {M : Type*} [TopologicalSpace M] {χ : Type*} {A B : χ → Set M}
    (hA : LocallyFinite A) (hB : LocallyFinite B) :
    LocallyFinite (fun k => A k ∪ B k)
```

## exists_step3_local_perturbation_carriers
File: `BKKPR20_Step3_FinalNeckLocalFiniteness5D.lean`

```lean
theorem exists_step3_local_perturbation_carriers
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] {χ : Type*}
    (K : χ → Set M) (hc : ∀ k, IsCompact (K k)) (hlf : LocallyFinite K) :
    ∃ U : χ → Set M, (∀ k, IsOpen (U k)) ∧ (∀ k, K k ⊆ U k) ∧
      (∀ k, IsCompact (closure (U k))) ∧ LocallyFinite (fun k => closure (U k))
```

## step3_smoothDoubleTube_final_framing_locallyFinite
File: `BKKPR20_Step3_FinalNeckLocalFiniteness5D.lean`

```lean
theorem step3_smoothDoubleTube_final_framing_locallyFinite
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {χ : Type} {K : Set M}
    (L G : χ → AnnularCInfFramedSphere M K)
    (v₁ v₂ : χ → Euc 2) (r₀ : χ → ℝ) (hr₀ : ∀ k, 0 < r₀ k)
    (hb₁ : ∀ k, ‖v₁ k‖ + r₀ k ≤ 1) (hb₂ : ∀ k, ‖v₂ k‖ + r₀ k ≤ 1)
    (N : ∀ k, SmoothDoubleTubeNeckData (L k) (G k) (v₁ k) (v₂ k)
      (r₀ k) (hr₀ k) (hb₁ k) (hb₂ k))
    (hL : LocallyFinite (fun k => Set.range (L k).framing))
    (hG : LocallyFinite (fun k => Set.range (G k).framing))
    (K₁ K₂ : χ → Set M)
    (hK₁ : LocallyFinite K₁) (hK₂ : LocallyFinite K₂)
    (h₁ : ∀ k, (N k).ψ₁ '' (neckModelMapZ (1 / 2) (N k).ε₁ ''
      {p : Euc 3 × Euc 2 | p.1 ∈ SphereS2 ∧ |p.1 2 - 1 / 2| ≤ 1 / 8 ∧
        p.2 ∈ Metric.closedBall 0 1}) ⊆ K₁ k)
    (h₂ : ∀ k, (N k).ψ₂ '' (neckModelMapZ (-1 / 2) (N k).ε₂ ''
      {p : Euc 3 × Euc 2 | p.1 ∈ SphereS2 ∧ |p.1 2 + 1 / 2| ≤ 1 / 8 ∧
        p.2 ∈ Metric.closedBall 0 1}) ⊆ K₂ k) :
    LocallyFinite (fun k => Set.range (N k).toAnnularCInfFramedSphere.framing)
```

## step3GuideClosedBox_subset_thickening
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
lemma step3GuideClosedBox_subset_thickening {ρ ε : ℝ} (hρ : 0<ρ) (hε : 2*ρ<ε) :
    step3GuideClosedBox ρ ⊆ Metric.thickening ε step3GuideAxis
```

## exists_step3GuideBox_subset_open
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
theorem exists_step3GuideBox_subset_open {U : Set Euc4} (hU : IsOpen U)
    (haxis : step3GuideAxis ⊆ U) :
    ∃ ρ>0, step3GuideClosedBox ρ ⊆ U
```

## exists_step3GuideBox_clearance
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
theorem exists_step3GuideBox_clearance {M : Type*} [TopologicalSpace M]
    {E : Euc4→M} {U : Set Euc4} {V : Set M}
    (hU : IsOpen U) (haxis : step3GuideAxis ⊆ U) (hE : ContinuousOn E U)
    (hV : IsOpen V) (hclear : E '' step3GuideAxis ⊆ V) :
    ∃ ρ>0, step3GuideClosedBox ρ ⊆ U ∧ E '' step3GuideClosedBox ρ ⊆ V
```

## step3GuideBoxSaturate_smooth
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
lemma step3GuideBoxSaturate_smooth (r s : ℝ) :
    ContDiff ℝ ∞ (step3GuideBoxSaturate r s)
```

## step3GuideBoxSaturate_eq
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
lemma step3GuideBoxSaturate_eq {r s : ℝ} (hr : 0<r) (hrs : r<s)
    {z : Euc4} (hz : z∈step3GuideClosedBox r) :
    step3GuideBoxSaturate r s z=z
```

## step3GuideBoxSaturate_mem
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
lemma step3GuideBoxSaturate_mem {r s : ℝ} (hr : 0<r) (hrs : r<s)
    (z : Euc4) : step3GuideBoxSaturate r s z∈step3GuideBox s
```

## exists_step3GuideBox_globalExtension
File: `BKKPR20_Step3_GuideBoxClearance5D.lean`

```lean
theorem exists_step3GuideBox_globalExtension {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r s : ℝ} (hr : 0<r) (hrs : r<s) {f : Euc4→M}
    (hf : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ f (step3GuideBox s)) :
    ∃ ψ : Euc4→M, ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ψ ∧
      Set.EqOn ψ f (step3GuideClosedBox r) ∧ Set.range ψ ⊆ f '' step3GuideBox s
```

## Continuation 4 — orientation and offset alignment statements

## exists_step3_maximalAtlas_of_regularChart
File: `BKKPR20_Step3_ChartOrientation5D.lean`

```lean
theorem exists_step3_maximalAtlas_of_regularChart {U : Set Euc4}
    (hU : IsOpen U) (E : Euc4 → M)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E U) :
    ∃ e : OpenPartialHomeomorph M Euc4,
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M ∧
      e.target=U ∧ e.source=E '' U ∧
      (∀ z ∈ U,e (E z)=z) ∧ (∀ z ∈ U,e.symm z=E z)
```

## step3_manifoldTransverseSign_chart_pushforward
File: `BKKPR20_Step3_ChartOrientation5D.lean`

```lean
theorem step3_manifoldTransverseSign_chart_pushforward
    (orient : SmoothOrientation4D M)
    {E : Euc4 → M} {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M)
    {U : Set Euc4} (hU : IsOpen U) (hsrc : E '' U ⊆ e.source)
    (hinv : ∀ z ∈ U,e (E z)=z)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    {α β : Euc 2 → Euc4} {a b : Euc 2}
    (hα : ContDiffAt ℝ ∞ α a) (hβ : ContDiffAt ℝ ∞ β b)
    (hEq : α a=β b) (hp : α a∈U) :
    manifoldTransverseSign4D orient (E ∘ α) (E ∘ β) a b =
      orient.chartSign e (E (α a)) * transverseSign (rfl : 2+2=4) α β a b
```

## step3_oppositeTransverseSigns_chart_transport
File: `BKKPR20_Step3_ChartOrientation5D.lean`

```lean
theorem step3_oppositeTransverseSigns_chart_transport
    (orient : SmoothOrientation4D M)
    {U S : Set Euc4} (hU : IsOpen U)
    (hS : IsPreconnected S) (hSU : S ⊆ U)
    (E : Euc4 → M)
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E U)
    {α₀ α₁ β₀ β₁ : Euc 2 → Euc4} {a₀ a₁ b₀ b₁ : Euc 2}
    (ha₀ : ContDiffAt ℝ ∞ α₀ a₀) (ha₁ : ContDiffAt ℝ ∞ α₁ a₁)
    (hb₀ : ContDiffAt ℝ ∞ β₀ b₀) (hb₁ : ContDiffAt ℝ ∞ β₁ b₁)
    (hEq₀ : α₀ a₀=β₀ b₀) (hEq₁ : α₁ a₁=β₁ b₁)
    (hp₀ : α₀ a₀∈S) (hp₁ : α₁ a₁∈S)
    (hsign₀ : transverseSign (rfl : 2+2=4) α₀ β₀ a₀ b₀=1)
    (hsign₁ : transverseSign (rfl : 2+2=4) α₁ β₁ a₁ b₁=-1) :
    manifoldTransverseSign4D orient (E ∘ α₀) (E ∘ β₀) a₀ b₀ ≠ 0 ∧
    manifoldTransverseSign4D orient (E ∘ α₀) (E ∘ β₀) a₀ b₀ =
      - manifoldTransverseSign4D orient (E ∘ α₁) (E ∘ β₁) a₁ b₁
```

## liftThinSuperEllipsoidAnnular_modelCertificate_4d
File: `BKKPR20_Step3_CanonicalLiftModelCertificate5D.lean`

```lean
theorem liftThinSuperEllipsoidAnnular_modelCertificate_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (hdisc_avoid_big : ∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll)
    (hdisc_core_ext : ∀ k : χ, ∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
      discCoreMap4D (discCInf k) u = C.φ k (whitneyInnerCoreEuc4 u))
    (hdisc_core_col : ∀ (k : χ) (u : ClosedD2), 63 / 64 ≤ ‖(u : Euc 2)‖ →
      (discCInf k).core u = C.φ k (whitneyInnerCoreEuc4 u.1)) :
    ∃ (L : χ → AnnularCInfFramedSphere M ∅)
      (H_L : χ → C(Metric.closedBall (0 : Euc 3) 1, M)),
      (∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) ∧
      (∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen) ∧
      (∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (L k).framing)) ∧
      (∀ k, Function.Injective (L k).framing) ∧
      (∀ k (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) ∧
      (∀ k l, Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) ∧
      Pairwise (Disjoint on fun k => Set.range (L k).framing) ∧
      (∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
        w₀.1 2 = 0 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
          (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) ∧
      (∀ k (w : SphereS2), H_L k ⟨w.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), (L k).framing (w,v) ∈ C.K_W →
        (L k).framing (w,v) ∈ Set.range (att (pairY k)).core) ∧
      ∃ (a b : SphereS2) (R : ℝ),
        1 < R ∧ R < 1+1/4096 ∧ a.1 0=0 ∧ b.1 0=0 ∧ a.1 1=b.1 1 ∧ a.1 2= -b.1 2 ∧ 0<a.1 2 ∧
        (∀ k, (L k).core a = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),-R]))) ∧
        (∀ k, (L k).core b = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),R]))) ∧
        (∀ k (w : SphereS2), (L k).core w ∈ Set.range (att (pairY k)).core ↔ w=a ∨ w=b) ∧
        ∃ (m : ℕ) (hm : 1 ≤ m) (Lraw : χ → AnnularCInfFramedSphere M ∅),
          R = thinSuperEllipsoidArchHitRadius m (1/4096) ∧
          rotZ90SphereS2 (rotX90SphereS2 a) =
            thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num) ∧
          rotZ90SphereS2 (rotX90SphereS2 b) =
            thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num) ∧
          (∀ k, L k = (Lraw k).rotZ90.rotX90) ∧
          (∀ k w u, annularSphereLocalCoreMap4D (Lraw k) w u =
            C.φ k (sphereLocalCoreMap4D
              (thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)) w u))
```

## step3_derivativeDet_same_sign_of_preconnected
File: `BKKPR20_Step3_EndpointSignConstancy5D.lean`

```lean
theorem step3_derivativeDet_same_sign_of_preconnected
    {n : ℕ} {U S : Set (Euc n)} (hU : IsOpen U)
    (hS : IsPreconnected S) (hSU : S⊆U)
    {F : Euc n → Euc n} (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ z∈S, LinearMap.det (fderiv ℝ F z).toLinearMap ≠ 0)
    {x y : Euc n} (hx : x∈S) (hy : y∈S) :
    0 < LinearMap.det (fderiv ℝ F x).toLinearMap ↔
      0 < LinearMap.det (fderiv ℝ F y).toLinearMap
```

## step3_liftedModelArchSigns
File: `BKKPR20_Step3_EndpointSignConstancy5D.lean`

```lean
theorem step3_liftedModelArchSigns
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (E : Euc4→M)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E whitneyModelOuterThickOpen)
    (hbij : ∀ z∈whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E whitneyModelOuterThickOpen)
    {m : ℕ} (hm : 1≤m)
    (hR : thinSuperEllipsoidArchHitRadius m (1/4096) < 1+1/4096) :
    let pNeg : Euc 2 := WithLp.toLp 2 ![0,-thinSuperEllipsoidArchHitRadius m (1/4096)]
    let pPos : Euc 2 := WithLp.toLp 2 ![0,thinSuperEllipsoidArchHitRadius m (1/4096)]
    let wNeg := thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num)
    let wPos := thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num)
    let L := thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)
    manifoldTransverseSign4D orient (E ∘ archSheet4D) (E ∘ sphereLocalCoreMap4D L wNeg)
      pNeg (sphereLocalCoord4D wNeg) ≠ 0 ∧
    manifoldTransverseSign4D orient (E ∘ archSheet4D) (E ∘ sphereLocalCoreMap4D L wNeg)
      pNeg (sphereLocalCoord4D wNeg) =
      -manifoldTransverseSign4D orient (E ∘ archSheet4D) (E ∘ sphereLocalCoreMap4D L wPos)
      pPos (sphereLocalCoord4D wPos)
```

## step3_endpointSchur_det
File: `BKKPR20_Step3_EndpointDeterminants5D.lean`

```lean
theorem step3_endpointSchur_det
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (P B K Q : Euc 2 →L[ℝ] Euc 2)
    (hJ : ∀ w v : Euc 2, J (w,v)=(P w+B v,K (P w+B v)+Q v)) :
    LinearMap.det J.toLinearMap =
      LinearMap.det P.toLinearMap * LinearMap.det Q.toLinearMap
```

## step3_horizontal_transverse_det
File: `BKKPR20_Step3_EndpointDeterminants5D.lean`

```lean
theorem step3_horizontal_transverse_det
    (P B A : Euc 2 →L[ℝ] Euc 2)
    (J : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2))
    (hJ : ∀ w v : Euc 2,J (w,v)=(P w,B w+A v)) :
    LinearMap.det J.toLinearMap = LinearMap.det P.toLinearMap * LinearMap.det A.toLinearMap
```

## step3_sheetTransition_det_ne_zero
File: `BKKPR20_Step3_ArchSignTransport5D.lean`

```lean
theorem step3_sheetTransition_det_ne_zero
    {A F : Euc 2 → M} {T : Euc 2 → Euc 2} {x : Euc 2}
    (hA : ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A (T x))
    (hT : DifferentiableAt ℝ T x)
    (hF : Injective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (heq : F=ᶠ[𝓝 x] A ∘ T) :
    LinearMap.det (fderiv ℝ T x).toLinearMap ≠ 0
```

## step3_oppositeSigns_sheetTransition
File: `BKKPR20_Step3_ArchSignTransport5D.lean`

```lean
theorem step3_oppositeSigns_sheetTransition
    (orient : SmoothOrientation4D M)
    {A F B₀ B₁ : Euc 2 → M} {T : Euc 2 → Euc 2}
    {U S : Set (Euc 2)} (hU : IsOpen U) (hS : IsPreconnected S) (hSU : S⊆U)
    (hT : ContDiffOn ℝ ∞ T U)
    (hA : ∀ x∈S, ContMDiffAt (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ A (T x))
    (hF : ∀ x∈S, Injective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (heq : ∀ x∈U, F x=A (T x))
    {x₀ x₁ y₀ y₁ : Euc 2} (hx₀ : x₀∈S) (hx₁ : x₁∈S)
    (h0 : manifoldTransverseSign4D orient A B₀ (T x₀) y₀ ≠ 0)
    (h1 : manifoldTransverseSign4D orient A B₀ (T x₀) y₀ =
      -manifoldTransverseSign4D orient A B₁ (T x₁) y₁) :
    manifoldTransverseSign4D orient F B₀ x₀ y₀ ≠ 0 ∧
    manifoldTransverseSign4D orient F B₀ x₀ y₀ =
      -manifoldTransverseSign4D orient F B₁ x₁ y₁
```

## step3_annularCoreChart_injective_deriv
File: `BKKPR20_Step3_ArchSignsOnAttachingSphere5D.lean`

```lean
theorem step3_annularCoreChart_injective_deriv
    (g : AnnularCInfFramedSphere M ∅)
    (hreg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (n : SphereS2) (u : Euc 2) :
    Injective (fderiv ℝ (chartAt Euc4 (annularSphereLocalCoreMap4D g n u) ∘
      annularSphereLocalCoreMap4D g n) u)
```

## step3_liftedModelArchSigns_annular
File: `BKKPR20_Step3_ArchSignsOnAttachingSphere5D.lean`

```lean
theorem step3_liftedModelArchSigns_annular
    (orient : SmoothOrientation4D M)
    (E : Euc4→M)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E whitneyModelOuterThickOpen)
    (hbij : ∀ z∈whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E whitneyModelOuterThickOpen)
    (g : AnnularCInfFramedSphere M ∅) (hg_inj : Injective g.core)
    (hg_reg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (hExact : Set.range g.core ∩ E '' whitneyModelOuterThickOpen =
      E '' {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0})
    (hSouth : g.core southPoleS2 ∉ E '' whitneyModelOuterThickOpen)
    {m : ℕ} (hm : 1≤m)
    (hR : thinSuperEllipsoidArchHitRadius m (1/4096) < 1+1/4096) :
    let pNeg : Euc 2 := WithLp.toLp 2 ![0,-thinSuperEllipsoidArchHitRadius m (1/4096)]
    let pPos : Euc 2 := WithLp.toLp 2 ![0,thinSuperEllipsoidArchHitRadius m (1/4096)]
    let wNeg := thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num)
    let wPos := thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num)
    let L := thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)
    ∃ qNeg qPos : SphereS2,
      g.core qNeg = E (archSheet4D pNeg) ∧
      g.core qPos = E (archSheet4D pPos) ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) ≠ 0 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qPos)
        (E ∘ sphereLocalCoreMap4D L wPos) (sphereLocalCoord4D qPos) (sphereLocalCoord4D wPos)
```

## exists_step3_smooth_offset_hit_graph
File: `BKKPR20_Step3_SmoothOffsetHitGraph5D.lean`

```lean
theorem exists_step3_smooth_offset_hit_graph
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (G₁ : AnnularCInfFramedSphere M K₁) (G₂ : AnnularCInfFramedSphere M K₂)
    (x₀ y₀ : SphereS2)
    (hpt : G₁.core x₀ = G₂.core y₀)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
      (annularSphereLocalCoreMap4D G₂ y₀) (sphereLocalCoord4D x₀)
      (sphereLocalCoord4D y₀) ≠ 0) :
    ∃ (ρ : ℝ) (h : Euc 2 → Euc 3), 0<ρ ∧ ρ≤1 ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 ρ) ∧ h 0 = y₀.1 ∧
      ∀ v ∈ Metric.ball (0:Euc 2) ρ, h v ∈ SphereS2 ∧
        G₂.extMap (h v,v) ∈ Set.range G₁.core
```

## AnnularCInfFramedSphere.reparamFiberRotation_range_subset
File: `BKKPR20_Step3_OffsetReparam5D.lean`

```lean
lemma AnnularCInfFramedSphere.reparamFiberRotation_range_subset :
    Set.range (G.reparamFiberRotation R I hR hRn hInv η hη hη1).framing ⊆ Set.range G.framing
```

## AnnularCInfFramedSphere.reparamFiberRotation_core
File: `BKKPR20_Step3_OffsetReparam5D.lean`

```lean
lemma AnnularCInfFramedSphere.reparamFiberRotation_core
    (h0 : ∀ w, R (w,0)=w) :
    (G.reparamFiberRotation R I hR hRn hInv η hη hη1).core=G.core
```

## AnnularCInfFramedSphere.reparamFiberRotation_bijective_fderiv
File: `BKKPR20_Step3_OffsetReparam5D.lean`

```lean
theorem AnnularCInfFramedSphere.reparamFiberRotation_bijective_fderiv
    (hG : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x,v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (x : SphereS2) (v : ClosedD2) :
    let G' := G.reparamFiberRotation R I hR hRn hInv η hη hη1
    Function.Bijective (fderiv ℝ (chartAt Euc4 (G'.framing (x,v)) ∘ annularSphereLocalFramedMap4D G' x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)))
```

## exists_step3_offsetAlignedPartner_4d
File: `BKKPR20_Step3_AlignedPartner5D.lean`

```lean
theorem exists_step3_offsetAlignedPartner_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (A : AnnularCInfFramedSphere M K₁) (G : AnnularCInfFramedSphere M K₂)
    (hG : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x,v)) ∘ annularSphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))))
    (x₀ : SphereS2)
    (hpt : A.core x₀=G.core southPoleS2)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
      (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
      (sphereLocalCoord4D southPoleS2) ≠ 0) :
    ∃ (η : ℝ) (G' : AnnularCInfFramedSphere M K₂),
      0<η ∧ η≤1 ∧ G'.core=G.core ∧
      (∀ x : SphereS2, annularSphereLocalCoreMap4D G' x=annularSphereLocalCoreMap4D G x) ∧
      Set.range G'.framing ⊆ Set.range G.framing ∧
      (∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (x,v)) ∘ annularSphereLocalFramedMap4D G' x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)))) ∧
      (∀ v : ClosedD2, G'.framing (southPoleS2,v) ∈ Set.range A.core) ∧
      (∀ v : Euc 2, ∃ Φ : SmoothS2Diffeo, ∀ w : Euc 3,
        G'.extMap (w,v)=G.extMap (Φ.toFun w,η • v))
```

## exists_step3_alignedPartner_poleHits_4d
File: `BKKPR20_Step3_AlignedPartnerPoleHits5D.lean`

```lean
theorem exists_step3_alignedPartner_poleHits_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (A : AnnularCInfFramedSphere M K₁) (G : AnnularCInfFramedSphere M K₂)
    (hAinj : Function.Injective A.core)
    (x₀ : SphereS2) (hpt : A.core x₀=G.core southPoleS2)
    (hunique : ∀ w : SphereS2,G.core w∈Set.range A.core → w=southPoleS2)
    (hfixed : ∀ v : ClosedD2,G.framing (southPoleS2,v)∈Set.range A.core)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
      (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
      (sphereLocalCoord4D southPoleS2)≠0)
    {Bad : Set M} (hBad : IsClosed Bad) (hclear : Disjoint (Set.range G.core) Bad) :
    ∃ ρ>0, ρ≤1/4 ∧
      (∀ (v : ClosedD2), ‖v.1‖<ρ → ∀ w : SphereS2,
        G.framing (w,v)∈Set.range A.core ↔ w=southPoleS2) ∧
      (∀ (v : ClosedD2), ‖v.1‖<ρ → ∀ w : SphereS2,G.framing (w,v)∉Bad) ∧
      Set.InjOn (fun v : ClosedD2=>G.framing (southPoleS2,v)) {v | ‖v.1‖<ρ} ∧
      (∀ (v : Euc 2), ‖v‖<ρ → ∀ (r : ℝ) (hr : 0<r) (hb : ‖v‖+r≤1),
        let Gv := G.shiftFrame v r hr hb
        (∃! x : SphereS2,A.core x=Gv.core southPoleS2) ∧
        ∀ x : SphereS2, A.core x=Gv.core southPoleS2 →
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x)
            (annularSphereLocalCoreMap4D Gv southPoleS2) (sphereLocalCoord4D x)
            (sphereLocalCoord4D southPoleS2)=
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D A x₀)
            (annularSphereLocalCoreMap4D G southPoleS2) (sphereLocalCoord4D x₀)
            (sphereLocalCoord4D southPoleS2))
```

## step3_reflectX0_south
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma step3_reflectX0_south : reflectX0SphereS2 southPoleS2=southPoleS2
```

## AnnularCInfFramedSphere.reflectNormal_extMap
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reflectNormal_extMap (w : Euc 3) (v : Euc 2) :
    G.reflectNormal.extMap (w,v)=G.extMap (w,reflectV0Euc2CLE v)
```

## AnnularCInfFramedSphere.reflectNormal_framing
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reflectNormal_framing (w : SphereS2) (v : ClosedD2) :
    G.reflectNormal.framing (w,v)=G.framing (w,reflectV0ClosedD2 v)
```

## AnnularCInfFramedSphere.reflectNormal_core
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reflectNormal_core : G.reflectNormal.core=G.core
```

## AnnularCInfFramedSphere.reflectNormal_coreMap
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reflectNormal_coreMap (w : SphereS2) :
    annularSphereLocalCoreMap4D G.reflectNormal w=annularSphereLocalCoreMap4D G w
```

## AnnularCInfFramedSphere.reflectNormal_range_framing
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reflectNormal_range_framing :
    Set.range G.reflectNormal.framing=Set.range G.framing
```

## AnnularCInfFramedSphere.reverseOrient_range_framing
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reverseOrient_range_framing :
    Set.range G.reverseOrient.framing=Set.range G.framing
```

## AnnularCInfFramedSphere.reverseOrient_range_core
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma AnnularCInfFramedSphere.reverseOrient_range_core :
    Set.range G.reverseOrient.core=Set.range G.core
```

## step3FrameDet
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
def step3FrameDet (w : SphereS2) (v : ClosedD2) : ℝ :=
  LinearMap.det (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
    (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))).toLinearMap

private lemma step3Frame_diff (w : SphereS2) (v : ClosedD2) :
    DifferentiableAt ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))
```

## step3FrameDet_reflectNormal
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma step3FrameDet_reflectNormal (w : SphereS2) (v : ClosedD2) :
    step3FrameDet G.reflectNormal w v= -step3FrameDet G w (reflectV0ClosedD2 v)
```

## step3FrameDet_reverseOrient
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
lemma step3FrameDet_reverseOrient (w : SphereS2) (v : ClosedD2) :
    step3FrameDet G.reverseOrient w v= -step3FrameDet G (reflectX0SphereS2 w) v
```

## exists_step3_orientAlignedPartner_4d
File: `BKKPR20_Step3_PartnerOrientation5D.lean`

```lean
theorem exists_step3_orientAlignedPartner_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hG : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (α : Euc 2→M) (a : Euc 2)
    (hpt : α a=G.core southPoleS2)
    (htr : manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G southPoleS2)
      a (sphereLocalCoord4D southPoleS2)≠0)
    (sign : ℤ) (hsign : sign=1 ∨ sign= -1) (positive : Bool) :
    ∃ (G' : AnnularCInfFramedSphere M K) (flipS flipN : Bool),
      G'=(if flipN then (if flipS then G.reverseOrient else G).reflectNormal else (if flipS then G.reverseOrient else G)) ∧
      Set.range G'.framing=Set.range G.framing ∧ Set.range G'.core=Set.range G.core ∧
      G'.core southPoleS2=G.core southPoleS2 ∧
      (∀ (w : SphereS2) (v : ClosedD2), G'.framing (w,v)=G.framing
        ((if flipS then reflectX0SphereS2 w else w),(if flipN then reflectV0ClosedD2 v else v))) ∧
      (∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G'.framing (w,v)) ∘ annularSphereLocalFramedMap4D G' w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D G' southPoleS2)
        a (sphereLocalCoord4D southPoleS2)=sign ∧
      (0 < step3FrameDet G' southPoleS2 ⟨0,mem_closedBall_self zero_le_one⟩ ↔ positive=true)
```

## exists_step3GuideEndpointTwist
File: `BKKPR20_Step3_GuideEndpointTwist5D.lean`

```lean
theorem exists_step3GuideEndpointTwist {ρ : ℝ} (hρ : 0<ρ) (v₀ v₁ : Euc 2) (hv₀ : v₀≠0) (hv₁ : v₁≠0) :
    ∃ (D : Euc4≃ₜEuc4) (θ₀ θ₁ : ℝ),
      ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
      D (step3GuideAxisParam (-1))=step3GuideAxisParam (-1) ∧
      D (step3GuideAxisParam 1)=step3GuideAxisParam 1 ∧
      (∀ z, (euc4ToEuc2Prod (D z)).1=(euc4ToEuc2Prod z).1) ∧
      (∃ ρ'>0, D '' Metric.thickening ρ' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis) ∧
      (∀ z : Euc4, fderiv ℝ D.symm (step3GuideAxisParam (-1)) z =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, rot2Mat (-θ₀) (euc4ToEuc2Prod z).2)) ∧
      (∀ z : Euc4, fderiv ℝ D.symm (step3GuideAxisParam 1) z =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, rot2Mat (-θ₁) (euc4ToEuc2Prod z).2)) ∧
      fderiv ℝ D.symm (step3GuideAxisParam (-1)) (euc2ProdToEuc4 (0,v₀))=
        euc2ProdToEuc4 (0,WithLp.toLp 2 ![(0:ℝ),‖v₀‖]) ∧
      fderiv ℝ D.symm (step3GuideAxisParam 1) (euc2ProdToEuc4 (0,v₁))=
        euc2ProdToEuc4 (0,WithLp.toLp 2 ![(0:ℝ),‖v₁‖])
```

## step3GuideRot2CLM_det
File: `BKKPR20_Step3_GuideTwistTransport5D.lean`

```lean
lemma step3GuideRot2CLM_det (θ : ℝ) : LinearMap.det (step3GuideRot2CLM θ).toLinearMap=1
```

## step3_rotatedSchur_positive
File: `BKKPR20_Step3_GuideTwistTransport5D.lean`

```lean
lemma step3_rotatedSchur_positive (Q : Euc 2 →L[ℝ] Euc 2)
    (hQ : 0 < LinearMap.det Q.toLinearMap)
    (θ : ℝ) (hθ : rot2Mat (-θ) (Q (WithLp.toLp 2 ![(0:ℝ),1])) =
      WithLp.toLp 2 ![(0:ℝ),‖Q (WithLp.toLp 2 ![(0:ℝ),1])‖]) :
    let Q' := (step3GuideRot2CLM (-θ)).comp Q
    0 < Q' (WithLp.toLp 2 ![(1:ℝ),0]) 0 ∧
      0 < Q' (WithLp.toLp 2 ![(0:ℝ),1]) 1 ∧
      Q' (WithLp.toLp 2 ![(0:ℝ),1]) 0 = 0
```

## step3GuideTube_applyTwist
File: `BKKPR20_Step3_GuideTwistTransport5D.lean`

```lean
theorem step3GuideTube_applyTwist
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hEi : Set.InjOn E (Metric.thickening ρ step3GuideAxis))
    (hEb : ∀ z∈Metric.thickening ρ step3GuideAxis,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis))
    (hLeft : ∀ z∈Metric.thickening ρ step3GuideAxis, inv (E z)=z)
    {A : Set M} (hSheet : ∀ z∈Metric.thickening ρ step3GuideAxis, E z∈A ↔ z 0=0 ∧ z 1=0)
    (hD : ContDiff ℝ ∞ D) (hDi : ContDiff ℝ ∞ D.symm)
    (hPlane : ∀ z, ((D z) 0=0 ∧ (D z) 1=0) ↔ (z 0=0 ∧ z 1=0))
    (hSub : D '' Metric.thickening ρ' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis) :
    let E' := E ∘ D
    let inv' := D.symm ∘ inv
    ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E' ∧
      Set.InjOn E' (Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z∈Metric.thickening ρ' step3GuideAxis,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (E' z) ∘ E') z)) ∧
      E' '' Metric.thickening ρ' step3GuideAxis ⊆ E '' Metric.thickening ρ step3GuideAxis ∧
      IsOpen (E' '' Metric.thickening ρ' step3GuideAxis) ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv' (E' '' Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z∈Metric.thickening ρ' step3GuideAxis, inv' (E' z)=z) ∧
      (∀ y∈E' '' Metric.thickening ρ' step3GuideAxis, E' (inv' y)=y) ∧
      (∀ y∈E' '' Metric.thickening ρ' step3GuideAxis, inv' y∈Metric.thickening ρ' step3GuideAxis) ∧
      (∀ z∈Metric.thickening ρ' step3GuideAxis, E' z∈A ↔ z 0=0 ∧ z 1=0)
```

## guideFlip2_det
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
lemma guideFlip2_det (b : Bool) : LinearMap.det (guideFlip2 b).toLinearEquiv.toLinearMap = if b then -1 else 1
```

## guideFlip4_norm
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
lemma guideFlip4_norm (bh bv : Bool) (z : Euc4) : ‖guideFlip4 bh bv z‖=‖z‖
```

## guideFlip4_axis
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
lemma guideFlip4_axis (bh bv : Bool) (s : ℝ) : guideFlip4 bh bv (step3GuideAxisParam s)=step3GuideAxisParam s
```

## guideFlip4_plane
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
lemma guideFlip4_plane (bh bv : Bool) (z : Euc4) :
    ((guideFlip4 bh bv z) 0=0 ∧ (guideFlip4 bh bv z) 1=0) ↔ (z 0=0 ∧ z 1=0)
```

## guideFlip4_thickening
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
lemma guideFlip4_thickening (bh bv : Bool) (ρ : ℝ) :
    (guideFlip4 bh bv) '' Metric.thickening ρ step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis
```

## exists_guideFlip_normalize_two
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
lemma exists_guideFlip_normalize_two (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (h : 0<LinearMap.det P₀.toLinearMap * LinearMap.det P₁.toLinearMap) :
    ∃ b : Bool, 0<LinearMap.det ((guideFlip2 b).toContinuousLinearMap.comp P₀).toLinearMap ∧
      0<LinearMap.det ((guideFlip2 b).toContinuousLinearMap.comp P₁).toLinearMap
```

## exists_step3GuideEndpointNormalForm
File: `BKKPR20_Step3_GuideNormalForm5D.lean`

```lean
theorem exists_step3GuideEndpointNormalForm
    {ρ : ℝ} (hρ : 0<ρ)
    (J₀ J₁ : (Euc 2×Euc 2) →L[ℝ] (Euc 2×Euc 2))
    (P₀ P₁ B₀ B₁ K₀ K₁ Q₀ Q₁ : Euc 2 →L[ℝ] Euc 2)
    (hJ₀ : ∀ w v : Euc 2,J₀ (w,v)=(P₀ w+B₀ v,K₀ (P₀ w+B₀ v)+Q₀ v))
    (hJ₁ : ∀ w v : Euc 2,J₁ (w,v)=(P₁ w+B₁ v,K₁ (P₁ w+B₁ v)+Q₁ v))
    (hP : 0<LinearMap.det P₀.toLinearMap*LinearMap.det P₁.toLinearMap)
    (hQ : 0<LinearMap.det Q₀.toLinearMap*LinearMap.det Q₁.toLinearMap) :
    ∃ (D : Euc4≃ₜEuc4) (ρ' : ℝ) (P'₀ P'₁ K'₀ K'₁ : Euc 2→L[ℝ]Euc 2)
      (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2) (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ),
      0<ρ' ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ D.symm ∧
      D (step3GuideAxisParam (-1))=step3GuideAxisParam (-1) ∧
      D (step3GuideAxisParam 1)=step3GuideAxisParam 1 ∧
      (∀ z, ((D z) 0=0 ∧ (D z) 1=0) ↔ (z 0=0 ∧ z 1=0)) ∧
      D '' Metric.thickening ρ' step3GuideAxis ⊆ Metric.thickening ρ step3GuideAxis ∧
      0<LinearMap.det P'₀.toLinearMap ∧ 0<LinearMap.det P'₁.toLinearMap ∧
      0<a₀ ∧ 0<a₁ ∧ 0<c₀ ∧ 0<c₁ ∧
      (∀ w v : Euc 2,
        let X := P'₀ w+v 0 • Bx₀+v 1 • Bt₀
        fderiv ℝ D.symm (step3GuideAxisParam (-1)) (euc2ProdToEuc4 (J₀ (w,v))) =
          euc2ProdToEuc4 (X,K'₀ X+WithLp.toLp 2 ![a₀*v 0,b₀*v 0+c₀*v 1])) ∧
      (∀ w v : Euc 2,
        let X := P'₁ w+v 0 • Bx₁+v 1 • Bt₁
        fderiv ℝ D.symm (step3GuideAxisParam 1) (euc2ProdToEuc4 (J₁ (w,v))) =
          euc2ProdToEuc4 (X,K'₁ X+WithLp.toLp 2 ![a₁*v 0,b₁*v 0+c₁*v 1]))
```

## exists_step3_endpointChart_pullback
File: `BKKPR20_Step3_SmoothNeckEndpointChart5D.lean`

```lean
theorem exists_step3_endpointChart_pullback
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {U : Set Euc4} (hU : IsOpen U)
    (E : Euc4 → M) (inv : M → Euc4)
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hV : IsOpen (E '' U))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' U))
    (hEi : ∀ z ∈ U, inv (E z)=z)
    (hiE : ∀ y ∈ E '' U, E (inv y)=y)
    (hiU : ∀ y ∈ E '' U, inv y∈U)
    (x : Euc4) (hx : x∈U)
    (hEbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E x) ∘ E) x))
    (F : Euc4 → M)
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F)
    (hF0 : F 0=E x)
    (hFbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0))
    (htr : IsManifoldTransverseAt 4
      (F ∘ euc4IncL_A6) (fun v : Euc 2 => E (x+euc4IncR_A6 v)) 0 0) :
    ∃ r>0,
      let H := inv ∘ F;
      ContDiffOn ℝ ∞ H (Metric.ball 0 r) ∧ H 0=x ∧
      Set.InjOn H (Metric.ball 0 r) ∧
      (∀ p∈Metric.ball 0 r, H p∈U ∧ E (H p)=F p) ∧
      Function.Bijective (fderiv ℝ H 0) ∧
      Function.Bijective (euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6))
```

## step3_capFrameMap_regular
File: `BKKPR20_Step3_SmoothNeckCapFrameChart5D.lean`

```lean
theorem step3_capFrameMap_regular
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} (g : AnnularCInfFramedSphere M K)
    (θ : SphereS2) (v : ClosedD2) (B : Euc 2 ≃L[ℝ] Euc 2)
    (hreg : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (g.framing (θ,v)) ∘ annularSphereLocalFramedMap4D g θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1))))
    (cap : Euc 2 → Euc 3) (hcap : ContDiff ℝ ∞ cap)
    (hmem : ∀ u, cap u∈SphereS2) (hcap0 : cap 0=θ.1)
    (τ : Euc 2 → Euc 2) (hτ0 : τ 0=sphereLocalCoord4D θ)
    (hτcd : ContDiffAt ℝ ∞ τ 0) (hτbij : Function.Bijective (fderiv ℝ τ 0))
    (hτ : cap =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D θ ∘ τ) :
    let F := step3CapFrameMap g cap v.1 B;
    ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F ∧ F 0=g.framing (θ,v) ∧
    Function.Bijective (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0) ∧
    (∀ (β : Euc 2 → M) (y : Euc 2),
      IsManifoldTransverseAt 4 (F ∘ euc4IncL_A6) β 0 y ↔
      IsManifoldTransverseAt 4 (fun u : Euc 2 => g.extMap (sphereLocalParam4D θ u,v.1)) β
        (sphereLocalCoord4D θ) y)
```

## neckGnomonicInv_eq_gnomonicN
File: `BKKPR20_Step3_SmoothNeckCapFrameChart5D.lean`

```lean
lemma neckGnomonicInv_eq_gnomonicN (u : Euc 2) :
    neckGnomonicInv 1 u=(gnomonicN u).1
```

## neckGnomonicInv_eq_gnomonicS
File: `BKKPR20_Step3_SmoothNeckCapFrameChart5D.lean`

```lean
lemma neckGnomonicInv_eq_gnomonicS (u : Euc 2) :
    neckGnomonicInv (-1) u=(gnomonicS u).1
```

## neckSouthStereoInv_regular_chart
File: `BKKPR20_Step3_SmoothNeckCapFrameChart5D.lean`

```lean
theorem neckSouthStereoInv_regular_chart :
    ContDiff ℝ ∞ neckSouthStereoInv ∧ (∀ u, neckSouthStereoInv u∈SphereS2) ∧
    neckSouthStereoInv 0=southPoleS2.1 ∧
    ∃ τ : Euc 2 → Euc 2, τ 0=sphereLocalCoord4D southPoleS2 ∧
      ContDiffAt ℝ ∞ τ 0 ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      neckSouthStereoInv =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D southPoleS2 ∘ τ
```

## neckGnomonicInv_north_regular_chart
File: `BKKPR20_Step3_SmoothNeckCapFrameChart5D.lean`

```lean
theorem neckGnomonicInv_north_regular_chart :
    ContDiff ℝ ∞ (neckGnomonicInv 1) ∧ (∀ u, neckGnomonicInv 1 u∈SphereS2) ∧
    neckGnomonicInv 1 0=northPoleS2.1 ∧
    ∃ τ : Euc 2 → Euc 2, τ 0=sphereLocalCoord4D northPoleS2 ∧
      ContDiffAt ℝ ∞ τ 0 ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      neckGnomonicInv 1 =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D northPoleS2 ∘ τ
```

## neckGnomonicInv_south_regular_chart
File: `BKKPR20_Step3_SmoothNeckCapFrameChart5D.lean`

```lean
theorem neckGnomonicInv_south_regular_chart :
    ContDiff ℝ ∞ (neckGnomonicInv (-1)) ∧ (∀ u, neckGnomonicInv (-1) u∈SphereS2) ∧
    neckGnomonicInv (-1) 0=southPoleS2.1 ∧
    ∃ τ : Euc 2 → Euc 2, τ 0=sphereLocalCoord4D southPoleS2 ∧
      ContDiffAt ℝ ∞ τ 0 ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      neckGnomonicInv (-1) =ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D southPoleS2 ∘ τ
```

## exists_neckBlend_in_guide
File: `BKKPR20_Step3_SmoothNeckGuideBlend5D.lean`

```lean
theorem exists_neckBlend_in_guide
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (D : NeckBlendData_A6) {U : Set Euc4}
    (E : Euc4→M) (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hEinj : Set.InjOn E U)
    (hEbij : ∀ z∈U, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    {ρ : ℝ} (hρ : 0<ρ) (hbox : step3GuideBox ρ ⊆ U) :
    ∃ d>0, ∀ δ, 0<δ → δ≤d →
      let ψ := E ∘ D.Φ_final δ;
      ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ ψ ∧
      Set.InjOn ψ D.B_cyl ∧
      (∀ z∈D.B_cyl, D.Φ_final δ z∈step3GuideBox ρ ∧
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ψ z) ∘ ψ) z)) ∧
      (∀ z∈D.B_cyl, 1/2≤‖(euc4ToEuc2Prod z).1‖ →
        (euc4ToEuc2Prod (D.Φ_final δ z)).1≠0)
```

## exists_neckBlend_guide_flatStrips
File: `BKKPR20_Step3_SmoothNeckGuideBlend5D.lean`

```lean
theorem exists_neckBlend_guide_flatStrips
    {M : Type} [MetricSpace M] (D : NeckBlendData_A6)
    (E F₀ F₁ : Euc4→M)
    (hF₀ : ∀ z∈Metric.ball (0:Euc4) D.r_H, E (D.H₀ z)=F₀ z)
    (hF₁ : ∀ z∈Metric.ball (0:Euc4) D.r_H, E (D.H₁ z)=F₁ z) :
    ∃ d>0, ∀ δ, 0<δ → δ≤d → ∀ ε, 0<ε → ε≤D.ε →
      (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
        E (D.Φ_final δ (neckFlatLower ε u v))=F₀ (euc2ProdToEuc4 (D.cap₀ δ u,(δ*ε)•v))) ∧
      (∀ (u v : Euc 2), ‖u‖≤5/2 → ‖v‖≤3/2 →
        E (D.Φ_final δ (neckFlatUpper ε u v))=
          F₁ (euc2ProdToEuc4 (D.cap₁ δ u,(δ*ε)•reflectV1Euc2CLE v)))
```

## step3_capFrame_match_Gpos
File: `BKKPR20_Step3_SmoothNeckCapFrameMatches5D.lean`

```lean
theorem step3_capFrame_match_Gpos (G : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Φ : SmoothS2Diffeo)
    (hΦ : ∀ w, Φ.toFun w=mobiusBoostZ (mobiusSouthParam δ) w)
    (v₁ : Euc 2) (r : ℝ) (hr : 0<r) (hb : ‖v₁‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap G neckSouthStereoInv v₁ (ContinuousLinearEquiv.refl ℝ (Euc 2))
      (euc2ProdToEuc4 (δ • blendCapMap 0 u,r•v)) =
      ((G.reparamS2 Φ).shiftFrame v₁ r hr hb).extMap (smoothSouthCapDisk u,v)
```

## step3_capFrame_match_Lnorth
File: `BKKPR20_Step3_SmoothNeckCapFrameMatches5D.lean`

```lean
theorem step3_capFrame_match_Lnorth (L : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Ψ : SmoothS2Diffeo)
    (hΨ : ∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w)
    (r : ℝ) (hr : 0<r) (hb : ‖(0:Euc 2)‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap L (neckGnomonicInv 1) 0 reflectV1Euc2CLE
      (euc2ProdToEuc4 (δ • blendCapMap 1 u,r•reflectV1Euc2CLE v)) =
      ((L.reparamS2 Ψ).shiftFrame 0 r hr hb).extMap (smoothNorthCapDiskL u,v)
```

## step3_capFrame_match_Lsouth
File: `BKKPR20_Step3_SmoothNeckCapFrameMatches5D.lean`

```lean
theorem step3_capFrame_match_Lsouth (L : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Ψ : SmoothS2Diffeo)
    (hΨ : ∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w)
    (r : ℝ) (hr : 0<r) (hb : ‖(0:Euc 2)‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap L (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2))
      (euc2ProdToEuc4 (δ • blendCapMap 1 u,r•v)) =
      ((L.reparamS2 Ψ).shiftFrame 0 r hr hb).extMap (smoothSouthCapDiskL u,v)
```

## step3_capFrame_match_Gneg
File: `BKKPR20_Step3_SmoothNeckCapFrameMatches5D.lean`

```lean
theorem step3_capFrame_match_Gneg (G : AnnularCInfFramedSphere M K)
    {δ : ℝ} (hδ : 0<δ) (Φ : SmoothS2Diffeo)
    (hΦ : ∀ w, Φ.toFun w=mobiusBoostZ (mobiusSouthParam δ) w)
    (v₂ : Euc 2) (r : ℝ) (hr : 0<r) (hb : ‖v₂‖+r≤1)
    (u v : Euc 2) (hu : ‖u‖<3) :
    step3CapFrameMap G neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE)
      (euc2ProdToEuc4 (δ • blendCapMap 0 u,r•reflectV1Euc2CLE v)) =
      (((G.reparamS2 Φ).shiftFrame v₂ r hr hb).reverseOrientZ4D).extMap
        (reflectZEuc3CLE (smoothSouthCapDisk u),v)
```

## step3GuideSheet_transition
File: `BKKPR20_Step3_GuideSheetTransverse5D.lean`

```lean
theorem step3GuideSheet_transition :
    let T := euc4PrjR_A6 ∘ inv ∘ a
    let τ := fun u : Euc 2 => T u-T q
    let β := fun v : Euc 2 => E (x+euc4IncR_A6 v)
    ContDiffAt ℝ ∞ T q ∧ Function.Bijective (fderiv ℝ T q) ∧
      τ q=0 ∧ ContDiffAt ℝ ∞ τ q ∧ fderiv ℝ τ q=fderiv ℝ T q ∧
      a =ᶠ[𝓝 q] β ∘ τ
```

## step3GuideSheet_transverse_iff
File: `BKKPR20_Step3_GuideSheetTransverse5D.lean`

```lean
theorem step3GuideSheet_transverse_iff (f : Euc 2→M) (y : Euc 2) :
    IsManifoldTransverseAt 4 f a y q ↔
      IsManifoldTransverseAt 4 f (fun v : Euc 2 => E (x+euc4IncR_A6 v)) y 0
```

## step3GuideSheet_sign_relation
File: `BKKPR20_Step3_GuideSheetTransverse5D.lean`

```lean
theorem step3GuideSheet_sign_relation (orient : SmoothOrientation4D M)
    (f : Euc 2→M) (y : Euc 2) (hmeet : f y=a q) :
    let T := euc4PrjR_A6 ∘ inv ∘ a
    let β := fun v : Euc 2 => E (x+euc4IncR_A6 v)
    manifoldTransverseSign4D orient f a y q =
      (if 0<LinearMap.det (fderiv ℝ T q).toLinearMap then (1:ℤ) else -1) *
        manifoldTransverseSign4D orient f β y 0
```

## step3Guide_horizontal_det
File: `BKKPR20_Step3_GuideSheetTransverse5D.lean`

```lean
theorem step3Guide_horizontal_det (H : Euc4→Euc4)
    (hH : DifferentiableAt ℝ H (0:Euc4)) (x : Euc4) :
    LinearMap.det (transverseDiffMap (rfl : 2+2=4) (H ∘ euc4IncL_A6)
      (fun v : Euc 2=>x+euc4IncR_A6 v) 0 0).toLinearMap =
      LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6)).toLinearMap
```

## step3Guide_horizontal_sign
File: `BKKPR20_Step3_GuideSheetTransverse5D.lean`

```lean
theorem step3Guide_horizontal_sign
    (F : Euc4→M) (H : Euc4→Euc4) (hH : ContDiffAt ℝ ∞ H 0)
    (hF : F=ᶠ[𝓝 (0:Euc4)] E ∘ H)
    (x : Euc4) (hx : x∈U) (hH0 : H 0=x) :
    let P := euc4PrjL_A6.comp ((fderiv ℝ H 0).comp euc4IncL_A6)
    manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) (fun v : Euc 2=>E (x+euc4IncR_A6 v)) 0 0 =
      orient.chartSign e (E x) * (if 0<LinearMap.det P.toLinearMap then (1:ℤ)
        else if LinearMap.det P.toLinearMap<0 then -1 else 0)
```

## step3Guide_horizontal_sameSign
File: `BKKPR20_Step3_GuideSheetTransverse5D.lean`

```lean
theorem step3Guide_horizontal_sameSign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {U : Set Euc4} (hU : IsOpen U)
    (E : Euc4→M) (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E U)
    (hEbij : ∀ z∈U,Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) (hEi : Set.InjOn E U)
    (haxis : step3GuideAxis⊆U)
    (F₀ F₁ : Euc4→M) (H₀ H₁ : Euc4→Euc4)
    (hH₀ : ContDiffAt ℝ ∞ H₀ 0) (hH₁ : ContDiffAt ℝ ∞ H₁ 0)
    (hF₀ : F₀=ᶠ[𝓝 (0:Euc4)] E ∘ H₀) (hF₁ : F₁=ᶠ[𝓝 (0:Euc4)] E ∘ H₁)
    (hH₀0 : H₀ 0=step3GuideAxisParam (-1)) (hH₁0 : H₁ 0=step3GuideAxisParam 1)
    (hs0 : manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
      (fun v:Euc 2=>E (step3GuideAxisParam (-1)+euc4IncR_A6 v)) 0 0 ≠ 0)
    (hs : manifoldTransverseSign4D orient (F₀ ∘ euc4IncL_A6)
      (fun v:Euc 2=>E (step3GuideAxisParam (-1)+euc4IncR_A6 v)) 0 0 =
      manifoldTransverseSign4D orient (F₁ ∘ euc4IncL_A6)
      (fun v:Euc 2=>E (step3GuideAxisParam 1+euc4IncR_A6 v)) 0 0) :
    0 < LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H₀ 0).comp euc4IncL_A6)).toLinearMap *
        LinearMap.det (euc4PrjL_A6.comp ((fderiv ℝ H₁ 0).comp euc4IncL_A6)).toLinearMap
```

## step3ActualSheetMap_range
File: `BKKPR20_Step3_GuideSheetSigns5D.lean`

```lean
lemma step3ActualSheetMap_range : Set.range (step3ActualSheetMap g n φ) ⊆ Set.range g.core
```

## step3ActualSheetMap_regular
File: `BKKPR20_Step3_GuideSheetSigns5D.lean`

```lean
lemma step3ActualSheetMap_regular
    (hg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm) :
    ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ (step3ActualSheetMap g n φ) ∧
      ∀ u,Function.Injective (fderiv ℝ (chartAt Euc4 (step3ActualSheetMap g n φ u) ∘ step3ActualSheetMap g n φ) u)
```

## step3ActualSheetMap_sign_factor
File: `BKKPR20_Step3_GuideSheetSigns5D.lean`

```lean
theorem step3ActualSheetMap_sign_factor
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ.symm) :
    ∃ ε : ℤ,(ε=1 ∨ ε = -1) ∧
      ∀ (orient : SmoothOrientation4D M) (f : Euc 2→M) (y u : Euc 2),
        f y=g.core (step3ActualSheetParam n φ u) →
        manifoldTransverseSign4D orient f (step3ActualSheetMap g n φ) y u =
          ε * manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g (step3ActualSheetParam n φ u))
            y (sphereLocalCoord4D (step3ActualSheetParam n φ u))
```

## step3GuideSheet_sign_factor_constant
File: `BKKPR20_Step3_GuideSheetSigns5D.lean`

```lean
theorem step3GuideSheet_sign_factor_constant :
    ∃ ε : ℤ, (ε=1 ∨ ε = -1) ∧
      ∀ (s : ℝ), s∈Set.Icc (-1:ℝ) 1 → ∀ (f : Euc 2→M) (y : Euc 2),
        let u : Euc 2 := WithLp.toLp 2 ![s,(0:ℝ)]
        let w := step3ActualSheetParam n φ u
        f y=g.core w →
        manifoldTransverseSign4D orient f (fun v : Euc 2=>E (step3GuideAxisParam s+euc4IncR_A6 v)) y 0 =
          ε * manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D g w) y (sphereLocalCoord4D w)
```

## step3GuideArc_endpoint_signs
File: `BKKPR20_Step3_GuideSheetSigns5D.lean`

```lean
theorem step3GuideArc_endpoint_signs
    {ρ : ℝ} (hρ : 0<ρ) (E : Euc4→M) (inv : M→Euc4)
    (hE : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E)
    (hV : IsOpen (E '' Metric.thickening ρ step3GuideAxis))
    (hInv : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ inv (E '' Metric.thickening ρ step3GuideAxis))
    (hEi : ∀ z∈Metric.thickening ρ step3GuideAxis,inv (E z)=z)
    (hiE : ∀ y∈E '' Metric.thickening ρ step3GuideAxis,E (inv y)=y)
    (hiU : ∀ y∈E '' Metric.thickening ρ step3GuideAxis,inv y∈Metric.thickening ρ step3GuideAxis)
    (hSheet : ∀ z∈Metric.thickening ρ step3GuideAxis,E z∈Set.range (S.sph (pair k)).core ↔ z 0=0 ∧ z 1=0)
    (haxis : ∀ s : ℝ,E (step3GuideAxisParam s)=step3GuideArcPt S X k s) :
    ∃ ε : ℤ,(ε=1 ∨ ε= -1) ∧ ∀ (b : Bool) (f : Euc 2→M) (y : Euc 2),
      f y=(S.sph (pair k)).core (x k b) →
      manifoldTransverseSign4D orient f (fun v : Euc 2 => E (step3GuideAxisParam (if b then 1 else -1)+euc4IncR_A6 v)) y 0 =
        ε * manifoldTransverseSign4D orient f (annularSphereLocalCoreMap4D (S.sph (pair k)) (x k b)) y (sphereLocalCoord4D (x k b))
```

## exists_step3NeckGuideTubes_oriented
File: `BKKPR20_Step3_NeckGuideOrientedFamily5D.lean`

```lean
theorem exists_step3NeckGuideTubes_oriented
    (hfin : ∀ i, {k : χ | pair k=i}.Finite)
    (hinj : Function.Injective (fun a : (χ×Bool)×Bool => (pair a.1.1,x a.1 a.2)))
    (hx : ∀ q b, x q b∈step3GuideRegion S (pair q.1))
    (hne : ∀ i, (step3GuideRegion S i).Nonempty) (hproper : ∀ i, (step3GuideRegion S i)ᶜ.Nonempty)
    (hLhit : ∀ q : χ×Bool, (L q.1).core (lp q)=(S.sph (pair q.1)).core (x q q.2))
    (hGhit : ∀ q : χ×Bool, (G q).core (gp q)=(S.sph (pair q.1)).core (x q (!q.2)))
    (hLonly : ∀ (k : χ) (w : SphereS2) (i : ι), (L k).core w∈Set.range (S.sph i).core →
      i=pair k ∧ ∃ b : Bool, w=lp (k,b))
    (hGonly : ∀ (q : χ×Bool) (w : SphereS2) (i : ι), (G q).core w∈Set.range (S.sph i).core →
      i=pair q.1 ∧ w=gp q)
    (hLlf : LocallyFinite (fun k => Set.range (L k).core))
    (hGlf : LocallyFinite (fun q => Set.range (G q).core))
    (Disc : Set M) (hDiscClosed : IsClosed Disc) (hDisc : ∀ i, Disjoint Disc (Set.range (S.sph i).core))
    (UL UG : χ×Bool → Set SphereS2) (hUL : ∀ q, IsOpen (UL q)) (hUG : ∀ q, IsOpen (UG q))
    (hULhit : ∀ q, lp q∈UL q) (hUGhit : ∀ q, gp q∈UG q) :
    ∃ (V : χ×Bool → Set M) (ρ : χ×Bool → ℝ) (E : χ×Bool → Euc4 → M) (inv : χ×Bool → M → Euc4) (ε : χ×Bool→ℤ),
      (∀ q, IsCompact (closure (V q))) ∧ Pairwise (Disjoint on fun q => closure (V q)) ∧
      LocallyFinite (fun q => closure (V q)) ∧
      (∀ q, Disjoint (closure (V q)) (step3NeckGuideObstacle S pair L G Disc UL UG q)) ∧
      ∀ q, 0<ρ q ∧ ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (E q) ∧
        Set.InjOn (E q) (Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (E q z) ∘ E q) z)) ∧
        E q '' Metric.thickening (ρ q) step3GuideAxis ⊆ V q ∧
        IsOpen (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (inv q) (E q '' Metric.thickening (ρ q) step3GuideAxis) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis, inv q (E q z)=z) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, E q (inv q y)=y) ∧
        (∀ y ∈ E q '' Metric.thickening (ρ q) step3GuideAxis, inv q y ∈ Metric.thickening (ρ q) step3GuideAxis) ∧
        E q (step3GuideAxisParam (if q.2 then 1 else -1)) = (L q.1).core (lp q) ∧
        E q (step3GuideAxisParam (if q.2 then -1 else 1)) = (G q).core (gp q) ∧
        (∀ z ∈ Metric.thickening (ρ q) step3GuideAxis,
          E q z ∈ Set.range (S.sph (pair q.1)).core ↔ z 0=0 ∧ z 1=0) ∧
        (ε q=1 ∨ ε q= -1) ∧
        (∀ (d : Bool) (α : Euc 2→M) (y : Euc 2), α y=(S.sph (pair q.1)).core (x q d) →
          manifoldTransverseSign4D orient α
            (fun v:Euc 2=>E q (step3GuideAxisParam (if d then 1 else -1)+euc4IncR_A6 v)) y 0 =
          ε q * manifoldTransverseSign4D orient α (annularSphereLocalCoreMap4D (S.sph (pair q.1)) (x q d)) y (sphereLocalCoord4D (x q d)))
```

## Decision 18 — final compiled in-flight blocks

## step3MapFrameSign_eq_transverse
File: `BKKPR20_Step3_IntrinsicFrameSign5D.lean`

```lean
theorem step3MapFrameSign_eq_transverse
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F) (u v : Euc 2) :
    step3MapFrameSign orient F (euc2ProdToEuc4 (u,v)) =
      manifoldTransverseSign4D orient (fun a => F (euc2ProdToEuc4 (a,v)))
        (fun b => F (euc2ProdToEuc4 (u,b))) u v
```

## step3MapFrameSign_eq_chart
File: `BKKPR20_Step3_IntrinsicFrameSign5D.lean`

```lean
theorem step3MapFrameSign_eq_chart
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F) (z : Euc4)
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M) (hp : F z∈e.source) :
    step3MapFrameSign orient F z = orient.chartSign e (F z) *
      (if 0<LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap then 1
       else if LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap<0 then -1 else 0)
```

## step3MapFrameSign_ne_zero_iff
File: `BKKPR20_Step3_IntrinsicFrameSign5D.lean`

```lean
lemma step3MapFrameSign_ne_zero_iff
    (orient : SmoothOrientation4D M) (F : Euc4→M) (z : Euc4) :
    step3MapFrameSign orient F z ≠ 0 ↔ Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)
```

## step3MapFrameSign_continuousAt
File: `BKKPR20_Step3_IntrinsicFrameSign5D.lean`

```lean
theorem step3MapFrameSign_continuousAt
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F) {z : Euc4}
    (hreg : Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) :
    ContinuousAt (step3MapFrameSign orient F) z
```

## step3AnnularFrameSign_eq_det
File: `BKKPR20_Step3_IntrinsicFrameSign5D.lean`

```lean
lemma step3AnnularFrameSign_eq_det
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (w : SphereS2) (v : ClosedD2)
    (hreg : Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    step3AnnularFrameSign orient G w v = orient.chartSign (chartAt Euc4 (G.framing (w,v))) (G.framing (w,v)) *
      (if 0<step3FrameDet G w v then 1 else -1)
```

## step3AnnularFrameSign_const
File: `BKKPR20_Step3_IntrinsicFrameSign5D.lean`

```lean
theorem step3AnnularFrameSign_const
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hreg : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (w w' : SphereS2) (v v' : ClosedD2) :
    step3AnnularFrameSign orient G w v=step3AnnularFrameSign orient G w' v'
```

## step3_liftedModelArchSigns_annular_omit
File: `BKKPR20_Step3_OrientedCanonicalPrepared5D.lean`

```lean
theorem step3_liftedModelArchSigns_annular_omit
    (orient : SmoothOrientation4D M)
    (E : Euc4→M)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E whitneyModelOuterThickOpen)
    (hbij : ∀ z∈whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E whitneyModelOuterThickOpen)
    (g : AnnularCInfFramedSphere M ∅) (hg_inj : Injective g.core)
    (hg_reg : ∀ (w : SphereS2) (v : ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (w,v)) ∘ annularSphereLocalFramedMap4D g w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (hExact : Set.range g.core ∩ E '' whitneyModelOuterThickOpen =
      E '' {z ∈ whitneyModelOuterThickOpen | z 1=2-2*(z 0)^2 ∧ z 3=0})
    (omitted : SphereS2) (homit : g.core omitted∉E '' whitneyModelOuterThickOpen)
    {m : ℕ} (hm : 1≤m)
    (hR : thinSuperEllipsoidArchHitRadius m (1/4096) < 1+1/4096) :
    let pNeg : Euc 2 := WithLp.toLp 2 ![0,-thinSuperEllipsoidArchHitRadius m (1/4096)]
    let pPos : Euc 2 := WithLp.toLp 2 ![0,thinSuperEllipsoidArchHitRadius m (1/4096)]
    let wNeg := thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num)
    let wPos := thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num)
    let L := thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)
    ∃ qNeg qPos : SphereS2,
      g.core qNeg = E (archSheet4D pNeg) ∧
      g.core qPos = E (archSheet4D pPos) ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) ≠ 0 ∧
      manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qNeg)
        (E ∘ sphereLocalCoreMap4D L wNeg) (sphereLocalCoord4D qNeg) (sphereLocalCoord4D wNeg) =
      -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D g qPos)
        (E ∘ sphereLocalCoreMap4D L wPos) (sphereLocalCoord4D qPos) (sphereLocalCoord4D wPos)
```

## canonical_preparedNeckInput_of_discs_oriented
File: `BKKPR20_Step3_OrientedCanonicalPrepared5D.lean`

```lean
theorem canonical_preparedNeckInput_of_discs_oriented
    (I : Step3PreparedNeckInput5D orient C S_big)
    (hφ_small_det : ∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ l '' whitneyModelOuterThickOpen))
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (ha_inj : ∀ i,Injective (att i).core)
    (ha_reg : ∀ (i:ι₂) (w:SphereS2) (v:ClosedD2),Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((att i).framing (w,v)) ∘ annularSphereLocalFramedMap4D (att i) w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (omitted : ι₂→SphereS2)
    (homit : ∀ k,(att (pairY k)).core (omitted (pairY k))∉C.φ k '' whitneyModelOuterThickOpen) :
    ∃ I' : Step3PreparedNeckInput5D orient C S_big,
      I'.discCInf=I.discCInf ∧
      (∀ k (w : SphereS2) (v : ClosedD2), (I'.L k).framing (w,v) ∈ C.K_W →
        (I'.L k).framing (w,v) ∈ Set.range (att (pairY k)).core) ∧
      (∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2), w₀.1 2=0 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (I'.discCInf k).core u = (I'.L k).core w ↔ u=u₀ ∧ w=w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (I'.discCInf k))
          (annularSphereLocalCoreMap4D (I'.L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) ∧
      ∃ (a b : SphereS2) (R : ℝ),
        1 < R ∧ R < 1+1/4096 ∧ a.1 0=0 ∧ b.1 0=0 ∧ a.1 1=b.1 1 ∧ a.1 2= -b.1 2 ∧ 0<a.1 2 ∧
        (∀ k, (I'.L k).core a = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),-R]))) ∧
        (∀ k, (I'.L k).core b = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),R]))) ∧
        (∀ k (w : SphereS2), (I'.L k).core w ∈ Set.range (att (pairY k)).core ↔ w=a ∨ w=b) ∧
        ∀ k, ∃ qN qS : SphereS2,
          (att (pairY k)).core qN=(I'.L k).core a ∧
          (att (pairY k)).core qS=(I'.L k).core b ∧
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN)
            (annularSphereLocalCoreMap4D (I'.L k) a) (sphereLocalCoord4D qN) (sphereLocalCoord4D a) ≠ 0 ∧
          manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qN)
            (annularSphereLocalCoreMap4D (I'.L k) a) (sphereLocalCoord4D qN) (sphereLocalCoord4D a) =
          -manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (att (pairY k)) qS)
            (annularSphereLocalCoreMap4D (I'.L k) b) (sphereLocalCoord4D qS) (sphereLocalCoord4D b)
```

## det_reflectV0Euc2CLE
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma det_reflectV0Euc2CLE : LinearMap.det reflectV0Euc2CLE.toLinearEquiv.toLinearMap = -1
```

## det_reflectV1Euc2CLE
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma det_reflectV1Euc2CLE : LinearMap.det reflectV1Euc2CLE.toLinearEquiv.toLinearMap = -1
```

## det_reflectV1_trans_reflectV0
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma det_reflectV1_trans_reflectV0 :
    LinearMap.det (reflectV1Euc2CLE.trans reflectV0Euc2CLE).toLinearEquiv.toLinearMap=1
```

## neckSouthStereoInv_eq_transition
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma neckSouthStereoInv_eq_transition :
    neckSouthStereoInv=sphereLocalParam4D southPoleS2 ∘ neckSouthStereoTransition
```

## neckSouthStereoTransition_zero
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma neckSouthStereoTransition_zero : neckSouthStereoTransition 0=sphereLocalCoord4D southPoleS2
```

## det_neckSouthStereoTransition
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma det_neckSouthStereoTransition :
    LinearMap.det (fderiv ℝ neckSouthStereoTransition 0).toLinearMap= -1/4
```

## neckGnomonicStereoScale_contDiff
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma neckGnomonicStereoScale_contDiff : ContDiff ℝ ∞ neckGnomonicStereoScale
```

## neckGnomonicToStereoN_formula
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma neckGnomonicToStereoN_formula (u : Euc 2) :
    gnomonicToStereoN northPoleS2 u = neckGnomonicStereoScale u • u
```

## neckGnomonicToStereoS_formula
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma neckGnomonicToStereoS_formula (u : Euc 2) :
    gnomonicToStereoS southPoleS2 u = neckGnomonicStereoScale u • reflectV1Euc2CLE u
```

## fderiv_neckGnomonicToStereoN_zero
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma fderiv_neckGnomonicToStereoN_zero :
    fderiv ℝ (gnomonicToStereoN northPoleS2) 0=(1/2:ℝ) • ContinuousLinearMap.id ℝ (Euc 2)
```

## fderiv_neckGnomonicToStereoS_zero
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma fderiv_neckGnomonicToStereoS_zero :
    fderiv ℝ (gnomonicToStereoS southPoleS2) 0=neckSouthStereoTransition
```

## det_neckGnomonicToStereoN_zero
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma det_neckGnomonicToStereoN_zero :
    LinearMap.det (fderiv ℝ (gnomonicToStereoN northPoleS2) 0).toLinearMap=1/4
```

## det_neckGnomonicToStereoS_zero
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
lemma det_neckGnomonicToStereoS_zero :
    LinearMap.det (fderiv ℝ (gnomonicToStereoS southPoleS2) 0).toLinearMap= -1/4
```

## step3_capFrameCoord_det
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
theorem step3_capFrameCoord_det
    (A B : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det (euc4ToEuc2ProdCLE_A6.symm.toContinuousLinearMap.comp
      ((A.comp euc4PrjL_A6).prod (B.comp euc4PrjR_A6))).toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap
```

## step3_capFrameMap_det_transport
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
theorem step3_capFrameMap_det_transport
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2)
    (B : Euc 2 ≃L[ℝ] Euc 2) (cap : Euc 2→Euc 3)
    (τ : Euc 2→Euc 2) (hτ0 : τ 0=sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0)
    (hτ : cap=ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D θ ∘ τ) :
    let F := step3CapFrameMap g cap v.1 B;
    LinearMap.det (fderiv ℝ (chartAt Euc4 (F 0) ∘ F) 0).toLinearMap =
      LinearMap.det (fderiv ℝ (chartAt Euc4 (g.framing (θ,v)) ∘ annularSphereLocalFramedMap4D g θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ,v.1))).toLinearMap *
      (LinearMap.det (fderiv ℝ τ 0).toLinearMap * LinearMap.det B.toLinearEquiv.toLinearMap)
```

## step3_capFrameMap_transverseSign_transport
File: `BKKPR20_Step3_SmoothNeckCapCoordinateSigns5D.lean`

```lean
theorem step3_capFrameMap_transverseSign_transport
    (orient : SmoothOrientation4D M)
    (g : AnnularCInfFramedSphere M K) (θ : SphereS2) (v : ClosedD2)
    (B : Euc 2 ≃L[ℝ] Euc 2) (cap : Euc 2→Euc 3)
    (τ : Euc 2→Euc 2) (hτ0 : τ 0=sphereLocalCoord4D θ)
    (hτcd : DifferentiableAt ℝ τ 0)
    (hτdet : LinearMap.det (fderiv ℝ τ 0).toLinearMap≠0)
    (hτ : cap=ᶠ[𝓝 (0:Euc 2)] sphereLocalParam4D θ ∘ τ)
    (β : Euc 2→M) (y : Euc 2) :
    let F := step3CapFrameMap g cap v.1 B;
    let A := fun u : Euc 2 => g.extMap (sphereLocalParam4D θ u,v.1);
    manifoldTransverseSign4D orient (F ∘ euc4IncL_A6) β 0 y =
      (if 0<LinearMap.det (fderiv ℝ τ 0).toLinearMap then 1 else -1) *
      manifoldTransverseSign4D orient A β (sphereLocalCoord4D θ) y
```

## exists_neckSouthStereo_patch
File: `BKKPR20_Step3_SmoothNeckEndpointPatches5D.lean`

```lean
theorem exists_neckSouthStereo_patch {a : ℝ} (ha : 0<a) :
    ∃ η>0, η≤1/4 ∧ ∀ w : SphereS2, w.1 2< -1+η →
      ‖neckSouthStereo w.1‖<a ∧ neckSouthStereoInv (neckSouthStereo w.1)=w.1
```

## exists_neckGnomonic_patch
File: `BKKPR20_Step3_SmoothNeckEndpointPatches5D.lean`

```lean
theorem exists_neckGnomonic_patch {a : ℝ} (ha : 0<a) :
    ∃ η>0, η≤1/4 ∧
      (∀ w : SphereS2, 1-η<w.1 2 →
        ‖neckPolarGnomonic w.1‖<a ∧ neckGnomonicInv 1 (neckPolarGnomonic w.1)=w.1) ∧
      (∀ w : SphereS2, w.1 2< -1+η →
        ‖neckPolarGnomonic w.1‖<a ∧ neckGnomonicInv (-1) (neckPolarGnomonic w.1)=w.1)
```

## exists_smoothNeckData_from_guides
File: `BKKPR20_Step3_SmoothNeckDataFromGuides5D.lean`

```lean
theorem exists_smoothNeckData_from_guides
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (G₀ L₀ : AnnularCInfFramedSphere M K)
    (v₁ v₂ : Euc 2) (D₁ D₂ : NeckBlendData_A6)
    (E₁ E₂ : Euc4→M) {U₁ U₂ : Set Euc4}
    (hE₁ : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E₁)
    (hE₂ : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E₂)
    (hEi₁ : Set.InjOn E₁ U₁) (hEi₂ : Set.InjOn E₂ U₂)
    (hEb₁ : ∀ z∈U₁, Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ z) ∘ E₁) z))
    (hEb₂ : ∀ z∈U₂, Function.Bijective (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E₂) z))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0<ρ₁) (hρ₂ : 0<ρ₂)
    (hbox₁ : step3GuideBox ρ₁ ⊆ U₁) (hbox₂ : step3GuideBox ρ₂ ⊆ U₂)
    (hK₁ : ∀ z∈step3GuideBox ρ₁, (euc4ToEuc2Prod z).1≠0 → E₁ z∉K)
    (hK₂ : ∀ z∈step3GuideBox ρ₂, (euc4ToEuc2Prod z).1≠0 → E₂ z∉K)
    (hcap₁₀ : ∀ δ u, D₁.cap₀ δ u=δ•blendCapMap 0 u)
    (hcap₁₁ : ∀ δ u, D₁.cap₁ δ u=δ•blendCapMap 1 u)
    (hcap₂₀ : ∀ δ u, D₂.cap₀ δ u=δ•blendCapMap 1 u)
    (hcap₂₁ : ∀ δ u, D₂.cap₁ δ u=δ•blendCapMap 0 u)
    (hF₁₀ : ∀ z∈Metric.ball (0:Euc4) D₁.r_H,
      E₁ (D₁.H₀ z)=step3CapFrameMap G₀ neckSouthStereoInv v₁ (ContinuousLinearEquiv.refl ℝ (Euc 2)) z)
    (hF₁₁ : ∀ z∈Metric.ball (0:Euc4) D₁.r_H,
      E₁ (D₁.H₁ z)=step3CapFrameMap L₀ (neckGnomonicInv 1) 0 reflectV1Euc2CLE z)
    (hF₂₀ : ∀ z∈Metric.ball (0:Euc4) D₂.r_H,
      E₂ (D₂.H₀ z)=step3CapFrameMap L₀ (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2)) z)
    (hF₂₁ : ∀ z∈Metric.ball (0:Euc4) D₂.r_H,
      E₂ (D₂.H₁ z)=step3CapFrameMap G₀ neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE) z) :
    ∃ δ₀>0, ∃ ε₀>0, ε₀≤1/16 ∧
      ∀ δ, 0<δ → δ≤δ₀ → ∀ ε, 0<ε → ε≤ε₀ →
      ∀ (Φ Ψ : SmoothS2Diffeo),
        (∀ w, Φ.toFun w=mobiusBoostZ (mobiusSouthParam δ) w) →
        (∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w) →
      ∀ (hb₀ : ‖(0:Euc 2)‖+δ*ε≤1) (hb₁ : ‖v₁‖+δ*ε≤1) (hb₂ : ‖v₂‖+δ*ε≤1),
      ∀ (hr : 0<δ*ε),
      let L := (L₀.reparamS2 Ψ).shiftFrame 0 (δ*ε) hr hb₀
      let G := G₀.reparamS2 Φ
      ∃ N : SmoothDoubleTubeNeckData L G v₁ v₂ (δ*ε) hr hb₁ hb₂,
        N.ε₁=ε ∧ N.ε₂=ε ∧ N.ψ₁=E₁∘D₁.Φ_final δ ∧ N.ψ₂=E₂∘D₂.Φ_final δ ∧
        Set.InjOn N.ψ₁ D₁.B_cyl ∧ Set.InjOn N.ψ₂ D₂.B_cyl ∧
        (∀ z∈D₁.B_cyl, D₁.Φ_final δ z∈step3GuideBox ρ₁) ∧
        (∀ z∈D₂.B_cyl, D₂.Φ_final δ z∈step3GuideBox ρ₂)
```
