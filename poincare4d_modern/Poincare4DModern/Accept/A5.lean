import Poincare4DModern.Outer.BKKPR20_Step2_A5_ControlledSimultaneousShrink5D

theorem Poincare4DModern.Accept.a5_closed
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Poincare4DModern.Core.Euc4 P]
    [IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) ((⊤ : ℕ∞) : WithTop ℕ∞) P]
    {U : Set P} {hU : IsOpen U} {D : Poincare4DModern.Outer.CappedProperEndData U}
    {eU : U ≃ₜ Poincare4DModern.Core.Euc4}
    {δ : Poincare4DModern.Core.ControlRadius}
    (Wctrl : Poincare4DModern.Outer.ProperControlMapWitness
      (Poincare4DModern.Outer.singleEndProperHCobordismOfCapped hU D eU) δ)
    {M_mid M₁ : Type} [MetricSpace M_mid] [ChartedSpace Poincare4DModern.Core.Euc4 M_mid]
    [IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) ((⊤ : ℕ∞) : WithTop ℕ∞) M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Poincare4DModern.Core.Euc4 M₁]
    {c₂ c₃ : ℕ → ℕ}
    (R : Poincare4DModern.Outer.Regular23HandleCobordism5D
      (Poincare4DModern.Outer.CappedCylinder U) P M_mid M₁
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Poincare4DModern.Outer.Regular23SlabControl5D Wctrl R)
    (orient : Poincare4DModern.Core.SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → Poincare4DModern.Outer.AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → Poincare4DModern.Outer.AnnularCInfFramedSphere M_mid ∅)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ) (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2)
    (hloTube_eq : ∀ (i : Σ n : ℕ, Fin (c₂ n))
      (u : Metric.closedBall (0 : Poincare4DModern.DiffTop.Euc 2) 2)
      (θ : Poincare4DModern.Core.SphereS2),
      R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (hhiTube_eq : ∀ (j : Σ n : ℕ, Fin (c₃ n))
      (θ : Poincare4DModern.Core.SphereS2)
      (v : Metric.closedBall (0 : Poincare4DModern.DiffTop.Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, ⟨cT j • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
        have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
        nlinarith only [hv, hcT_pos j, hcT_le j]⟩))
    (hfin : ∀ i j, {q : Poincare4DModern.Core.SphereS2 × Poincare4DModern.Core.SphereS2 |
      (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : Poincare4DModern.Core.SphereS2 × Poincare4DModern.Core.SphereS2),
      (belt i).core q.1 = (att j).core q.2 →
      Poincare4DModern.Core.manifoldTransverseSign4D orient
        (Poincare4DModern.Outer.annularSphereLocalCoreMap4D (belt i) q.1)
        (Poincare4DModern.Outer.annularSphereLocalCoreMap4D (att j) q.2)
        (Poincare4DModern.Core.sphereLocalCoord4D q.1)
        (Poincare4DModern.Core.sphereLocalCoord4D q.2) ≠ 0) :
    ∃ (R_final : Poincare4DModern.Outer.Regular23HandleCobordism5D
        (Poincare4DModern.Outer.CappedCylinder U) P M_mid M₁
        (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl_final : Poincare4DModern.Outer.Regular23SlabControl5D Wctrl R_final)
      (ctrl_final_refl : Poincare4DModern.Outer.Regular23SlabControl5D Wctrl
        (Poincare4DModern.Outer.reindexRegular23Cobordism5D R_final (Equiv.refl _) (Equiv.refl _)))
      (belt_final : (Σ n : ℕ, Fin (c₂ n)) → Poincare4DModern.Outer.AnnularCInfFramedSphere M_mid ∅)
      (att_final : (Σ n : ℕ, Fin (c₃ n)) → Poincare4DModern.Outer.AnnularCInfFramedSphere M_mid ∅),
      R_final.C = R.C ∧
      ctrl_final_refl = Poincare4DModern.Outer.regular23SlabControl_reindex_refl ctrl_final ∧
      (∀ x : P,
        (R_final.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 =
          Poincare4DModern.Outer.cappedBottom U x) ∧
      (∀ x : P,
        (R_final.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 =
          (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1) ∧
      (∀ i, (belt_final i).core = (belt i).core) ∧
      (∀ j, (att_final j).core = (att j).core) ∧
      (∀ i θ, Poincare4DModern.Outer.annularLocalCoreMap4D (belt_final i) θ =
        Poincare4DModern.Outer.annularLocalCoreMap4D (belt i) θ) ∧
      (∀ j θ, Poincare4DModern.Outer.annularLocalCoreMap4D (att_final j) θ =
        Poincare4DModern.Outer.annularLocalCoreMap4D (att j) θ) ∧
      (∀ i (u : Metric.closedBall (0 : Poincare4DModern.DiffTop.Euc 2) 2)
        (θ : Poincare4DModern.Core.SphereS2),
        R_final.loTube i (u, θ) =
          (belt_final i).framing (θ, Poincare4DModern.Outer.step2HalfDisk u)) ∧
      (∀ j (θ : Poincare4DModern.Core.SphereS2)
        (v : Metric.closedBall (0 : Poincare4DModern.DiffTop.Euc 2) 2),
        R_final.hiTube j (θ, v) =
          (att_final j).framing (θ, Poincare4DModern.Outer.step2HalfDisk v)) ∧
      (∀ i, Function.Injective (belt_final i).framing) ∧
      (∀ j, Function.Injective (att_final j).framing) ∧
      LocallyFinite (fun i => Set.range (belt_final i).framing) ∧
      LocallyFinite (fun j => Set.range (att_final j).framing) ∧
      Pairwise (Function.onFun Disjoint fun i => Set.range (belt_final i).framing) ∧
      Pairwise (Function.onFun Disjoint fun j => Set.range (att_final j).framing) ∧
      (∀ i, Set.range (R_final.loTube i) ⊆ Set.range (R.loTube i)) ∧
      (∀ j, Set.range (R_final.hiTube j) ⊆ Set.range (R.hiTube j)) ∧
      (∀ i (θ : Poincare4DModern.Core.SphereS2) (v : Poincare4DModern.Core.ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4 ((belt_final i).framing (θ, v)) ∘
            Poincare4DModern.Outer.annularSphereLocalFramedMap4D (belt_final i) θ)
            (Poincare4DModern.Core.euc2ProdToEuc4
              (Poincare4DModern.Core.sphereLocalCoord4D θ, v.1)))) ∧
      (∀ j (θ : Poincare4DModern.Core.SphereS2) (v : Poincare4DModern.Core.ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Poincare4DModern.Core.Euc4 ((att_final j).framing (θ, v)) ∘
            Poincare4DModern.Outer.annularSphereLocalFramedMap4D (att_final j) θ)
            (Poincare4DModern.Core.euc2ProdToEuc4
              (Poincare4DModern.Core.sphereLocalCoord4D θ, v.1)))) ∧
      ∃ (hfin_final : ∀ i j,
          {q : Poincare4DModern.Core.SphereS2 × Poincare4DModern.Core.SphereS2 |
            (belt_final i).core q.1 = (att_final j).core q.2}.Finite),
        (∀ i j (q : Poincare4DModern.Core.SphereS2 × Poincare4DModern.Core.SphereS2),
          (belt_final i).core q.1 = (att_final j).core q.2 →
          Poincare4DModern.Core.manifoldTransverseSign4D orient
            (Poincare4DModern.Outer.annularSphereLocalCoreMap4D (belt_final i) q.1)
            (Poincare4DModern.Outer.annularSphereLocalCoreMap4D (att_final j) q.2)
            (Poincare4DModern.Core.sphereLocalCoord4D q.1)
            (Poincare4DModern.Core.sphereLocalCoord4D q.2) ≠ 0) ∧
        (∀ i j, Poincare4DModern.Outer.annularAlgInter orient
            (belt_final i) (att_final j) (hfin_final i j) =
          Poincare4DModern.Outer.annularAlgInter orient (belt i) (att j) (hfin i j)) :=
  Poincare4DModern.Outer.exists_controlled_simultaneous_shrink_R_final_A5
    Wctrl R ctrl orient belt att hbelt_reg hatt_reg cS hcS_pos hcS_le cT hcT_pos hcT_le
    hloTube_eq hhiTube_eq hfin htrans

#print axioms Poincare4DModern.Accept.a5_closed
