import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FinalRegularization5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Remove final all-normal-parameter regularity and exact half-radius
normalization from the geometric block-operation residual by a proved
slab-controlled shrinking construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

def Step2RealizeControlledRegularCoreProduct5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (Wctrl : ProperControlMapWitness
      (singleEndProperHCobordismOfCapped hU D eU) δ)
    (hδ_small : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (Wctrl.r (cappedBottom U (L₀ (t, x)))) (Wctrl.r (cappedBottom U x)) <
        δ (Wctrl.r (cappedBottom U (L₀ (t, x)))))
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    {c₂ c₃ : ℕ → ℕ}
    (R₀ R_trans R_small : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R_trans)
    (C_path : ℝ) (hC_path : 0 ≤ C_path)
    (hPaths : HasControlledPaths (regular23UpperMiddleRadius (Wctrl := Wctrl) R₀) C_path)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hC_trans : R_trans.C = R₀.C)
    (hC_small : R_small.C = R₀.C)
    (hlo_trans : R_trans.lo = hC_trans ▸ R₀.lo)
    (hlo_small : R_small.lo = hC_small ▸ R₀.lo)
    (hloTube_trans : R_trans.loTube = R₀.loTube)
    (hloTube_small : R_small.loTube = R₀.loTube)
    (hcol_trans : ∀ (m₁ : (⟨U, hU⟩ : TopologicalSpace.Opens P)) (s : unitInterval),
      (R_trans.hi.collarHiHomeo.symm (m₁, s)).1.1 =
        (R₀.hi.collarHiHomeo.symm (m₁, s)).1.1)
    (hH3_trans : ∀ (j : Σ n : ℕ, Fin (c₃ n)) (q : ModelH3),
      ∃ q₀ : ModelH3, ((R_trans.hi.h3Chart j).symm q).1.1 =
        ((R₀.hi.h3Chart j).symm q₀).1.1)
    (hhiTube_range_small : ∀ j, Set.range (R_small.hiTube j) ⊆ Set.range (R₀.hiTube j))
    (hlo : ∀ i (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R_small.loTube i (u, θ) = (belt i).framing (θ, step2HalfDisk u))
    (hhi : ∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R_small.hiTube j (θ, v) = (att j).framing (θ, step2HalfDisk v))
    (hhi_core : ∀ j (θ : SphereS2),
      R_trans.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) = (att j).core θ)
    (hbelt_inj : ∀ i, Function.Injective (belt i).framing)
    (hatt_inj : ∀ j, Function.Injective (att j).framing)
    (hbelt_reg : ∀ i, (belt i).IsRegular)
    (hatt_reg : ∀ j, (att j).IsRegular)
    (hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite)
    (htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt i) q.1)
        (annularSphereLocalCoreMap4D (att j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (D_bin : ℕ) (hD_pos : 0 < D_bin)
    (S_mat : SpreadOneIso (rebinRank D_bin c₂) (rebinRank D_bin c₃))
    (U₃ : BlockElementaryG (rebinRank D_bin c₃))
    (V₂ : BlockElementaryF (rebinRank D_bin c₂))
    (hmat : ∀ x y, pairingMatrixEntry S_mat.equiv.toLinearMap x y =
      annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos c₂ x))
        (att (rebinSigmaEquiv D_bin hD_pos c₃ y))
        (hfin _ _))
    (perm₂₃ : (Σ n : ℕ, Fin (rebinRank D_bin c₂ n)) ≃
      (Σ n : ℕ, Fin (rebinRank D_bin c₃ n)))
    (hspread : ∀ (n : ℕ) (i : Fin (rebinRank D_bin c₂ n)),
      |((perm₂₃ ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp
          (S_mat.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y =
        if perm₂₃ x = y then 1 else 0),
    ∃ (R_final : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
      (ctrl_final : Regular23SlabControl5D Wctrl R_final)
      (belt_final : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
      (att_final : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
      (cS : (Σ n : ℕ, Fin (c₂ n)) → ℝ)
      (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
      (cT : (Σ n : ℕ, Fin (c₃ n)) → ℝ)
      (hcT_pos : ∀ j, 0 < cT j) (hcT_le : ∀ j, cT j ≤ 1 / 2),
      (∀ (i : Σ n : ℕ, Fin (c₂ n)) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
        R_final.loTube i (u, θ) = (belt_final i).framing (θ, ⟨cS i • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
          have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
          nlinarith only [hu, hcS_pos i, hcS_le i]⟩)) ∧
      (∀ (j : Σ n : ℕ, Fin (c₃ n)) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
        R_final.hiTube j (θ, v) = (att_final j).framing (θ, ⟨cT j • v.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
          have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
          nlinarith only [hv, hcT_pos j, hcT_le j]⟩)) ∧
      (∀ i, (belt_final i).IsRegular) ∧
      (∀ j, (att_final j).IsRegular) ∧
      ∃ (hfin_final : ∀ i j, {q : SphereS2 × SphereS2 |
          (belt_final i).core q.1 = (att_final j).core q.2}.Finite),
        (∀ i j (q : SphereS2 × SphereS2),
          (belt_final i).core q.1 = (att_final j).core q.2 →
          manifoldTransverseSign4D orient
            (annularSphereLocalCoreMap4D (belt_final i) q.1)
            (annularSphereLocalCoreMap4D (att_final j) q.2)
            (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0) ∧
        ∀ x y, annularAlgInter orient
          (belt_final (rebinSigmaEquiv D_bin hD_pos c₂ x))
          (att_final (rebinSigmaEquiv D_bin hD_pos c₃ y))
          (hfin_final _ _) =
          pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp
              (S_mat.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y


/-- Realizing the block product with regular core tubes suffices: one final
controlled simultaneous shrink gives all-normal-parameter regularity
without changing any geometric matrix entry. -/
theorem step2BlockProductV2_of_regularCoreProduct
    (hGeom : Step2RealizeControlledRegularCoreProduct5D) :
    Step2RealizeControlledBlockProductV2_5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ Wctrl hδ L₀ hL₀ M_mid _ _ _ c₂ c₃
    R₀ R_trans R_small ctrl C_path hC_path hPaths orient belt att
    hCt hCs hlot hlos hTube_t hTube_s hcol_t hH3_t hTube_range_s
    hlo_small hhi_small hhi_core hS_inj hT_inj hS_reg hT_reg hfin htrans
    D_bin hD_pos S_mat U₃ V₂ hmat perm hspread hdelta
  obtain ⟨R, ctrlR, beltR, attR, cS, hcS_pos, hcS_le, cT, hcT_pos, hcT_le,
    hlo, hhi, hSreg, hTreg,
    hfinR, htrR, hprodR⟩ :=
    hGeom Wctrl hδ L₀ hL₀ R₀ R_trans R_small ctrl C_path hC_path hPaths orient belt att
      hCt hCs hlot hlos hTube_t hTube_s hcol_t hH3_t hTube_range_s
      hlo_small hhi_small hhi_core hS_inj hT_inj hS_reg hT_reg hfin htrans
      D_bin hD_pos S_mat U₃ V₂ hmat perm hspread hdelta
  obtain ⟨R', ctrl', belt', att', _, _, hSc, hTc, hSm, hTm, hLo', hHi', hSall, hTall⟩ :=
    exists_controlled_shrunk_allV_bij_regular23_5d R ctrlR
      beltR attR hSreg hTreg cS hcS_pos hcS_le cT hcT_pos hcT_le hlo hhi
  have hfin' : ∀ i j, {q : SphereS2 × SphereS2 |
      (belt' i).core q.1 = (att' j).core q.2}.Finite := fun i j => by
    simpa only [hSc i, hTc j] using hfinR i j
  have htr' : ∀ i j (q : SphereS2 × SphereS2),
      (belt' i).core q.1 = (att' j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt' i) q.1)
        (annularSphereLocalCoreMap4D (att' j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro i j q hq
    have hqR : (beltR i).core q.1 = (attR j).core q.2 := by
      simpa only [hSc i, hTc j] using hq
    have ht := htrR i j q hqR
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt' i) q.1)
      (annularLocalCoreMap4D (att' j) q.2) (sphereLocalCoord4D q.1)
      (sphereLocalCoord4D q.2) ≠ 0
    rw [hSm i, hTm j]
    exact ht
  refine ⟨R', ctrl', belt', att', hLo', hHi', hSall, hTall, hfin', htr', ?_⟩
  intro x y
  let i := rebinSigmaEquiv D_bin hD_pos c₂ x
  let j := rebinSigmaEquiv D_bin hD_pos c₃ y
  have hh := step2AnnularAlgInter_congr_core orient (beltR i) (attR j) (belt' i) (att' j)
      (hSc i) (hTc j) (hSm i) (hTm j) (hfinR i j) (hfin' i j)
  exact hh.trans (hprodR x y)

theorem step2_v2_of_regularCoreProduct
    (hGeom : Step2RealizeControlledRegularCoreProduct5D) :
    BKKPR20Step2Obligation5D_v2 :=
  step2_v2_of_controlledBlockProduct5D (step2BlockProductV2_of_regularCoreProduct hGeom)

#print axioms step2BlockProductV2_of_regularCoreProduct
#print axioms step2_v2_of_regularCoreProduct

end Poincare4DModern.Outer
