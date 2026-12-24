import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_RegularCoreReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_InitialControlledTransversality5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The selected transverse cobordism is both slab-controlled and equipped
with the exact annular tubes. This rules out arbitrary unrelated controlled
and shrunken structures from the internal geometric residual. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

def Step2RealizeControlledPreparedProduct5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (Wctrl : ProperControlMapWitness
      (singleEndProperHCobordismOfCapped hU D eU) δ)
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    {c₂ c₃ : ℕ → ℕ}
    (R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid
      (⟨U, hU⟩ : TopologicalSpace.Opens P)
      (Σ n : ℕ, Fin (c₂ n)) (Σ n : ℕ, Fin (c₃ n)))
    (ctrl : Regular23SlabControl5D Wctrl R)
    (C_path : ℝ) (hC_path : 0 ≤ C_path)
    (hPaths : HasControlledPaths (regular23UpperMiddleRadius (Wctrl := Wctrl) R) C_path)
    (orient : SmoothOrientation4D M_mid)
    (belt : (Σ n : ℕ, Fin (c₂ n)) → AnnularCInfFramedSphere M_mid ∅)
    (att : (Σ n : ℕ, Fin (c₃ n)) → AnnularCInfFramedSphere M_mid ∅)
    (hlo : ∀ i (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R.loTube i (u, θ) = (belt i).framing (θ, step2HalfDisk u))
    (hhi : ∀ j (θ : SphereS2) (v : Metric.closedBall (0 : Euc 2) 2),
      R.hiTube j (θ, v) = (att j).framing (θ, step2HalfDisk v))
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
        (hfin _ _)),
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


/-- The existing initial transverse perturbation and exact homological boundary
identification reduce the frozen Step 2 obligation to the specified geometric
controlled block-product realization. -/
theorem step2_v2_of_preparedProduct5D
    (hGeom : Step2RealizeControlledPreparedProduct5D) :
    BKKPR20Step2Obligation5D_v2 := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ S pkg hShell hδ L₀ hL₀
  let M_mid := BKKPR20MiddleLevel5D S
  letI : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  intro orient
  let R := pkg.R
  obtain ⟨C_path, hC_path, hPaths, _⟩ := hShell.seam_paths pkg
  let belt := pkg.beltAnn
  let att := pkg.attAnn
  let cS : (Σ n : ℕ, Fin (S.slabCount 2 n)) → ℝ := fun _ => 1 / 2
  let cT : (Σ n : ℕ, Fin (S.slabCount 3 n)) → ℝ := fun _ => 1 / 2
  have hcS_pos : ∀ i, 0 < cS i := fun _ => by norm_num [cS]
  have hcS_le : ∀ i, cS i ≤ 1 / 2 := fun _ => le_rfl
  have hcT_pos : ∀ j, 0 < cT j := fun _ => by norm_num [cT]
  have hcT_le : ∀ j, cT j ≤ 1 / 2 := fun _ => le_rfl
  obtain ⟨R_trans, R_small, att', hCt, hCs, ctrl_trans, ctrl_small, hlot, hTube_t, hcol_t, hH3_t,
    hhi_core, hlos, hTube_s, hTube_range_s, hhi_small,
    hatt'_inj, _hatt'_lf, _hatt'_disj, hatt'_allV, hfin, htr, hsign, _hTransBot, hSmallBot⟩ :=
    exists_initial_transverse_upperHalf_isotopy_controlled_5d R pkg.ctrl belt att pkg.hT_bij
      cS hcS_pos hcS_le cT hcT_pos hcT_le pkg.hloTube_eq pkg.hhiTube_eq
  have hLo_trans : ∀ (i : Σ n : ℕ, Fin (S.slabCount 2 n))
      (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R_trans.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        change (1 / 2 : ℝ) * ‖u.1‖ ≤ 1
        linarith only [hu]⟩) := by
    rw [hTube_t]
    exact pkg.hloTube_eq
  obtain ⟨D_bin, hD_pos, _h32, S23, U₃, V₂, perm23, hmat, _hspread, hdelta⟩ :=
    exists_regular23_controlled_handle_slides_to_delta_5d S.Wctrl hδ L₀ hL₀
      R_trans ctrl_trans orient belt att' cS hcS_pos hcS_le hLo_trans hhi_core
      pkg.hS_inj pkg.hS_open pkg.hS_bij hfin htr
      (fun _ => 1) (fun _ => by norm_num) (fun _ => 1) (fun _ => by norm_num)
  have hmat' : ∀ x y, pairingMatrixEntry S23.equiv.toLinearMap x y =
      annularAlgInter orient (belt (rebinSigmaEquiv D_bin hD_pos (S.slabCount 2) x))
        (att' (rebinSigmaEquiv D_bin hD_pos (S.slabCount 3) y)) (hfin _ _) := by
    intro x y
    simpa using hmat x y
  have hlo_small : ∀ (i : Σ n : ℕ, Fin (S.slabCount 2 n))
      (u : Metric.closedBall (0 : Euc 2) 2) (θ : SphereS2),
      R_small.loTube i (u, θ) = (belt i).framing (θ, step2HalfDisk u) := by
    rw [hTube_s]
    exact pkg.hloTube_eq
  have hatt'_reg : ∀ j, (att' j).IsRegular :=
    fun j => AnnularCInfFramedSphere.isRegular_of_allV_bijective (hatt'_allV j)
  have hPathsSmall : HasControlledPaths (regular23UpperMiddleRadius (Wctrl := S.Wctrl) R_small) C_path := by
    have he : regular23UpperMiddleRadius (Wctrl := S.Wctrl) R_small =
        regular23UpperMiddleRadius (Wctrl := S.Wctrl) R := by
      funext m
      unfold regular23UpperMiddleRadius
      rw [hSmallBot m]
    rw [he]
    exact hPaths
  obtain ⟨Rcore, ctrlcore, beltcore, attcore, cS', hcS'_pos, hcS'_le, cT', hcT'_pos, hcT'_le,
    hlo_core, hhi_core', hSreg, hTreg, hfin_core, htr_core, hprod_core⟩ :=
    hGeom S.Wctrl R_small ctrl_small C_path hC_path hPathsSmall orient belt att'
      hlo_small hhi_small pkg.hS_inj hatt'_inj pkg.hS_bij hatt'_reg hfin (hsign orient)
      D_bin hD_pos S23 U₃ V₂ hmat'
  obtain ⟨R_final, ctrl_final, belt_final, att_final, _, _, hSc, hTc, hSm, hTm,
    hlo_final, hhi_final, hS_final, hT_final⟩ :=
    exists_controlled_shrunk_allV_bij_regular23_5d Rcore ctrlcore beltcore attcore hSreg hTreg
      cS' hcS'_pos hcS'_le cT' hcT'_pos hcT'_le hlo_core hhi_core'
  have hfin_final : ∀ i j, {q : SphereS2 × SphereS2 |
      (belt_final i).core q.1 = (att_final j).core q.2}.Finite := fun i j => by
    simpa only [hSc i, hTc j] using hfin_core i j
  have htr_final : ∀ i j (q : SphereS2 × SphereS2),
      (belt_final i).core q.1 = (att_final j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt_final i) q.1)
        (annularSphereLocalCoreMap4D (att_final j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro i j q hq
    have hq0 : (beltcore i).core q.1 = (attcore j).core q.2 := by
      simpa only [hSc i, hTc j] using hq
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt_final i) q.1)
      (annularLocalCoreMap4D (att_final j) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
    rw [hSm i, hTm j]
    exact htr_core i j q hq0
  have hprod : ∀ x y, annularAlgInter orient
      (belt_final (rebinSigmaEquiv D_bin hD_pos (S.slabCount 2) x))
      (att_final (rebinSigmaEquiv D_bin hD_pos (S.slabCount 3) y)) (hfin_final _ _) =
        pairingMatrixEntry (U₃.toLinearEquiv.toLinearMap.comp
          (S23.equiv.toLinearMap.comp V₂.toLinearEquiv.toLinearMap)) x y := by
    intro x y
    let i := rebinSigmaEquiv D_bin hD_pos (S.slabCount 2) x
    let j := rebinSigmaEquiv D_bin hD_pos (S.slabCount 3) y
    exact (step2AnnularAlgInter_congr_core orient (beltcore i) (attcore j) (belt_final i) (att_final j)
      (hSc i) (hTc j) (hSm i) (hTm j) (hfin_core i j) (hfin_final i j)).trans (hprod_core x y)
  let e₂ := rebinSigmaEquiv D_bin hD_pos (S.slabCount 2)
  let e₃ := rebinSigmaEquiv D_bin hD_pos (S.slabCount 3)
  let perm := (e₂.symm.trans perm23).trans e₃
  have hkronecker : ∀ i j,
      letI : DecidableEq (Σ n : ℕ, Fin (S.slabCount 3 n)) := Classical.decEq _
      annularAlgInter orient (belt_final i) (att_final j)
        (hfin_final i j) = if perm i = j then 1 else 0 := by
    intro i j
    have hp := hprod (e₂.symm i) (e₃.symm j)
    have hd := hdelta (e₂.symm i) (e₃.symm j)
    have heq : perm23 (e₂.symm i) = e₃.symm j ↔ perm i = j := by
      change _ ↔ e₃ (perm23 (e₂.symm i)) = j
      constructor
      · intro hh
        exact (congrArg e₃ hh).trans (e₃.apply_symm_apply j)
      · intro hh
        apply e₃.injective
        exact hh.trans (e₃.apply_symm_apply j).symm
    by_cases hh : perm i = j
    · rw [if_pos hh]
      rw [if_pos (heq.mpr hh)] at hd
      rw [hd] at hp
      change annularAlgInter orient
        (belt_final (e₂ (e₂.symm i))) (att_final (e₃ (e₃.symm j))) _ = 1 at hp
      simpa only [Equiv.apply_symm_apply] using hp
    · rw [if_neg hh]
      rw [if_neg (fun h => hh (heq.mp h))] at hd
      rw [hd] at hp
      change annularAlgInter orient
        (belt_final (e₂ (e₂.symm i))) (att_final (e₃ (e₃.symm j))) _ = 0 at hp
      simpa only [Equiv.apply_symm_apply] using hp
  exact ⟨BKKPR20Step2Data5D.ofSigmaGeometry R_final ctrl_final orient belt_final att_final
    hS_final hT_final (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => le_rfl)
    (fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => le_rfl)
    hlo_final hhi_final perm hfin_final htr_final hkronecker⟩


#print axioms step2_v2_of_preparedProduct5D

end Poincare4DModern.Outer
