import Poincare4DModern.Outer.BKKPR20_Step2_RankOneBirthNonVacuity5D
import Poincare4DModern.Outer.BKKPR20_Step2_NonVacuityOrientation5D
import Poincare4DModern.Outer.BKKPR20_Step2_PreparedProductReduction5D

/-! Concrete rank-one Step 2 data on the actual Euclidean product cylinder.
A compact local birth gives exactly one 2-handle and one 3-handle. The
controlled homological pairing is an isomorphism, so its sole matrix entry
is a unit. Choosing the middle orientation makes that entry +1. Thus no
shell path assumption is needed for this concrete nonempty model. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function DirectSum
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Algebra
open scoped Manifold ContDiff BigOperators

private theorem step2_rankOne_expand {a : ℕ → ℕ}
    [Subsingleton (Σ n : ℕ, Fin (a n))]
    (x : Σ n : ℕ, Fin (a n)) (v : GradedFreeZ a) :
    v = (v x.1 x.2) • DirectSum.of (fun n => Fin (a n) → ℤ) x.1 (Pi.single x.2 1) := by
  classical
  ext n i
  have h : (⟨n,i⟩ : Σ n : ℕ, Fin (a n)) = x := Subsingleton.elim _ _
  rcases x with ⟨m,j⟩
  have hn : n=m := congrArg Sigma.fst h
  subst n
  have hi : i=j := eq_of_heq (Sigma.mk.inj h).2
  subst i
  rw [DirectSum.smul_apply, Pi.smul_apply, DirectSum.of_eq_same, Pi.single_eq_same, smul_eq_mul, mul_one]

/-- An invertible graded matrix with only one source coordinate and one
target coordinate necessarily has entry +1 or -1. -/
theorem step2_rankOne_pairing_unit {a b : ℕ → ℕ}
    [Subsingleton (Σ n : ℕ, Fin (a n))] [Subsingleton (Σ n : ℕ, Fin (b n))]
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (x : Σ n : ℕ, Fin (a n)) (y : Σ n : ℕ, Fin (b n)) :
    pairingMatrixEntry E.toLinearMap x y = 1 ∨ pairingMatrixEntry E.toLinearMap x y = -1 := by
  classical
  let v : GradedFreeZ b := DirectSum.of (fun n => Fin (b n) → ℤ) y.1 (Pi.single y.2 1)
  let u := E.symm v
  have hu := step2_rankOne_expand x u
  have he := congrArg (fun w : GradedFreeZ b => w y.1 y.2) (congrArg E hu)
  change (E (E.symm v)) y.1 y.2 =
    (E ((u x.1 x.2) • DirectSum.of (fun n => Fin (a n) → ℤ) x.1 (Pi.single x.2 1))) y.1 y.2 at he
  rw [E.apply_symm_apply, map_smul, DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul] at he
  have hv : v y.1 y.2 = 1 := by dsimp only [v]; rw [DirectSum.of_eq_same, Pi.single_eq_same]
  rw [hv] at he
  change 1 = u x.1 x.2 * pairingMatrixEntry E.toLinearMap x y at he
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨u x.1 x.2, by rw [mul_comm]; exact he⟩)

private def step2_oppositeOrientation {M : Type} [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (O : SmoothOrientation4D M) : SmoothOrientation4D M where
  chartSign := fun e p => - O.chartSign e p
  chartSign_eq_pm_one := fun e he p hp => by
    rcases O.chartSign_eq_pm_one e he p hp with h|h <;> simp [h]
  chartSign_compat := fun e₁ he₁ e₂ he₂ p hp₁ hp₂ => by
    rw [O.chartSign_compat e₁ he₁ e₂ he₂ p hp₁ hp₂, mul_neg]
  chartSign_locallyConstant := fun e he p hp => by
    filter_upwards [O.chartSign_locallyConstant e he p hp] with q h
    rw [h]

private lemma step2_opposite_sign {M : Type} [TopologicalSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (O : SmoothOrientation4D M) (α β : Euc 2 → M) (x y : Euc 2) :
    manifoldTransverseSign4D (step2_oppositeOrientation O) α β x y =
      - manifoldTransverseSign4D O α β x y := by
  unfold manifoldTransverseSign4D
  exact neg_mul _ _

private lemma step2_opposite_alg {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (O : SmoothOrientation4D M) (S T : AnnularCInfFramedSphere M ∅)
    (hf : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite) :
    annularAlgInter (step2_oppositeOrientation O) S T hf = - annularAlgInter O S T hf := by
  unfold annularAlgInter
  simp_rw [step2_opposite_sign, Finset.sum_neg_distrib]

set_option maxHeartbeats 2200000 in
/-- Explicit nonempty Step 2 data on the concrete local-birth model. Both
handle index families are inhabited; the Kronecker value is +1, not a
vacuous universal assertion. -/
theorem bkkpr20_step2_data_nonvacuous :
    ∃ S : BoundedSpreadPure23Data5D isOpen_univ w2ModelCappedEndData
        (Homeomorph.Set.univ Euc4) w2ModelRadius,
      letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
        regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
      letI : IsManifold (𝓘(ℝ,Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
        (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
      ∃ (orient : SmoothOrientation4D (BKKPR20MiddleLevel5D S))
        (A : BKKPR20Step2Data5D isOpen_univ S.Wctrl orient),
        Nonempty A.ι ∧ Nonempty A.κ := by
  classical
  obtain ⟨S,⟨pkg⟩,hI,hJ,hI_sub,hJ_sub⟩ := bkkpr20_step1B_rankOne_package_step2_nonvacuous
  let M_mid := BKKPR20MiddleLevel5D S
  letI : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  letI : IsManifold (𝓘(ℝ,Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  let I₂ := Σ n : ℕ, Fin (S.slabCount 2 n)
  let I₃ := Σ n : ℕ, Fin (S.slabCount 3 n)
  letI : Subsingleton I₂ := hI_sub
  letI : Subsingleton I₃ := hJ_sub
  let i₀ : I₂ := Classical.choice hI
  let j₀ : I₃ := Classical.choice hJ
  let orient := step2ModelMiddleOrientation5D S
  let R := pkg.R
  let belt := pkg.beltAnn
  let att := pkg.attAnn
  let cS : I₂ → ℝ := fun _ => 1/2
  let cT : I₃ → ℝ := fun _ => 1/2
  have hcS_pos : ∀ i, 0 < cS i := fun _ => by norm_num [cS]
  have hcS_le : ∀ i, cS i ≤ 1/2 := fun _ => le_rfl
  have hcT_pos : ∀ j, 0 < cT j := fun _ => by norm_num [cT]
  have hcT_le : ∀ j, cT j ≤ 1/2 := fun _ => le_rfl
  obtain ⟨R_trans,R_small,att',_,_,ctrl_trans,ctrl_small,_,hTube_t,_,_,hhi_core,_,hTube_s,_,hhi_small,
    hatt'_inj,_,_,hatt'_allV,hfin,htr,hsign,_,_⟩ :=
    exists_initial_transverse_upperHalf_isotopy_controlled_5d R pkg.ctrl belt att pkg.hT_bij
      cS hcS_pos hcS_le cT hcT_pos hcT_le pkg.hloTube_eq pkg.hhiTube_eq
  have hlo_trans : ∀ (i : I₂) (u : Metric.closedBall (0:Euc 2) 2) (θ : unitSphere 3),
      R_trans.loTube i (u,θ) = (belt i).framing (θ,⟨cS i • u.1,by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        change (1/2 : ℝ)*‖u.1‖ ≤ 1
        linarith only [hu]⟩) := by
    rw [hTube_t]
    exact pkg.hloTube_eq
  obtain ⟨D_bin,hD_pos,_h32,S23,_U₃,_V₂,perm23,hmat,_,_⟩ :=
    exists_regular23_controlled_handle_slides_to_delta_5d S.Wctrl step2ModelRadius_small
      step2ModelL0 (step2ModelL0_track S)
      R_trans ctrl_trans orient belt att' cS hcS_pos hcS_le hlo_trans hhi_core
      pkg.hS_inj pkg.hS_open pkg.hS_bij hfin htr
      (fun _ => 1) (fun _ => by norm_num) (fun _ => 1) (fun _ => by norm_num)
  let e₂ := rebinSigmaEquiv D_bin hD_pos (S.slabCount 2)
  let e₃ := rebinSigmaEquiv D_bin hD_pos (S.slabCount 3)
  letI : Subsingleton (Σ n : ℕ, Fin (rebinRank D_bin (S.slabCount 2) n)) :=
    ⟨fun x y => e₂.injective (Subsingleton.elim (e₂ x) (e₂ y))⟩
  letI : Subsingleton (Σ n : ℕ, Fin (rebinRank D_bin (S.slabCount 3) n)) :=
    ⟨fun x y => e₃.injective (Subsingleton.elim (e₃ x) (e₃ y))⟩
  have hmat0 : pairingMatrixEntry S23.equiv.toLinearMap (e₂.symm i₀) (e₃.symm j₀) =
      annularAlgInter orient (belt i₀) (att' j₀) (hfin i₀ j₀) := by
    have he := hmat (e₂.symm i₀) (e₃.symm j₀)
    change pairingMatrixEntry S23.equiv.toLinearMap (e₂.symm i₀) (e₃.symm j₀) =
      (1:ℤ) * annularAlgInter orient (belt (e₂ (e₂.symm i₀)))
        (att' (e₃ (e₃.symm j₀))) (hfin _ _) * 1 at he
    simpa only [one_mul,mul_one,Equiv.apply_symm_apply] using he
  have hunit : annularAlgInter orient (belt i₀) (att' j₀) (hfin i₀ j₀) = 1 ∨
      annularAlgInter orient (belt i₀) (att' j₀) (hfin i₀ j₀) = -1 := by
    rw [← hmat0]
    exact step2_rankOne_pairing_unit S23.equiv (e₂.symm i₀) (e₃.symm j₀)
  have hlo_small : ∀ (i : I₂) (u : Metric.closedBall (0:Euc 2) 2) (θ : SphereS2),
      R_small.loTube i (u,θ) = (belt i).framing (θ,step2HalfDisk u) := by
    rw [hTube_s]; exact pkg.hloTube_eq
  have hatt'_reg : ∀ j, (att' j).IsRegular :=
    fun j => AnnularCInfFramedSphere.isRegular_of_allV_bijective (hatt'_allV j)
  obtain ⟨R_final,ctrl_final,belt_final,att_final,_,_,hSc,hTc,hSm,hTm,
    hlo_final,hhi_final,hS_final,hT_final⟩ :=
    exists_controlled_shrunk_allV_bij_regular23_5d R_small ctrl_small belt att' pkg.hS_bij hatt'_reg
      cS hcS_pos hcS_le cT hcT_pos hcT_le hlo_small hhi_small
  have hfin_final : ∀ (i : I₂) (j : I₃), {q : SphereS2 × SphereS2 |
      (belt_final i).core q.1 = (att_final j).core q.2}.Finite := fun i j => by
    simpa only [hSc i,hTc j] using hfin i j
  have htr_final : ∀ (i : I₂) (j : I₃) (q : SphereS2 × SphereS2),
      (belt_final i).core q.1 = (att_final j).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (belt_final i) q.1)
        (annularSphereLocalCoreMap4D (att_final j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro i j q hq
    have hq0 : (belt i).core q.1 = (att' j).core q.2 := by
      simpa only [hSc i,hTc j] using hq
    change manifoldTransverseSign4D orient (annularLocalCoreMap4D (belt_final i) q.1)
      (annularLocalCoreMap4D (att_final j) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
    rw [hSm i,hTm j]
    exact hsign orient i j q hq0
  have hAlgEq : ∀ (i : I₂) (j : I₃),
      annularAlgInter orient (belt_final i) (att_final j) (hfin_final i j) =
        annularAlgInter orient (belt i) (att' j) (hfin i j) :=
    fun i j => step2AnnularAlgInter_congr_core orient (belt i) (att' j) (belt_final i) (att_final j)
      (hSc i) (hTc j) (hSm i) (hTm j) (hfin i j) (hfin_final i j)
  let orient' := if annularAlgInter orient (belt i₀) (att' j₀) (hfin i₀ j₀) = 1 then orient
    else step2_oppositeOrientation orient
  have htr' : ∀ (i : I₂) (j : I₃) (q : SphereS2 × SphereS2),
      (belt_final i).core q.1 = (att_final j).core q.2 →
      manifoldTransverseSign4D orient'
        (annularSphereLocalCoreMap4D (belt_final i) q.1)
        (annularSphereLocalCoreMap4D (att_final j) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0 := by
    intro i j q hq
    dsimp only [orient']; split_ifs
    · exact htr_final i j q hq
    · rw [step2_opposite_sign]
      exact neg_ne_zero.mpr (htr_final i j q hq)
  let perm : I₂ ≃ I₃ := (e₂.symm.trans perm23).trans e₃
  have hkron : ∀ i : I₂, ∀ j : I₃,
      letI : DecidableEq I₃ := Classical.decEq _
      annularAlgInter orient' (belt_final i) (att_final j) (hfin_final i j) =
        if perm i = j then 1 else 0 := by
    intro i j
    have hij : perm i = j := Subsingleton.elim _ _
    rw [if_pos hij]
    have hi : i=i₀ := Subsingleton.elim _ _
    have hj : j=j₀ := Subsingleton.elim _ _
    subst i; subst j
    dsimp only [orient']; split_ifs with h
    · rw [hAlgEq]; exact h
    · rw [step2_opposite_alg,hAlgEq,hunit.resolve_left h]
      norm_num
  let A := BKKPR20Step2Data5D.ofSigmaGeometry R_final ctrl_final orient' belt_final att_final
    hS_final hT_final (fun _ => 1/2) (fun _ => by norm_num) (fun _ => le_rfl)
    (fun _ => 1/2) (fun _ => by norm_num) (fun _ => le_rfl)
    hlo_final hhi_final perm hfin_final htr' hkron
  exact ⟨S,orient',A,hI,hJ⟩

#print axioms step2_rankOne_pairing_unit
#print axioms bkkpr20_step2_data_nonvacuous
end Poincare4DModern.Outer
