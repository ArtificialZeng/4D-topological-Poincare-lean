import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2_M3PipeAndArc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Unconditional `ExtraFull` — Module 02A0: Shared M1 Arithmetic & Finiteness Helpers
(`BKKPR15_16Stage4_SwarmP1AExtra_02A0_SharedHelpers4D`)

Public versions of the 9 small arithmetic and double-point-finiteness helpers used inside
`SwarmWhitney09C_Part6C2a_FinalM1ExtraWitness4D`, separated so that every `SwarmP1AExtra_02*`
module stays cleanly under 900 lines with zero warnings and zero edits to any frozen file.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SharedM1Helpers

lemma swarmP1AExtra_symCore0_disj_symFlatMerA_half {q : SphereS2}
    (hA : 1 / 64 ≤ symRadSqA q.1) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    symCore 0 q.1 ≠ symFlatMeridianA swarmW09CSymEtaM p := by
  intro hEq
  have hsqS := sphereS2_coord_sq_sum q
  have h01_sq : symCore 0 q.1 0 ^ 2 + symCore 0 q.1 1 ^ 2 ≤ 1 / 256 := by
    have h0 : symCore 0 q.1 0 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
      rw [hEq, ← swarmW09C_symFlatMerAExt_handle]; rfl
    have h1 : symCore 0 q.1 1 = (1 / 8 : ℝ) * (p.1 : Euc 2) 1 := by
      rw [hEq, ← swarmW09C_symFlatMerAExt_handle]; rfl
    have hpsq : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 ≤ 1 / 4 := by
      have h1' : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (p.1 : Euc 2)]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at h1'
    rw [h0, h1]; nlinarith
  by_cases hq1_ge : 7 / 8 ≤ |q.1 1|
  · have hcap := symModel_eq_capA (ε := 0) (η := 0) q 0 hq1_ge
    rw [symModel_zero] at hcap
    have hc0 : symCore 0 q.1 0 = q.1 0 := by rw [hcap]; rfl
    have hc1 : symCore 0 q.1 1 = q.1 2 := by rw [hcap]; rfl
    have haxA : symAxisA (q.1 1) = 0 := by simp [symAxisA, symB2_eq_one hq1_ge]
    have hrad : symRadSqA q.1 = q.1 0 ^ 2 + q.1 2 ^ 2 := by simp [symRadSqA, haxA]
    rw [hc0, hc1] at h01_sq; linarith
  · push Not at hq1_ge
    have hc0 : |symCore 0 q.1 0| ≤ 1 / 16 := by
      have h1 : symCore 0 q.1 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (symCore 0 q.1 1)]
      rw [← sq_abs] at h1; nlinarith [abs_nonneg (symCore 0 q.1 0)]
    have hc1 : |symCore 0 q.1 1| ≤ 1 / 16 := by
      have h1 : symCore 0 q.1 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (symCore 0 q.1 0)]
      rw [← sq_abs] at h1; nlinarith [abs_nonneg (symCore 0 q.1 1)]
    have hq2_le : |q.1 2| ≤ 13 / 16 := by
      by_contra hgt; push Not at hgt
      have h0eq : symCore 0 q.1 0 = -1 := by simp [symCore, symB1_eq_one hgt.le]
      rw [h0eq] at hc0; norm_num at hc0
    have hq2_abs : |q.1 2| ≤ 1 / 16 := by
      have : symCore 0 q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hq2_le]
      rwa [this] at hc1
    have hq0_abs : |q.1 0| ≤ 1 / 16 := by
      have : symCore 0 q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)]
      rwa [this] at hc0
    have s0 : q.1 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 0)]; nlinarith [abs_nonneg (q.1 0)]
    have s2 : q.1 2 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith [abs_nonneg (q.1 2)]
    have s1 : (7 / 8 : ℝ) ^ 2 < q.1 1 ^ 2 := by linarith
    rw [← sq_abs (q.1 1)] at s1; nlinarith [abs_nonneg (q.1 1)]

lemma swarmP1AExtra_symCore0_disj_symFlatMerB_half {q : SphereS2}
    (hB : 1 / 64 ≤ symRadSqB q.1) (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    symCore 0 q.1 ≠ symFlatMeridianB swarmW09CSymEtaM p := by
  intro hEq
  have hsqS := sphereS2_coord_sq_sum q
  have h23_sq : symCore 0 q.1 2 ^ 2 + symCore 0 q.1 3 ^ 2 ≤ 1 / 256 := by
    have h2 : symCore 0 q.1 2 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
      rw [hEq, ← swarmW09C_symFlatMerBExt_handle]; rfl
    have h3 : symCore 0 q.1 3 = (1 / 8 : ℝ) * (p.1 : Euc 2) 1 := by
      rw [hEq, ← swarmW09C_symFlatMerBExt_handle]; rfl
    have hpsq : (p.1 : Euc 2) 0 ^ 2 + (p.1 : Euc 2) 1 ^ 2 ≤ 1 / 4 := by
      have h1' : ‖(p.1 : Euc 2)‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (p.1 : Euc 2)]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs] at h1'
    rw [h2, h3]; nlinarith
  by_cases hq2_ge : 7 / 8 ≤ |q.1 2|
  · have hcap := symModel_eq_capB (ε := 0) (η := 0) q 0 hq2_ge
    rw [symModel_zero] at hcap
    have hc2 : symCore 0 q.1 2 = q.1 0 := by rw [hcap]; rfl
    have hc3 : symCore 0 q.1 3 = q.1 1 := by rw [hcap]; rfl
    have haxB : symAxisB (q.1 2) = 0 := by simp [symAxisB, symB2_eq_one hq2_ge]
    have hrad : symRadSqB q.1 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [symRadSqB, haxB]
    rw [hc2, hc3] at h23_sq; linarith
  · push Not at hq2_ge
    have hc2 : |symCore 0 q.1 2| ≤ 1 / 16 := by
      have h1 : symCore 0 q.1 2 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (symCore 0 q.1 3)]
      rw [← sq_abs] at h1; nlinarith [abs_nonneg (symCore 0 q.1 2)]
    have hc3 : |symCore 0 q.1 3| ≤ 1 / 16 := by
      have h1 : symCore 0 q.1 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (symCore 0 q.1 2)]
      rw [← sq_abs] at h1; nlinarith [abs_nonneg (symCore 0 q.1 3)]
    have hq1_le : |q.1 1| ≤ 13 / 16 := by
      by_contra hgt; push Not at hgt
      have h2eq : symCore 0 q.1 2 = -1 := by simp [symCore, symB1_eq_one hgt.le]
      rw [h2eq] at hc2; norm_num at hc2
    have hq1_abs : |q.1 1| ≤ 1 / 16 := by
      have : symCore 0 q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hq1_le]
      rwa [this] at hc3
    have hq0_abs : |q.1 0| ≤ 1 / 16 := by
      have : symCore 0 q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)]
      rwa [this] at hc2
    have s0 : q.1 0 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 0)]; nlinarith [abs_nonneg (q.1 0)]
    have s1 : q.1 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith [abs_nonneg (q.1 1)]
    have s2 : (7 / 8 : ℝ) ^ 2 < q.1 2 ^ 2 := by linarith
    rw [← sq_abs (q.1 2)] at s2; nlinarith [abs_nonneg (q.1 2)]

lemma swarmP1AExtra_symFlatMerA_half_not_rib (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    symFlatMeridianA swarmW09CSymEtaM p ∉ swarmW09CSymRibUnivBox := by
  intro hmem
  have h0_le : (symFlatMeridianA swarmW09CSymEtaM p) 0 ≤ -(5 / 64 : ℝ) := by
    rcases hmem.2 with ⟨h0, _⟩ | ⟨_, h0⟩ <;> linarith
  have h0_eq : (symFlatMeridianA swarmW09CSymEtaM p) 0 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [← swarmW09C_symFlatMerAExt_handle]; rfl
  have hp0 : |(p.1 : Euc 2) 0| ≤ 1 / 2 :=
    (show |(p.1 : Euc 2) 0| ≤ ‖(p.1 : Euc 2)‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hp
  linarith [(abs_le.mp hp0).1]

lemma swarmP1AExtra_symFlatMerB_half_not_rib (p : StandardHandle)
    (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
    symFlatMeridianB swarmW09CSymEtaM p ∉ swarmW09CSymRibUnivBox := by
  intro hmem
  have h2_le : (symFlatMeridianB swarmW09CSymEtaM p) 2 ≤ -(5 / 64 : ℝ) := by
    rcases hmem.2 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> linarith
  have h2_eq : (symFlatMeridianB swarmW09CSymEtaM p) 2 = (1 / 8 : ℝ) * (p.1 : Euc 2) 0 := by
    rw [← swarmW09C_symFlatMerBExt_handle]; rfl
  have hp0 : |(p.1 : Euc 2) 0| ≤ 1 / 2 :=
    (show |(p.1 : Euc 2) 0| ≤ ‖(p.1 : Euc 2)‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.1 : Euc 2) 0).trans hp
  linarith [(abs_le.mp hp0).1]

lemma swarmP1AExtra_symRibBoxes_subset_univ :
    symRibBoxB ∪ symRibBoxA ⊆ swarmW09CSymRibUnivBox := by
  rintro z (⟨hn, h0, h2, _⟩ | ⟨hn, h2, h0, _⟩)
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨mem_closedBall_zero_iff.mpr hn, Or.inr ⟨by linarith, by linarith⟩⟩

lemma swarmP1AExtra_symNeckSet_subset_coreUniv {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) :
    symNeckSet ε ⊆ swarmW09CSymCoreUnivBox := by
  rintro _ ⟨q, ⟨hB, hA⟩, rfl⟩
  change symCore ε q.1 ∈ swarmW09CSymCoreUnivBox
  have h0 : symCore ε q.1 = symModel ε 0 (q.1, 0) := by rw [symModel_zero]
  rw [h0]
  exact swarmW09C_symModel_mem_symCoreUnivBox hε0 hε1 le_rfl (by norm_num) q
    (by linarith) (by linarith) (by simp)

lemma swarmP1AExtra_bodyDisc_props {z : Euc4} (hz : z ∈ swarmV5SealBodyModelDisc) :
    z ∈ DiffTop.ModelWhitneyQuarter ∧ z ∈ Metric.closedBall (0 : Euc4) 4 ∧
    1 / 2 ≤ z 0 ∧ z 0 ≤ 3 / 2 ∧ 1 / 2 ≤ z 2 ∧ z 2 ≤ 3 / 2 := by
  rcases hz with ⟨hzQ, hrad⟩
  have h0lo : 1 / 2 ≤ z 0 := by nlinarith [sq_nonneg (z 2 - 1)]
  have h0hi : z 0 ≤ 3 / 2 := by nlinarith [sq_nonneg (z 2 - 1)]
  have h2lo : 1 / 2 ≤ z 2 := by nlinarith [sq_nonneg (z 0 - 1)]
  have h2hi : z 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (z 0 - 1)]
  have h4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [hzQ.2.1, hzQ.2.2.2]
    nlinarith [norm_nonneg z]
  exact ⟨hzQ, h4, h0lo, h0hi, h2lo, h2hi⟩

lemma swarmP1AExtra_finite_disc_pair_hits
    {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (orient : SmoothOrientation4D M)
    {b₁ b₂ : FramedDiskBoundary M K}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hD₁_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D₁.extMap (handleToEuc4 p)) ∘ D₁.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, D₁.core x = D₂.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D₁) (discCoreMap4D D₂) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2}.Finite :=
  (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
    D₁ hD₁_bij D₂ hint (fun x y hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y))).1

lemma swarmP1AExtra_finite_disc_self_hits
    {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htr : ∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D D) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite :=
  (disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant
    D hD_bij hint (fun x y hne hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y hne))).1

end SharedM1Helpers

end Poincare4DModern.Core
