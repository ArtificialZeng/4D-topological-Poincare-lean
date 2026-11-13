import PCJLocalUniform2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def pcjJetB2 (negative j : Bool) : ((ℂ × ℂ) × ℝ) →L[ℝ] (ℂ × ℂ) :=
  (LB negative j).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ)

theorem pcj_local_jet_slice2 (negative j : Bool) (ζ : ℂ) :
    pcjLocalJet2 negative j (((jTau j : ℂ), ζ), 0) = jLocal negative j ((jTau j : ℂ), ζ) := by
  have hr : pcjJetReg2 (((jTau j : ℂ), ζ), 0) = ((jTau j : ℂ), ζ) := by
    rw [pcjJetReg2_apply]
    refine Prod.ext (Complex.ext ?_ ?_) rfl
    all_goals simp
  simp [pcjLocalJet2, pcjJetDelta2, hr] <;> rfl

theorem pcj_jet_difference2 (negative j : Bool) (q : ℂ × ℂ) (W : ℝ) :
    (pcjJetB2 negative j - pcjJetA2 negative j) ((q, W) - (((jTau j : ℂ), q.2), 0)) =
      ((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0) := by
  change LB negative j (((q, W) - (((jTau j : ℂ), q.2), 0)).1) -
    pcjJetA2 negative j ((q, W) - (((jTau j : ℂ), q.2), 0)) = _
  rw [LB_apply, pcjJetA2_apply]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  all_goals simp [mB] <;> ring

/-- Joint Taylor estimate; its exact hypotheses are supplied by pcj_joint_uniform2. -/
theorem pcj_joint_taylor2 (negative j : Bool) {ρ r ε : ℝ} (hρ : ρ < 1 / 16)
    (hsoft : ∀ (q : ℂ × ℂ) (W : ℝ), ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧ q ∈ goodB j ∧
        ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ ≤ ε ∧
        ‖fderiv ℝ (jOut negative j) q - LB negative j‖ ≤ ε)
    (q : ℂ × ℂ) (W : ℝ) (h1 : ‖q.1 - (jTau j : ℂ)‖ < r) (h2 : |W| < r) (h3 : ‖q.2‖ ≤ ρ) :
    ‖(jOut negative j q - pcjLocalJet2 negative j (q, W)) -
      ((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0)‖ ≤
        2 * ε * max ‖q.1 - (jTau j : ℂ)‖ |W| := by
  set z : (ℂ × ℂ) × ℝ := (q, W)
  set z0 : (ℂ × ℂ) × ℝ := (((jTau j : ℂ), q.2), 0)
  let T := pcjJetB2 negative j - pcjJetA2 negative j
  set F : ((ℂ × ℂ) × ℝ) → ℂ × ℂ := fun p => jOut negative j p.1 - pcjLocalJet2 negative j p - T p with hF
  have hseg : ∀ p ∈ segment ℝ z0 z,
      ‖p.1.1 - (jTau j : ℂ)‖ < r ∧ |p.2| < r ∧ ‖p.1.2‖ ≤ ρ := by
    intro p hp
    rw [segment_eq_image'] at hp
    obtain ⟨θ, hθ, rfl⟩ := hp
    simp only [z0, z, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, sub_self, smul_zero, add_zero, sub_zero, zero_add]
    refine ⟨?_, ?_, h3⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans_lt h1
    · rw [smul_eq_mul, abs_mul, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ.2).trans_lt h2
  have hdiff : ∀ p ∈ segment ℝ z0 z, DifferentiableAt ℝ F p := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := hseg p hp
    obtain ⟨gL, gB, _, _⟩ := hsoft p.1 p.2 hp1 hp2 hp3
    exact ((((cda_jOut negative j gB).differentiableAt (by simp)).comp p
      (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ).differentiableAt).sub
        ((pcj_cda_local_jet2 negative j gL).differentiableAt (by simp))).sub T.differentiableAt
  have hbound : ∀ p ∈ segment ℝ z0 z, ‖fderiv ℝ F p‖ ≤ 2 * ε := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := hseg p hp
    obtain ⟨gL, gB, heL, heB⟩ := hsoft p.1 p.2 hp1 hp2 hp3
    have hfd : fderiv ℝ F p =
        (fderiv ℝ (jOut negative j) p.1 - LB negative j).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ) -
        (fderiv ℝ (pcjLocalJet2 negative j) p - pcjJetA2 negative j) := by
      have hh := ((((cda_jOut negative j gB).differentiableAt (by simp)).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ).hasFDerivAt).sub
          ((pcj_cda_local_jet2 negative j gL).differentiableAt (by simp)).hasFDerivAt).sub T.hasFDerivAt
      change HasFDerivAt F _ p at hh
      rw [hh.fderiv]
      simp only [ContinuousLinearMap.sub_comp]
      dsimp [T, pcjJetB2]
      abel
    rw [hfd]
    have hc : ‖(fderiv ℝ (jOut negative j) p.1 - LB negative j).comp
        (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ)‖ ≤ ε := by
      calc
        _ ≤ ‖fderiv ℝ (jOut negative j) p.1 - LB negative j‖ *
            ‖ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℝ‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (jOut negative j) p.1 - LB negative j‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le _ _ _) (norm_nonneg _)
        _ ≤ ε := by simpa using heB
    exact (norm_sub_le _ _).trans (by linarith)
  have hmv := (convex_segment z0 z).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (left_mem_segment ℝ z0 z) (right_mem_segment ℝ z0 z)
  have hu : |q.2.re| < 1 / 16 := (Complex.abs_re_le_norm _).trans_lt (h3.trans_lt hρ)
  have hzero : jOut negative j z0.1 - pcjLocalJet2 negative j z0 = 0 := by
    rw [show z0 = (((jTau j : ℂ), q.2), 0) from rfl, pcj_local_jet_slice2]
    exact slice_diff_zero negative j q.2 hu
  have hF0 : F z0 = -T z0 := by
    change jOut negative j z0.1 - pcjLocalJet2 negative j z0 - T z0 = -T z0
    rw [hzero, zero_sub]
  have hlin : T (z - z0) =
      ((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0) :=
    pcj_jet_difference2 negative j q W
  have hkey : F z - F z0 = (jOut negative j q - pcjLocalJet2 negative j (q, W)) -
      ((⟨jSide j * (2 * jRL negative - 3 / 2) * (q.1.re - jTau j) + W, 0⟩ : ℂ), 0) := by
    rw [hF0, ← hlin, map_sub]
    simp only [hF, z]
    abel
  have hn : ‖z - z0‖ = max ‖q.1 - (jTau j : ℂ)‖ |W| := by
    simp [z, z0, Prod.norm_def]
  rw [hkey, hn] at hmv
  exact hmv

end Poincare4D.ParentCollarLead
