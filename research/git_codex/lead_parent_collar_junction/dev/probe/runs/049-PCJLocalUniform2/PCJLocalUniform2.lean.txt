import PCJLocalSlice2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

def pcjJetGood2 (negative : Bool) : Set ((ℂ × ℂ) × ℝ) :=
  pcjJetReg2 ⁻¹' goodL negative

theorem pcj_isOpen_jetGood2 (negative : Bool) : IsOpen (pcjJetGood2 negative) :=
  (isOpen_goodL negative).preimage pcjJetReg2.continuous

theorem pcj_cdo_jet2 (negative j : Bool) :
    ContDiffOn ℝ ∞ (pcjLocalJet2 negative j) (pcjJetGood2 negative) :=
  fun _ hp => (pcj_cda_local_jet2 negative j hp).contDiffWithinAt

/-- Uniform C1 estimate for the NEW primitive with two independent depths. -/
theorem pcj_local_uniform2 (negative j : Bool) {ρ ε : ℝ} (hρ : ρ < 1 / 16) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : ℂ × ℂ) (W : ℝ),
      ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧
        ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ < ε := by
  set K : Set ((ℂ × ℂ) × ℝ) :=
    (fun ζ : ℂ => ((((jTau j : ℂ), ζ), 0) : (ℂ × ℂ) × ℝ)) '' closedBall 0 ρ
  have hKc : IsCompact K := (isCompact_closedBall 0 ρ).image
    ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hC : ContinuousOn (fun z => ‖fderiv ℝ (pcjLocalJet2 negative j) z - pcjJetA2 negative j‖)
      (pcjJetGood2 negative) :=
    (((pcj_cdo_jet2 negative j).continuousOn_fderiv_of_isOpen
      (pcj_isOpen_jetGood2 negative) (by simp)).sub continuousOn_const).norm
  have hO := hC.isOpen_inter_preimage (pcj_isOpen_jetGood2 negative) (isOpen_Iio (a := ε))
  have hKO : K ⊆ pcjJetGood2 negative ∩
      (fun z => ‖fderiv ℝ (pcjLocalJet2 negative j) z - pcjJetA2 negative j‖) ⁻¹' Iio ε := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hu : |ζ.re| < 1 / 16 := (Complex.abs_re_le_norm ζ).trans_lt
      ((mem_closedBall_zero_iff.mp hζ).trans_lt hρ)
    refine ⟨?_, ?_⟩
    · change pcjJetReg2 (((jTau j : ℂ), ζ), 0) ∈ goodL negative
      have he : pcjJetReg2 (((jTau j : ℂ), ζ), 0) = ((jTau j : ℂ), ζ) := by
        rw [pcjJetReg2_apply]
        refine Prod.ext (Complex.ext ?_ ?_) rfl
        all_goals simp
      rw [he]
      exact slice_mem_goodL negative j ζ hu
    · change ‖fderiv ℝ (pcjLocalJet2 negative j) (((jTau j : ℂ), ζ), 0) - pcjJetA2 negative j‖ < ε
      rw [(pcj_local_slice_deriv2 negative j ζ hu).fderiv, sub_self, norm_zero]
      exact hε
  obtain ⟨r, hr, hsub⟩ := hKc.exists_thickening_subset_open hO hKO
  refine ⟨r, hr, ?_⟩
  intro q W hq hW hζ
  have hmem : (q, W) ∈ thickening r K := by
    rw [mem_thickening_iff]
    refine ⟨(((jTau j : ℂ), q.2), 0), ⟨q.2, mem_closedBall_zero_iff.mpr hζ, rfl⟩, ?_⟩
    have hqn : ‖q - ((jTau j : ℂ), q.2)‖ = ‖q.1 - (jTau j : ℂ)‖ := by
      rw [Prod.norm_def]
      simp
    rw [dist_eq_norm, Prod.norm_def]
    change max ‖q - ((jTau j : ℂ), q.2)‖ ‖W - 0‖ < r
    rw [hqn, sub_zero, Real.norm_eq_abs]
    exact max_lt hq hW
  exact hsub hmem

/-- Common neighborhood for the new local primitive and the unchanged outside derivative. -/
theorem pcj_joint_uniform2 (negative j : Bool) {ρ ε : ℝ} (hρ : ρ < 1 / 16) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : ℂ × ℂ) (W : ℝ),
      ‖q.1 - (jTau j : ℂ)‖ < r → |W| < r → ‖q.2‖ ≤ ρ →
      pcjJetReg2 (q, W) ∈ goodL negative ∧ q ∈ goodB j ∧
        ‖fderiv ℝ (pcjLocalJet2 negative j) (q, W) - pcjJetA2 negative j‖ ≤ ε ∧
        ‖fderiv ℝ (jOut negative j) q - LB negative j‖ ≤ ε := by
  obtain ⟨r1, hr1, h1⟩ := pcj_local_uniform2 negative j hρ hε
  obtain ⟨r2, hr2, h2⟩ := soft_estimates negative j hρ hε
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
  intro q W hq hW hζ
  obtain ⟨gL, heL⟩ := h1 q W (hq.trans_le (min_le_left _ _)) (hW.trans_le (min_le_left _ _)) hζ
  obtain ⟨_, gB, _, heB⟩ := h2 q (hq.trans_le (min_le_right _ _)) hζ
  exact ⟨gL, gB, heL.le, heB.le⟩

end Poincare4D.ParentCollarLead
