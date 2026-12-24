import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S1_01_SpliceInjectivity4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub1 — Module 02: V5 Manifold Outward A-Cap Splice
(`BKKPR15_16Stage4_SwarmP1AF3_S1_02_OutwardSpliceV54D`)

Ports `spOutA_spliceExtMap` cleanly to `P1APreparedStage3Output_v5` avoiding TWO closed obstacles
(`Z_outer12` on `{1/2 ≤ ‖p.1‖}` and `Z_outer25` on `{25/32 < ‖p.1‖}`), while:
- fixing the entire 2D core `{‖u‖ ≤ 25/32}` pointwise,
- preserving the exact inner framing formula
  `C_out.disc.extMap z = C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z))` on `{‖euc4FstCLM z‖ < 11/16}`,
- guaranteeing global thin-collar injectivity on `{1/2 ≤ ‖p.1‖ ∧ ‖p.2‖ ≤ δ_inj}`, and
- guaranteeing strict outward clearance from own `body.thickening`, `torusPuncture k`, and
  `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V5OutwardSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compact-set positive-distance separation in `Euc4`. -/
lemma swarmP1AF3_S1_exists_eps_avoid_closed {K₁ F₂ : Set Euc4}
    (hK₁ : IsCompact K₁) (hF₂ : IsClosed F₂) (hDisj : Disjoint K₁ F₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 128 ∧ ∀ x ∈ K₁, ∀ y : Euc4, ‖y - x‖ ≤ ε → y ∉ F₂ := by
  classical
  have hCover : ∀ x ∈ K₁, ∃ r : ℝ, 0 < r ∧ Metric.ball x (2 * r) ⊆ F₂ᶜ := fun x hx => by
    have hnot : x ∈ F₂ᶜ := fun hxF => Set.disjoint_left.mp hDisj hx hxF
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp hF₂.isOpen_compl x hnot
    exact ⟨δ / 2, by linarith, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hball⟩
  choose r hr0 hrsub using fun x : K₁ => hCover x.1 x.2
  have hOpenCov : K₁ ⊆ ⋃ x : K₁, Metric.ball x.1 (r x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr0 ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover (fun x : K₁ => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hOpenCov
  let ε : ℝ := t.fold min (1 / 128 : ℝ) fun x => r x / 2
  have hε_pos : 0 < ε := by
    have hgen : ∀ (s : Finset K₁), 0 < s.fold min (1 / 128 : ℝ) (fun x => r x / 2) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (by linarith [hr0 a]) ih
    exact hgen t
  have hε_le128 : ε ≤ 1 / 128 := by
    have hgen : ∀ (s : Finset K₁), s.fold min (1 / 128 : ℝ) (fun x => r x / 2) ≤ 1 / 128 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact hgen t
  have hε_le_mem : ∀ x ∈ t, ε ≤ r x / 2 := fun x hx => by
    have hgen : ∀ (s : Finset K₁), x ∈ s → s.fold min (1 / 128 : ℝ) (fun a => r a / 2) ≤ r x / 2 := by
      intro s hs; induction s using Finset.induction_on with
      | empty => exact (Finset.notMem_empty _ hs).elim
      | @insert a s _ ih =>
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs')
    exact hgen t hx
  refine ⟨ε, hε_pos, hε_le128, fun x hx y hyx hyF => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨a, ha, hxa⟩
  have hya : y ∈ Metric.ball a.1 (2 * r a) := by
    rw [Metric.mem_ball] at hxa ⊢
    have hdist : dist y x ≤ ε := by simpa [dist_eq_norm] using hyx
    have hle := hε_le_mem a ha
    calc dist y a.1 ≤ dist y x + dist x a.1 := dist_triangle y x a.1
      _ < ε + r a := by linarith
      _ < 2 * r a := by linarith [hr0 a]
  exact hrsub a hya hyF

omit [SecondCountableTopology M] in
private lemma s1_spOutA_spliceExtMap_overlap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    {z : Euc4} (hlo : 1 / 2 < ‖euc4FstCLM z‖) (hhi : ‖euc4FstCLM z‖ < 11 / 16) :
    C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z)) =
      ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z))) := by
  have hlam : spOutA_lambda ‖euc4FstCLM z‖ = 3 / 4 := spOutA_lambda_eq_inner hhi.le
  have hw_lt : ‖spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z)‖ < 1 := by
    rw [hlam, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    linarith [spOutA_vCl_norm_lt (euc4SndCLM z)]
  have hu_le : ‖euc4FstCLM z‖ ≤ 1 := by linarith
  let qPos : StandardHandle :=
    (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hu_le⟩,
     ⟨spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z), mem_closedBall_zero_iff.mpr hw_lt.le⟩)
  let q : StandardHandle :=
    (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hu_le⟩,
     ⟨spOutA_flipW1 (spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z)), by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact hw_lt.le⟩)
  have hth_eq_qPos : spOutA_thinCl z = handleToEuc4 qPos := rfl
  have harg_in : spOutA_flipW1_4D (spOutA_thinCl z) = handleToEuc4 q := by
    simp [spOutA_flipW1_4D, spOutA_thinCl, handleToEuc4, q, euc4FstCLM, euc4SndCLM,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsp_eq : spOutA_ext ε (spOutA_thinCl z) = swarmModelMeridianA.framing q := by
    have hth_fst : euc4FstCLM (spOutA_thinCl z) = euc4FstCLM z := by
      simp [spOutA_thinCl, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hth_snd : euc4SndCLM (spOutA_thinCl z) = spOutA_lambda ‖euc4FstCLM z‖ • spOutA_vCl (euc4SndCLM z) := by
      simp [spOutA_thinCl, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [spOutA_ext_eq_inner ε (by rw [hth_fst]; linarith), hth_fst, hth_snd]; rfl
  have hcl_eq : a4BallClamp (spOutA_ext ε (spOutA_thinCl z)) = spOutA_ext ε (spOutA_thinCl z) :=
    a4BallClamp_eq_self (Metric.ball_subset_closedBall (hth_eq_qPos ▸ spOutA_ext_mem_ball2 hε0 hε1 qPos))
  rw [harg_in, C.disc.extMap_eq q, hColA q hlo.le, hcl_eq, hsp_eq]

omit [SecondCountableTopology M] in
lemma swarmP1AF3_S1_spOutA_spliceExtMap_eq_in {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    {z : Euc4} (hz : ‖euc4FstCLM z‖ < 11 / 16) :
    spOutA_spliceExtMap C ch ε z = C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z)) := by
  unfold spOutA_spliceExtMap; split_ifs with h
  · rfl
  · exact (s1_spOutA_spliceExtMap_overlap C ch hε0 hε1 hColA (by linarith) hz).symm

omit [SecondCountableTopology M] in
private lemma s1_spOutA_spliceExtMap_eq_sp {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    {z : Euc4} (hz : 1 / 2 < ‖euc4FstCLM z‖) :
    spOutA_spliceExtMap C ch ε z = ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z))) := by
  unfold spOutA_spliceExtMap; split_ifs with h
  · exact s1_spOutA_spliceExtMap_overlap C ch hε0 hε1 hColA hz (by linarith)
  · rfl

omit [SecondCountableTopology M] in
lemma swarmP1AF3_S1_spOutA_spliceExtMap_outer_handle {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    (p : StandardHandle) (hp : 1 / 2 ≤ ‖(p.1 : Euc 2)‖) :
    spOutA_spliceExtMap C ch ε (handleToEuc4 p) = ch.map (spOutA_ext ε (handleToEuc4 (spOutA_qThin p))) := by
  by_cases hgt : 1 / 2 < ‖(p.1 : Euc 2)‖
  · rw [s1_spOutA_spliceExtMap_eq_sp C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hgt),
      spOutA_thinCl_handle p, a4BallClamp_eq_self (Metric.ball_subset_closedBall (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))]
  · have heq_half : ‖(p.1 : Euc 2)‖ = 1 / 2 := le_antisymm (le_of_not_gt hgt) hp
    rw [swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, heq_half] using (by norm_num : (1 / 2 : ℝ) < 11 / 16)),
      spOutA_thinCl_handle p]
    let qf : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
    have hf_eq : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p)) = handleToEuc4 qf := by
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf_eq, C.disc.extMap_eq qf, hColA qf hp]
    congr 1
    rw [spOutA_ext_eq_inner ε (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_qThin, heq_half] using (by norm_num : (1 / 2 : ℝ) ≤ 25 / 32))]
    simp [swarmModelMeridianA, spOutA_qThin, qf, handleToEuc4, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]

omit [SecondCountableTopology M] in
private lemma s1_spOutA_spliceExtMap_contMDiff {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) (hBall3 : Metric.ball (0 : Euc4) 3 ⊆ ch.dom)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p)) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (spOutA_spliceExtMap C ch ε) := by
  have hIn_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun z => C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z))) :=
    C.disc.contMDiff_extMap.comp (contDiff_spOutA_flipW1_4D.comp contDiff_spOutA_thinCl).contMDiff
  have hSp_inner : ContDiff ℝ ∞ (fun w : Euc4 => a4BallClamp (spOutA_ext ε (spOutA_thinCl w))) :=
    contDiff_a4BallClamp.comp ((contDiff_spOutA_ext ε).comp contDiff_spOutA_thinCl)
  have hSp_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun z => ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl z)))) :=
    contMDiffOn_univ.mp (ch.smooth_on.comp hSp_inner.contMDiff.contMDiffOn
      (fun _ _ => hBall3 (a4BallClamp_mem_ball3 _)))
  intro z
  by_cases hz : ‖euc4FstCLM z‖ < 11 / 16
  · have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z] (fun w => C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl w))) := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hz] with w hw
      exact swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA hw
    exact (hIn_cd z).congr_of_eventuallyEq hev
  · push Not at hz
    have hgt : 1 / 2 < ‖euc4FstCLM z‖ := by linarith
    have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z] (fun w => ch.map (a4BallClamp (spOutA_ext ε (spOutA_thinCl w)))) := by
      filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hgt] with w hw
      exact s1_spOutA_spliceExtMap_eq_sp C ch hε0 hε1 hColA hw
    exact (hSp_cd z).congr_of_eventuallyEq hev

omit [SecondCountableTopology M] in
private lemma s1_spOutA_spliceExtMap_bij {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (ch : OpenChart4D_A4 M) (hBall2 : Metric.ball (0 : Euc4) 2 ⊆ ch.dom)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 128)
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = ch.map (swarmModelMeridianA.framing p))
    (p : StandardHandle) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ∘ spOutA_spliceExtMap C ch ε)
        (handleToEuc4 p)) := by
  let z₀ := handleToEuc4 p
  have hw_lt : ‖euc4SndCLM z₀‖ < 11 / 10 := by
    have h1 : euc4SndCLM z₀ = (p.2 : Euc 2) := by
      simp [z₀, handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [h1]; linarith [mem_closedBall_zero_iff.mp p.2.2]
  have hThin_ev : spOutA_thinCl =ᶠ[𝓝 z₀] spOutA_thinMap := by
    filter_upwards [(isOpen_lt euc4SndCLM.continuous.norm continuous_const).mem_nhds hw_lt] with w hw
    exact spOutA_thinCl_eq_thin hw.le
  by_cases hp : ‖(p.1 : Euc 2)‖ < 11 / 16
  · have hp_z : ‖euc4FstCLM z₀‖ < 11 / 16 := by
      simpa [z₀, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
    have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z₀] (C.disc.extMap ∘ (spOutA_flipW1_4D ∘ spOutA_thinMap)) := by
      filter_upwards [(isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds hp_z, hThin_ev] with w hw1 hw2
      rw [swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA hw1]; dsimp only [Function.comp_apply]; rw [hw2]
    let qf : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
    have harg : (spOutA_flipW1_4D ∘ spOutA_thinMap) z₀ = handleToEuc4 qf := by
      dsimp only [Function.comp_apply]
      rw [← spOutA_thinCl_eq_thin hw_lt.le, spOutA_thinCl_handle p]
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hval : spOutA_spliceExtMap C ch ε z₀ = C.disc.extMap (handleToEuc4 qf) := by
      rw [hev.eq_of_nhds]; dsimp only [Function.comp_apply]; exact congrArg C.disc.extMap harg
    have hev_ch : (chartAt Euc4 (spOutA_spliceExtMap C ch ε z₀) ∘ spOutA_spliceExtMap C ch ε) =ᶠ[𝓝 z₀]
        ((chartAt Euc4 (C.disc.extMap (handleToEuc4 qf)) ∘ C.disc.extMap) ∘
          (spOutA_flipW1_4D ∘ spOutA_thinMap)) := by
      filter_upwards [hev] with w hw; simp only [Function.comp_apply, hw, hval]
    rw [hev_ch.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 qf)) ∘ C.disc.extMap)
        ((spOutA_flipW1_4D ∘ spOutA_thinMap) z₀) := by
      rw [harg]
      have hch := (contMDiffOn_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (C.disc.extMap (handleToEuc4 qf)))).contMDiffAt
        ((chartAt Euc4 (C.disc.extMap (handleToEuc4 qf))).open_source.mem_nhds (mem_chart_source _ _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (spOutA_flipW1_4D ∘ spOutA_thinMap) z₀ :=
      (contDiff_spOutA_flipW1_4D.comp contDiff_spOutA_thinMap).differentiable (by simp) z₀
    rw [fderiv_comp z₀ hd1 hd2]
    have hb1 : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 qf)) ∘ C.disc.extMap)
        ((spOutA_flipW1_4D ∘ spOutA_thinMap) z₀)) := by rw [harg]; exact C.bij_fderiv qf
    have hb2 : Function.Bijective (fderiv ℝ (spOutA_flipW1_4D ∘ spOutA_thinMap) z₀) := by
      rw [fderiv_comp z₀ (contDiff_spOutA_flipW1_4D.differentiable (by simp) _)
        (contDiff_spOutA_thinMap.differentiable (by simp) _)]
      exact (spOutA_flipW1_4D_bij _).comp (spOutA_thinMap_bij z₀)
    exact hb1.comp hb2
  · push Not at hp
    have hp_gt : 1 / 2 < ‖euc4FstCLM z₀‖ := by
      have h1 : ‖euc4FstCLM z₀‖ = ‖(p.1 : Euc 2)‖ := by
        simp [z₀, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      linarith
    have harg : spOutA_thinMap z₀ = handleToEuc4 (spOutA_qThin p) := by
      rw [← spOutA_thinCl_eq_thin hw_lt.le, spOutA_thinCl_handle p]
    have hball2_nhds : ∀ᶠ w in 𝓝 z₀, spOutA_ext ε (spOutA_thinMap w) ∈ Metric.ball (0 : Euc4) 2 :=
      (((contDiff_spOutA_ext ε).continuous.comp contDiff_spOutA_thinMap.continuous).isOpen_preimage _
        Metric.isOpen_ball).mem_nhds (by simpa [harg] using spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p))
    have hev : spOutA_spliceExtMap C ch ε =ᶠ[𝓝 z₀] (ch.map ∘ (spOutA_ext ε ∘ spOutA_thinMap)) := by
      filter_upwards [(isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hp_gt,
        hThin_ev, hball2_nhds] with w hw1 hw2 hw3
      rw [s1_spOutA_spliceExtMap_eq_sp C ch hε0 hε1 hColA hw1]; dsimp only [Function.comp_apply]
      rw [hw2, a4BallClamp_eq_self (Metric.ball_subset_closedBall hw3)]
    have hval : spOutA_spliceExtMap C ch ε z₀ = ch.map ((spOutA_ext ε ∘ spOutA_thinMap) z₀) := hev.eq_of_nhds
    have hev_ch : (chartAt Euc4 (spOutA_spliceExtMap C ch ε z₀) ∘ spOutA_spliceExtMap C ch ε) =ᶠ[𝓝 z₀]
        (chartAt Euc4 (ch.map ((spOutA_ext ε ∘ spOutA_thinMap) z₀)) ∘ (ch.map ∘ (spOutA_ext ε ∘ spOutA_thinMap))) := by
      filter_upwards [hev] with w hw; simp only [Function.comp_apply, hw, hval]
    rw [hev_ch.fderiv_eq]
    have hsp_bij : Function.Bijective (fderiv ℝ (spOutA_ext ε ∘ spOutA_thinMap) z₀) := by
      rw [fderiv_comp z₀ ((contDiff_spOutA_ext ε).differentiable (by simp) _)
        (contDiff_spOutA_thinMap.differentiable (by simp) _), harg]
      exact (spOutA_ext_bijective_fderiv hε0 hε1 (spOutA_qThin p) (by change 1 / 2 ≤ ‖(p.1 : Euc 2)‖; linarith)).comp
        (spOutA_thinMap_bij z₀)
    have hmem_dom : (spOutA_ext ε ∘ spOutA_thinMap) z₀ ∈ ch.dom := by
      dsimp only [Function.comp_apply]; rw [harg]
      exact hBall2 (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p))
    exact ch.comp_regular ((contDiff_spOutA_ext ε).comp contDiff_spOutA_thinMap).contDiffAt hmem_dom hsp_bij

/-- **V5 Manifold Outward A-Cap Splice (`swarmP1AF3_S1_rebend_capA_outward_v5`)**:
Given ANY `C : SmoothCap4D (basisA k)` matching `swarmModelMeridianA` on `{1/2 ≤ ‖p.1‖}`, a closed
obstacle `Z_outer12` disjoint from `scaledEmbed_k '' spOutA_modelBodyPosZ3` and `C '' {1/2 ≤ ‖p.1‖}`,
and a closed obstacle `Z_outer25` disjoint from `scaledEmbed_k '' spOutA_modelBodyPosZ3` and
`scaledEmbed_k '' (swarmModelMeridianA '' {5/8 ≤ ‖q.1‖})`, produces a `C^∞` outward-rebent cap
`C_out : SmoothCap4D (basisA k)` and thin-collar injectivity margin `δ_inj ∈ (0, 1/4]`! -/
theorem swarmP1AF3_S1_rebend_capA_outward_v5
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ)
    (C : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
    (hColA : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      C.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing p))
    {Z_outer12 Z_outer25 : Set M}
    (hZ12_cl : IsClosed Z_outer12) (hZ25_cl : IsClosed Z_outer25)
    (hZ12_body : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3) Z_outer12)
    (hZ12_col : Disjoint (C.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z_outer12)
    (hZ25_body : Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' spOutA_modelBodyPosZ3) Z_outer25)
    (hZ25_col : Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed ''
        (swarmModelMeridianA.framing '' {q : StandardHandle | (5 / 8 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
      Z_outer25) :
    ∃ (C_out : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k)
        (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))))
      (ε δ_inj : ℝ),
      0 < ε ∧ ε ≤ 1 / 256 ∧ 0 < δ_inj ∧ δ_inj ≤ 1 / 4 ∧
      (∀ z : Euc4, ‖euc4FstCLM z‖ < 11 / 16 →
        C_out.disc.extMap z = C.disc.extMap (spOutA_flipW1_4D (spOutA_thinCl z))) ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C_out.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed
          (spOutA_ext ε (handleToEuc4 (spOutA_qThin p)))) ∧
      (∀ u : ClosedD2, ‖(u : Euc 2)‖ ≤ 25 / 32 → C_out.disc.core u = C.disc.core u) ∧
      Set.InjOn C_out.disc.framing
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.2 : Euc 2)‖ ≤ δ_inj} ∧
      (∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        C_out.disc.framing p ∈ (Qv.Q.cornerChart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2) ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_outer12) ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (25 / 32 : ℝ) < ‖(p.1 : Euc 2)‖})
        Z_outer25 ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
        (Set.range (Qv.Q.torusPuncture k).framing) ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening ∧
      Disjoint (C_out.disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
  classical
  let bA := preparedCapBoundary (Qv.Q.transverseSurface k)
    (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))
  let ch := OpenChart4D_A4.ofSmoothChart4D (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
  have hInj4 := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hpos_cpt : IsCompact spOutA_modelBodyPosZ3 :=
    swarmModelStage.toThickened.isCompact_thickening.inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous)
  have hcont3 : ContinuousOn (Qv.Q.cornerChart k).chart.scaledEmbed (Metric.closedBall (0 : Euc4) 3) :=
    ch.smooth_on.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (3 : ℝ) < 4))
  let K_ref1 : Set Euc4 :=
    spOutA_modelBodyPosZ3 ∪
    swarmModelMeridianA.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}
  have hK1_cpt : IsCompact K_ref1 :=
    hpos_cpt.union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        swarmModelMeridianA.framing.continuous)
  let K_ref2 : Set Euc4 :=
    spOutA_modelBodyPosZ3 ∪
    swarmModelMeridianA.framing '' {q : StandardHandle | (5 / 8 : ℝ) ≤ ‖(q.1 : Euc 2)‖}
  have hK2_cpt : IsCompact K_ref2 :=
    hpos_cpt.union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        swarmModelMeridianA.framing.continuous)
  let Z_all1 : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_outer12
  have hZ1_cl : IsClosed Z_all1 := (SwarmV5Geom.v5geom_isClosed_stage3WhitneyObstacle Qv.Q.S).union hZ12_cl
  let F_pre1 : Set Euc4 :=
    Metric.closedBall (0 : Euc4) 3 ∩ (Qv.Q.cornerChart k).chart.scaledEmbed ⁻¹' Z_all1
  have hF1_cl : IsClosed F_pre1 := hcont3.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hZ1_cl
  let F_pre2 : Set Euc4 :=
    Metric.closedBall (0 : Euc4) 3 ∩ (Qv.Q.cornerChart k).chart.scaledEmbed ⁻¹' Z_outer25
  have hF2_cl : IsClosed F_pre2 := hcont3.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hZ25_cl
  have hK1_disj : Disjoint K_ref1 F_pre1 := by
    rw [Set.disjoint_left]; rintro z hz ⟨_, hzZ⟩
    rcases hz with hB | ⟨q, hq_half, rfl⟩
    · rcases hzZ with hObs | hEx
      · have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed z ∈ (Qv.Q.transverseSurface k).body.thickening := by
          rw [hLift.body_thickening_eq k]; exact ⟨z, hB.1, rfl⟩
        exact Set.disjoint_left.mp (Qv.Q.transverseSurface k).body.disjoint_K hmem hObs
      · exact Set.disjoint_left.mp hZ12_body ⟨z, hB, rfl⟩ hEx
    · have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianA.framing q) = C.disc.framing q :=
        (hColA q hq_half).symm
      rcases hzZ with hObs | hEx
      · rw [hmem] at hObs; exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hObs
      · rw [hmem] at hEx; exact Set.disjoint_left.mp hZ12_col ⟨q, hq_half, rfl⟩ hEx
  have hK2_disj : Disjoint K_ref2 F_pre2 := by
    rw [Set.disjoint_left]; rintro z hz ⟨_, hzZ⟩
    rcases hz with hB | ⟨q, hq58, rfl⟩
    · exact Set.disjoint_left.mp hZ25_body ⟨z, hB, rfl⟩ hzZ
    · exact Set.disjoint_left.mp hZ25_col ⟨swarmModelMeridianA.framing q, ⟨q, hq58, rfl⟩, rfl⟩ hzZ
  obtain ⟨ε₁, hε₁0, _, hε₁_avoid⟩ := swarmP1AF3_S1_exists_eps_avoid_closed hK1_cpt hF1_cl hK1_disj
  obtain ⟨ε₂, hε₂0, _, hε₂_avoid⟩ := swarmP1AF3_S1_exists_eps_avoid_closed hK2_cpt hF2_cl hK2_disj
  let ε : ℝ := min (min ε₁ ε₂) (1 / 256)
  have hε0 : 0 < ε := lt_min (lt_min hε₁0 hε₂0) (by norm_num)
  have hε256 : ε ≤ 1 / 256 := min_le_right _ _
  have hε1 : ε ≤ 1 / 128 := by linarith
  obtain ⟨δ_inj, hδ0, hδ4, hδ_inj⟩ := swarmP1AF3_S1_spOutA_ext_thin_injOn_nbhd hε0 hε1
  have hBall3 : Metric.ball (0 : Euc4) 3 ⊆ ch.dom := Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4)
  have hBall2 : Metric.ball (0 : Euc4) 2 ⊆ ch.dom := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
  have hext_cd := s1_spOutA_spliceExtMap_contMDiff C ch hBall3 hε0 hε1 hColA
  have hBij := s1_spOutA_spliceExtMap_bij C ch hBall2 hε0 hε1 hColA
  have hExt_outer := swarmP1AF3_S1_spOutA_spliceExtMap_outer_handle C ch hε0 hε1 hColA
  have hOuter_avoid_Z1 : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) Z_all1 := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    dsimp only at hZ; rw [hExt_outer p hp] at hZ
    obtain ⟨z₀, hz₀, hdist⟩ := spOutA_ext_near_posZ3_or_meridianA hε0 hε256 (spOutA_qThin p) hp
    have hmem3 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 3 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    exact hε₁_avoid z₀ hz₀ _ (hdist.trans ((min_le_left _ _).trans (min_le_left _ _))) ⟨hmem3, hZ⟩
  have hOuter_avoid_Z2 : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ''
        {p : StandardHandle | (25 / 32 : ℝ) < ‖(p.1 : Euc 2)‖}) Z_outer25 := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    have hp' : (25 / 32 : ℝ) < ‖(p.1 : Euc 2)‖ := hp
    dsimp only at hZ; rw [hExt_outer p (by linarith)] at hZ
    obtain ⟨z₀, hz₀, hdist⟩ := swarmP1AF3_S1_spOutA_ext_near_5_8 hε0 hε256 (spOutA_qThin p) hp'
    have hmem3 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 3 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    exact hε₂_avoid z₀ hz₀ _ (hdist.trans ((min_le_left _ _).trans (min_le_right _ _))) ⟨hmem3, hZ⟩
  have hInner_in_C (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2) :
      spOutA_spliceExtMap C ch ε (handleToEuc4 p) ∈ Set.range C.disc.framing := by
    rw [swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
      (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1 : Euc 2)‖ < 11 / 16)),
      spOutA_thinCl_handle p]
    let qf : StandardHandle :=
      (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
        rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
    have hf_eq : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p)) = handleToEuc4 qf := by
      simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hf_eq, C.disc.extMap_eq qf]; exact ⟨qf, rfl⟩
  have hDisj_K : Disjoint (Set.range (fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)))
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hOuter_avoid_Z1 ⟨p, hp, rfl⟩ (Or.inl hK)
    · push Not at hp; exact Set.disjoint_left.mp C.disc.disjoint_K (hInner_in_C p hp.le) hK
  have hBdry_eq : ∀ p : attachingRegion, spOutA_spliceExtMap C ch ε (handleToEuc4 p.1) = bA.map p := by
    intro p
    have hnorm : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    rw [hExt_outer p.1 (by rw [hnorm]; norm_num)]
    have hq_eq : spOutA_qThin p.1 = p.1 := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change spOutA_lambda ‖(p.1.1 : Euc 2)‖ • (p.1.2 : Euc 2) = (p.1.2 : Euc 2)
      rw [hnorm, spOutA_lambda_eq_one (by norm_num), one_smul]
    rw [hq_eq, spOutA_ext_eq_boundary ε (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hnorm)]
    have h1 := hColA p.1 (by rw [hnorm]; norm_num)
    rw [C.disc.agrees_boundary p] at h1; exact h1.symm
  have hOuter_open_disj_body : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.1 : Euc 2) ∈ OpenD2})
      (Qv.Q.transverseSurface k).body.thickening := by
    rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hy
    dsimp only at hy; rw [hExt_outer p hp_half, hLift.body_thickening_eq k] at hy
    rcases hy with ⟨z, hz, hEq⟩
    have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelStage_thickening_subset_ball2 hz))
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    have hzeq := hInj4 hz4 hp4 hEq
    have hle := SwarmV5.swarm_oblig2B_modelStage_thickening_norm_sq_le (hzeq ▸ hz)
    have hgt := spOutA_ext_open_norm_sq_gt hε0 hε1 (spOutA_qThin p) (mem_ball_zero_iff.mp hp_open)
    linarith
  have hOuter_disj_punc : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
      (Set.range (Qv.Q.torusPuncture k).framing) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_half, rfl⟩ ⟨qP, hEq⟩
    dsimp only at hEq; rw [hExt_outer p hp_half, hLift.puncture_framing_eq k qP] at hEq
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    have hq4 : swarmModelPuncture.framing qP ∈ Metric.closedBall (0 : Euc4) 4 := by
      have htub := swarmModelPuncture_framing_subset_tubNhd ⟨qP, rfl⟩
      rw [mem_closedBall_zero_iff]
      set zP := swarmModelPuncture.framing qP
      have h1 : (Real.sqrt (zP 0 ^ 2 + zP 1 ^ 2) - 1) ^ 2 +
          (Real.sqrt (zP 2 ^ 2 + zP 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        simpa [DiffTop.cliffordTubularNhd] using htub
      have hs1 : Real.sqrt (zP 0 ^ 2 + zP 1 ^ 2) < 3 / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (zP 2 ^ 2 + zP 3 ^ 2) - 1)]
      have hs2 : Real.sqrt (zP 2 ^ 2 + zP 3 ^ 2) < 3 / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (zP 0 ^ 2 + zP 1 ^ 2) - 1)]
      have hsq1 : zP 0 ^ 2 + zP 1 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ zP 0 ^ 2 + zP 1 ^ 2)]
        nlinarith [Real.sqrt_nonneg (zP 0 ^ 2 + zP 1 ^ 2)]
      have hsq2 : zP 2 ^ 2 + zP 3 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ zP 2 ^ 2 + zP 3 ^ 2)]
        nlinarith [Real.sqrt_nonneg (zP 2 ^ 2 + zP 3 ^ 2)]
      have hzn : ‖zP‖ ^ 2 = zP 0 ^ 2 + zP 1 ^ 2 + zP 2 ^ 2 + zP 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg zP]
    have hzeq := hInj4 hq4 hp4 hEq
    have hpos := (spOutA_ext_snd_pos hε0 hε1 (spOutA_qThin p)).1
    have hneg := (swarmModelPuncture_framing_neg qP).2
    rw [hzeq] at hneg; linarith
  have hOpen_disj_bdy : Disjoint
      ((fun p : StandardHandle => spOutA_spliceExtMap C ch ε (handleToEuc4 p)) '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range bA.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp_open, rfl⟩ hb
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · exact Set.disjoint_left.mp hOuter_open_disj_body ⟨p, ⟨hp, hp_open⟩, rfl⟩
        ((Qv.Q.transverseSurface k).body.basisA_subset ((0 : Fin 1).cast (Qv.Q.genus_one k).symm) hb)
    · push Not at hp; dsimp only at hb
      rw [swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
        (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(p.1 : Euc 2)‖ < 11 / 16)),
        spOutA_thinCl_handle p] at hb
      let qf : StandardHandle :=
        (p.1, ⟨spOutA_flipW1 (spOutA_qThin p).2.1, by
          rw [mem_closedBall_zero_iff, spOutA_flipW1_norm]; exact mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2⟩)
      have hf_eq : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p)) = handleToEuc4 qf := by
        simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, qf, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hmem : C.disc.extMap (spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin p))) ∈
          C.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} := by
        rw [hf_eq, C.disc.extMap_eq qf]; exact ⟨qf, hp_open, rfl⟩
      exact Set.disjoint_left.mp C.open_disj_bdy hmem hb
  let C_out : SmoothCap4D bA :=
    { disc :=
        { framing := ⟨fun p => spOutA_spliceExtMap C ch ε (handleToEuc4 p),
            hext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := hBdry_eq
          disjoint_K := hDisj_K
          locally_injective := locally_injective_of_bij_fderiv_disc hext_cd hBij
          extMap := spOutA_spliceExtMap C ch ε
          contMDiff_extMap := hext_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hBij
      open_disj_bdy := hOpen_disj_bdy }
  refine ⟨C_out, ε, δ_inj, hε0, hε256, hδ0, hδ4, ?_, hExt_outer, ?_, ?_, ?_,
    hOuter_avoid_Z1, hOuter_avoid_Z2, hOuter_disj_punc, hOuter_open_disj_body, ?_⟩
  · intro z hz; exact swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA hz
  · intro u hu
    by_cases h12 : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
    · let p₀ : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      change spOutA_spliceExtMap C ch ε (handleToEuc4 p₀) = C.disc.framing p₀
      rw [hExt_outer p₀ h12, hColA p₀ h12]
      have hth : spOutA_qThin p₀ = p₀ := Prod.ext rfl (Subtype.ext (smul_zero _))
      rw [hth, spOutA_ext_eq_inner ε (by simpa [p₀, handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using hu)]
      exact congrArg (Qv.Q.cornerChart k).chart.scaledEmbed (by
        simp [swarmModelMeridianA, p₀, handleToEuc4, euc4FstCLM, euc4SndCLM,
          euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1_zero])
    · push Not at h12
      change spOutA_spliceExtMap C ch ε (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
      rw [swarmP1AF3_S1_spOutA_spliceExtMap_eq_in C ch hε0 hε1 hColA
        (by simpa [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using (by linarith : ‖(u : Euc 2)‖ < 11 / 16)),
        spOutA_thinCl_handle (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
      have hz : spOutA_flipW1_4D (handleToEuc4 (spOutA_qThin (u, ⟨0, mem_closedBall_self zero_le_one⟩))) =
          handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        simp [spOutA_flipW1_4D, handleToEuc4, spOutA_qThin, euc4FstCLM, euc4SndCLM,
          euc4ToEuc2Prod_euc2ProdToEuc4, spOutA_flipW1_zero]
      rw [hz, C.disc.extMap_eq]; rfl
  · intro p hp q hq hEq
    change spOutA_spliceExtMap C ch ε (handleToEuc4 p) =
      spOutA_spliceExtMap C ch ε (handleToEuc4 q) at hEq
    rw [hExt_outer p hp.1, hExt_outer q hq.1] at hEq
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    have hq4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin q)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin q)))
    exact hδ_inj hp hq (hInj4 hp4 hq4 hEq)
  · intro p hp
    change spOutA_spliceExtMap C ch ε (handleToEuc4 p) ∈ _
    rw [hExt_outer p hp]
    exact ⟨spOutA_ext ε (handleToEuc4 (spOutA_qThin p)), spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p), rfl⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, ⟨hp_half, hp_open⟩, rfl⟩ hEx
    change spOutA_spliceExtMap C ch ε (handleToEuc4 p) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k at hEx
    rw [hExt_outer p hp_half] at hEx
    have hp4 : spOutA_ext ε (handleToEuc4 (spOutA_qThin p)) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (spOutA_ext_mem_ball2 hε0 hε1 (spOutA_qThin p)))
    rcases hEx with ⟨u, hu_neck, hEq⟩ | ⟨_, ⟨q, _, rfl⟩, hEq⟩
    · rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu_neck with hB | ⟨qP, hP⟩
      · have hz4 : swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
            (swarmModelStage_thickening_subset_ball2 hB))
        have hzeq := hInj4 hz4 hp4 hEq
        have hle := SwarmV5.swarm_oblig2B_modelStage_thickening_norm_sq_le (hzeq ▸ hB)
        have hgt := spOutA_ext_open_norm_sq_gt hε0 hε1 (spOutA_qThin p) (mem_ball_zero_iff.mp hp_open)
        linarith
      · exact Set.disjoint_left.mp hOuter_disj_punc ⟨p, hp_half, rfl⟩
          ⟨qP, by
            rw [hLift.puncture_framing_eq k qP, hP]
            exact hEq.trans (hExt_outer p hp_half).symm⟩
    · have hq4 : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
      have hzeq := hInj4 hq4 hp4 hEq
      have hlt := swarmModelMeridianB_snd_norm_lt_one q
      have hβ : |((spOutA_qThin p).2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
        have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((spOutA_qThin p).2 : Euc 2) 1).trans
          (mem_closedBall_zero_iff.mp (spOutA_qThin p).2.2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hgt : 1 < ‖euc4SndCLM (spOutA_ext ε (handleToEuc4 (spOutA_qThin p)))‖ := by
        rw [(spOutA_ext_norms hε0 hε1 (spOutA_qThin p)).2]
        exact (spOutA_R1_R2_pos hε0 hε1 (norm_nonneg _) (mem_closedBall_zero_iff.mp (spOutA_qThin p).1.2) hβ).2.1
      rw [hzeq] at hlt
      change ‖euc4SndCLM (spOutA_ext ε (handleToEuc4 (spOutA_qThin p)))‖ < 1 at hlt
      linarith

end V5OutwardSplice

#print axioms swarmP1AF3_S1_exists_eps_avoid_closed
#print axioms swarmP1AF3_S1_rebend_capA_outward_v5

end Poincare4DModern.Core
