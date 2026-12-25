import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

set_option maxHeartbeats 1200000 in
/-- Local annular radial clearing, preserving the carrier and all
static closed obstacles. The swept support is confined to the
localized full-signature patch rather than an entire radial sector. -/
theorem cdx24P2_cliffRadPush_clear_compactGuard_one
    (C : SmoothChart4D M K) (hR4 : 4 * C.scale < C.radius)
    {T : Set (Euc4 × ℝ × ℝ)} (hT : IsClosed T) {ε_r : ℝ}
    (hε0 : 0 < ε_r) (hε16 : cliffR0 + 2 * ε_r ≤ 1 / 16)
    (hεR : ε_r ≤ cliffR0 / 2)
    {K_out U_shell : Set M} (hKout_cl : IsClosed K_out) (hU_open : IsOpen U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid_out : Disjoint (f '' parabLens2D) K_out)
    (hf_avoid_car : Disjoint (f '' parabLens2D) (C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2}))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hBout_avoid_out : Disjoint (C.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0 + 4 * ε_r) T) K_out)
    (hBout_avoid_bdry : Disjoint (C.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0 + 4 * ε_r) T)
      (f '' parabLensBdry2D))
    (hBout_shell : C.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0 + 4 * ε_r) T ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_out ∪ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} ∪
          C.scaledEmbed '' cdx24P2RadialSetPatch (cliffR0 + ε_r) T) ∧
      f' '' parabLens2D ⊆ U_shell := by
  let B_box : Set Euc4 := cdx24P2RadialSetPatch (cliffR0 + ε_r) T
  by_cases hBne : B_box.Nonempty
  · let lam : ℝ := (cliffR0 + 2 * ε_r) / cliffR0
    have hlam_gt1 : 1 < lam := by
      dsimp only [lam]; rw [one_lt_div cliffR0_pos]; linarith
    have hlam_le3 : lam ≤ 3 := by
      dsimp only [lam]; rw [div_le_iff₀ cliffR0_pos]
      have hsq : (1 / 16 : ℝ) ^ 2 < (3 * cliffR0) ^ 2 := by rw [mul_pow, cliffR0_sq]; norm_num
      have h3 : (1 / 16 : ℝ) < 3 * cliffR0 := by nlinarith [cliffR0_pos]
      linarith
    let s : ℝ := Real.log lam
    have hs0 : 0 < s := Real.log_pos hlam_gt1
    have hexp_s : Real.exp s = lam := Real.exp_log (by linarith)
    have hs3 : Real.exp s ≤ 3 := hexp_s.symm ▸ hlam_le3
    have hrmax0 : 0 ≤ cliffR0 + ε_r := by linarith [cliffR0_pos]
    have hrmax12 : cliffR0 + ε_r < 1 / 12 := by linarith
    have hBbox_cpt : IsCompact B_box :=
      cdx24P2_radialSetPatch_compact hrmax0 hrmax12.le hT
    let K_guard : Set M := K_out ∪ f '' parabLensBdry2D
    have hBdry_cpt : IsCompact (f '' parabLensBdry2D) :=
      sub24_isCompact_parabLensBdry2D.image_of_continuousOn
        (hf_cont.mono sub24_parabLensBdry2D_subset_parabLens2D)
    have hKguard_cl : IsClosed K_guard := hKout_cl.union hBdry_cpt.isClosed
    let U_good : Set M := K_guardᶜ ∩ U_shell
    have hUgood_open : IsOpen U_good := hKguard_cl.isOpen_compl.inter hU_open
    let V_12 : Set Euc4 := {z : Euc4 | cliffRhoSq z < (1 / 12 : ℝ) ^ 2}
    have hV12_open : IsOpen V_12 := isOpen_lt continuous_cliffRhoSq continuous_const
    have hV12_nz : ∀ z ∈ V_12, euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0 := fun z hz => by
      obtain ⟨h1, h2⟩ := sub24_cliffRhoSq_coord_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) hz.le
      exact ⟨norm_pos_iff.mp (by linarith [(abs_le.mp h1).1]),
        norm_pos_iff.mp (by linarith [(abs_le.mp h2).1])⟩
    let F_push : ℝ × Euc4 → M := fun p => C.scaledEmbed (sub24CliffordRadPush p.1 p.2)
    have hPush_b4 : ∀ p ∈ Set.Ioo (-1 : ℝ) (s + 1) ×ˢ V_12,
        Real.exp p.1 ≤ 3 → 0 ≤ p.1 → sub24CliffordRadPush p.1 p.2 ∈ Metric.ball (0 : Euc4) 4 := by
      rintro ⟨t, z⟩ ⟨_, hz⟩ het ht0
      have hrho : cliffRhoSq (sub24CliffordRadPush t z) ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [sub24_cliffordRadPush_cliffRhoSq hz.le ht0 het, show (2 : ℝ) * t = t + t by ring,
          Real.exp_add]
        have hesq : Real.exp t * Real.exp t ≤ 9 := by nlinarith [Real.exp_pos t]
        have hzle : cliffRhoSq z ≤ 1 / 144 := by
          have hz' : cliffRhoSq z < (1 / 12 : ℝ) ^ 2 := hz
          linarith
        have hnn := cliffRhoSq_nonneg z
        nlinarith
      exact Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) le_rfl hrho).2.2.2.2
    let U_dom : Set (ℝ × Euc4) :=
      {p : ℝ × Euc4 | p.2 ∈ V_12 ∧ sub24CliffordRadPush p.1 p.2 ∈ Metric.ball (0 : Euc4) 4}
    have hPush_cont : ContinuousOn (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2) (Set.univ ×ˢ V_12) :=
      sub24_cliffordRadPush_continuousOn.mono (Set.prod_mono Subset.rfl hV12_nz)
    have hUdom_open : IsOpen U_dom := by
      have hEq : U_dom = (Set.univ ×ˢ V_12) ∩ (fun p : ℝ × Euc4 => sub24CliffordRadPush p.1 p.2) ⁻¹'
          Metric.ball (0 : Euc4) 4 := by ext p; simp [U_dom]
      rw [hEq]
      exact hPush_cont.isOpen_inter_preimage (isOpen_univ.prod hV12_open) Metric.isOpen_ball
    have hFpush_cont : ContinuousOn F_push U_dom :=
      ((C.scaledEmbed_continuousOn hR4.le).mono Metric.ball_subset_closedBall).comp
        (hPush_cont.mono (by exact fun _ hp => ⟨trivial, hp.1⟩)) (fun _ hp => hp.2)
    let W_prod : Set (ℝ × Euc4) := U_dom ∩ F_push ⁻¹' U_good
    have hWprod_open : IsOpen W_prod := hFpush_cont.isOpen_inter_preimage hUdom_open hUgood_open
    have hSub_Wprod : Set.Icc (0 : ℝ) s ×ˢ B_box ⊆ W_prod := by
      rintro ⟨t, z⟩ ⟨⟨ht0, hts⟩, hzB⟩
      have hzV : z ∈ V_12 := by
        change cliffRhoSq z < (1 / 12 : ℝ) ^ 2
        have h1 := hzB.2.1
        nlinarith
      have het3 : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
      have hmem_out : sub24CliffordRadPush t z ∈ cdx24P2RadialSetPatch (cliffR0 + 4 * ε_r) T := by
        have h := cdx24P2_radialSetPatch_push hrmax0 hrmax12.le ht0 het3
          (hexp_s ▸ Real.exp_le_exp.mpr hts) hzB
        have hle : lam * (cliffR0 + ε_r) ≤ cliffR0 + 4 * ε_r := by
          dsimp [lam]
          rw [div_mul_eq_mul_div, div_le_iff₀ cliffR0_pos]
          nlinarith
        exact ⟨h.1,h.2.1.trans (by nlinarith [show 0 ≤ lam * (cliffR0 + ε_r) by positivity]),h.2.2⟩
      refine ⟨⟨hzV, hPush_b4 (t, z) ⟨⟨by linarith, by linarith⟩, hzV⟩ het3 ht0⟩, ?_, ?_⟩
      · rintro (hKo | hBd)
        · exact Set.disjoint_left.mp hBout_avoid_out ⟨_, hmem_out, rfl⟩ hKo
        · exact Set.disjoint_left.mp hBout_avoid_bdry ⟨_, hmem_out, rfl⟩ hBd
      · exact hBout_shell ⟨_, hmem_out, rfl⟩
    obtain ⟨V_t, V_z, _, hVz_open, hIt_Vt, hB_Vz, hProd_sub⟩ :=
      generalized_tube_lemma isCompact_Icc hBbox_cpt hWprod_open hSub_Wprod
    obtain ⟨η, hη0, hη_sub⟩ := hBbox_cpt.exists_thickening_subset_open hVz_open hB_Vz
    have hWmem : ∀ t : ℝ, 0 ≤ t → t ≤ s → ∀ z ∈ Metric.thickening η B_box, (t, z) ∈ W_prod :=
      fun t ht0 hts z hz => hProd_sub (Set.mk_mem_prod (hIt_Vt ⟨ht0, hts⟩) (hη_sub hz))
    have hTh_V12 : Metric.thickening η B_box ⊆ V_12 := fun z hz =>
      (hWmem 0 le_rfl hs0.le z hz).1.1
    have hTh_b4 : Metric.thickening η B_box ⊆ Metric.ball (0 : Euc4) 4 := fun z hz =>
      Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (cliffRhoSq_lt_bounds (by norm_num : (0 : ℝ) ≤ 1 / 12) (by norm_num) (hTh_V12 hz).le).2.2.2.2
    let U_M : Set M := C.scaledEmbed '' Metric.thickening η B_box
    have hUM_open : IsOpen U_M := isOpen_scaledEmbed_image hR4 Metric.isOpen_thickening hTh_b4
    have hHalf_sub : Metric.cthickening (η / 2) B_box ⊆ Metric.thickening η B_box :=
      Metric.cthickening_subset_thickening' hη0 (half_lt_self hη0) B_box
    let K_half : Set M := C.scaledEmbed '' Metric.cthickening (η / 2) B_box
    have hKhalf_cl : IsClosed K_half :=
      (hBbox_cpt.cthickening.image_of_continuousOn
        ((C.scaledEmbed_continuousOn hR4.le).mono
          (hHalf_sub.trans (hTh_b4.trans Metric.ball_subset_closedBall)))).isClosed
    let cInv : M → Euc4 := fun y => C.scale⁻¹ • (C.e y - C.center)
    have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
      dsimp only [cInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
      have hbw : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp hz
        nlinarith [C.scale_pos]
      rw [C.e.right_inv (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw)),
        add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
    have hUM_src : U_M ⊆ C.e.source := by
      rintro _ ⟨z, hz, rfl⟩
      have hbw : C.center + C.scale • z ∈ Metric.ball C.center C.radius := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        have h4 : ‖z‖ < 4 := mem_ball_zero_iff.mp (hTh_b4 hz)
        nlinarith [C.scale_pos]
      exact C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall hbw))
    have hcInv_cont : ContinuousOn cInv U_M :=
      ((C.e.continuousOn.mono hUM_src).sub continuousOn_const).const_smul C.scale⁻¹
    let ψ : Euc4 → ℝ := fun z => max 0 (min 1 (1 - Metric.infDist z B_box / (η / 2)))
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub ((Metric.continuous_infDist_pt B_box).div_const (η / 2))))
    have hψ_bounds : ∀ z : Euc4, 0 ≤ ψ z ∧ ψ z ≤ 1 := fun z =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hψ_one : ∀ z ∈ B_box, ψ z = 1 := fun z hz => by
      dsimp only [ψ]
      rw [Metric.infDist_zero_of_mem hz, zero_div, sub_zero, min_self, max_eq_right zero_le_one]
    have hψ_zero : ∀ z : Euc4, z ∉ Metric.cthickening (η / 2) B_box → ψ z = 0 := fun z hz => by
      have hge : η / 2 ≤ Metric.infDist z B_box := by
        by_contra hlt; push Not at hlt
        have hmem : z ∈ Metric.thickening (η / 2) B_box :=
          (Metric.mem_thickening_iff_infDist_lt hBne).mpr hlt
        exact hz (Metric.thickening_subset_cthickening (η / 2) B_box hmem)
      have hdiv : 1 ≤ Metric.infDist z B_box / (η / 2) := (one_le_div (half_pos hη0)).mpr hge
      dsimp only [ψ]
      have hle0 : min 1 (1 - Metric.infDist z B_box / (η / 2)) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      exact max_eq_left hle0
    let G_M : M → M := fun y =>
      if y ∈ U_M then C.scaledEmbed (sub24CliffordRadPush (s * ψ (cInv y)) (cInv y)) else y
    have hGM_eq_id_compl : ∀ y ∈ K_halfᶜ, G_M y = y := fun y hy => by
      dsimp only [G_M]
      split_ifs with hU
      · rcases hU with ⟨z, hz, rfl⟩
        have hz_not : z ∉ Metric.cthickening (η / 2) B_box := fun h => hy ⟨z, h, rfl⟩
        rw [hcInv_left z (hTh_b4 hz), hψ_zero z hz_not, mul_zero,
          sub24_cliffordRadPush_zero (hTh_V12 hz).le]
      · rfl
    have hGM_cont : Continuous G_M := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hU : y ∈ U_M
      · have hOn : ContinuousOn G_M U_M := by
          have hEq : Set.EqOn G_M (fun x => F_push (s * ψ (cInv x), cInv x)) U_M := fun x hx => by
            simp [G_M, F_push, hx]
          refine (hFpush_cont.comp
            ((continuousOn_const.mul (hψ_cont.comp_continuousOn hcInv_cont)).prodMk hcInv_cont)
            ?_).congr hEq
          rintro _ ⟨z, hz, rfl⟩
          change (s * ψ (cInv (C.scaledEmbed z)), cInv (C.scaledEmbed z)) ∈ U_dom
          rw [hcInv_left z (hTh_b4 hz)]
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          exact (hWmem (s * ψ z) ht0 hts z hz).1
        exact hOn.continuousAt (hUM_open.mem_nhds hU)
      · have hyK : y ∈ K_halfᶜ := fun h => hU (Set.image_mono hHalf_sub h)
        have hOn : ContinuousOn G_M K_halfᶜ := continuousOn_id.congr hGM_eq_id_compl
        exact hOn.continuousAt (hKhalf_cl.isOpen_compl.mem_nhds hyK)
    refine ⟨G_M ∘ f, hGM_cont.comp_continuousOn hf_cont, ?_, ?_, ?_⟩
    · intro p hp
      change G_M (f p) = f p
      have hnotU : f p ∉ U_M := by
        rintro ⟨z, hz, hEq⟩
        have hG := (hWmem 0 le_rfl hs0.le z hz).2.1
        change F_push (0, z) ∉ K_guard at hG
        dsimp only [F_push] at hG
        rw [sub24_cliffordRadPush_zero (hTh_V12 hz).le, hEq] at hG
        exact hG (Or.inr ⟨p, hp, rfl⟩)
      simp [G_M, hnotU]
    · rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ ((hKo | hCar) | hBx)
      · change G_M (f p) ∈ K_out at hKo
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hKo
          simp only [hU', ↓reduceIte] at hKo
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hKo
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          exact (hWmem (s * ψ z) ht0 hts z hz).2.1 (Or.inl hKo)
        · dsimp only [G_M] at hKo; simp only [hU, ↓reduceIte] at hKo
          exact Set.disjoint_left.mp hf_avoid_out ⟨p, hp, rfl⟩ hKo
      · change G_M (f p) ∈ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} at hCar
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hCar
          simp only [hU', ↓reduceIte] at hCar
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hCar
          rcases hCar with ⟨w, hw_rho, hwEq⟩
          have hw_le : cliffRhoSq w ≤ cliffR0 ^ 2 := hw_rho
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          have het3 : Real.exp (s * ψ z) ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
          have hPush4 : sub24CliffordRadPush (s * ψ z) z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall
              (hWmem (s * ψ z) ht0 hts z hz).1.2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hw_rho).2.2.2.2)
          have hzw : sub24CliffordRadPush (s * ψ z) z = w :=
            C.scaledEmbed_injOn hR4.le hPush4 hw4 hwEq.symm
          have hz_gt : cliffR0 ^ 2 < cliffRhoSq z := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ ⟨z, hle, hEq⟩
          have he2 : 1 ≤ Real.exp (2 * (s * ψ z)) := Real.one_le_exp (by linarith)
          have hpush_rho : cliffRhoSq w = Real.exp (2 * (s * ψ z)) * cliffRhoSq z := by
            rw [← hzw, sub24_cliffordRadPush_cliffRhoSq (hTh_V12 hz).le ht0 het3]
          nlinarith [cliffRhoSq_nonneg z, hw_le]
        · dsimp only [G_M] at hCar; simp only [hU, ↓reduceIte] at hCar
          exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ hCar
      · change G_M (f p) ∈ C.scaledEmbed '' B_box at hBx
        by_cases hU : f p ∈ U_M
        · rcases hU with ⟨z, hz, hEq⟩
          have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
          dsimp only [G_M] at hBx
          simp only [hU', ↓reduceIte] at hBx
          rw [← hEq, hcInv_left z (hTh_b4 hz)] at hBx
          rcases hBx with ⟨w, hwB, hwEq⟩
          have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
          have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
          have het3 : Real.exp (s * ψ z) ≤ 3 := (Real.exp_le_exp.mpr hts).trans hs3
          have hPush4 : sub24CliffordRadPush (s * ψ z) z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall
              (hWmem (s * ψ z) ht0 hts z hz).1.2
          have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
              ((cliffRhoSq_lt_bounds hrmax0 (by linarith) hwB.2.1).2.2.2.2))
          have hzw : sub24CliffordRadPush (s * ψ z) z = w :=
            C.scaledEmbed_injOn hR4.le hPush4 hw4 hwEq.symm
          have hzB : z ∈ B_box :=
            cdx24P2_radialSetPatch_backward (by
              by_contra hn
              push Not at hn
              exact Set.disjoint_left.mp hf_avoid_car ⟨p,hp,rfl⟩ ⟨z,hn.le,hEq⟩)
              (hTh_V12 hz).le ht0 het3 (hzw.symm ▸ hwB)
          have hψ1 : ψ z = 1 := hψ_one z hzB
          have hz_gt : cliffR0 ^ 2 < cliffRhoSq z := by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hf_avoid_car ⟨p, hp, rfl⟩ ⟨z, hle, hEq⟩
          have hpush_rho : cliffRhoSq w = lam ^ 2 * cliffRhoSq z := by
            rw [← hzw, hψ1, mul_one,
              sub24_cliffordRadPush_cliffRhoSq (hTh_V12 hz).le hs0.le hs3,
              show (2 : ℝ) * s = s + s by ring, Real.exp_add, hexp_s, sq]
          have hlam_mul : lam ^ 2 * cliffR0 ^ 2 = (cliffR0 + 2 * ε_r) ^ 2 := by
            dsimp only [lam]; field_simp [cliffR0_pos.ne']
          have hlt_sq : (cliffR0 + ε_r) ^ 2 < (cliffR0 + 2 * ε_r) ^ 2 := by
            nlinarith [cliffR0_pos]
          have hgt_w : (cliffR0 + 2 * ε_r) ^ 2 < cliffRhoSq w := by
            rw [hpush_rho, ← hlam_mul]
            exact mul_lt_mul_of_pos_left hz_gt (sq_pos_of_pos (by linarith))
          linarith [hwB.2.1]
        · dsimp only [G_M] at hBx; simp only [hU, ↓reduceIte] at hBx
          exact hU (Set.image_mono (Metric.self_subset_thickening hη0 B_box) hBx)
    · rintro _ ⟨p, hp, rfl⟩
      change G_M (f p) ∈ U_shell
      by_cases hU : f p ∈ U_M
      · rcases hU with ⟨z, hz, hEq⟩
        have hU' : f p ∈ U_M := ⟨z, hz, hEq⟩
        dsimp only [G_M]
        simp only [hU', ↓reduceIte]
        rw [← hEq, hcInv_left z (hTh_b4 hz)]
        have ht0 : 0 ≤ s * ψ z := mul_nonneg hs0.le (hψ_bounds z).1
        have hts : s * ψ z ≤ s := mul_le_of_le_one_right hs0.le (hψ_bounds z).2
        exact (hWmem (s * ψ z) ht0 hts z hz).2.2
      · dsimp only [G_M]; simp only [hU, ↓reduceIte]; exact hf_shell ⟨p, hp, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hBne
    refine ⟨f, hf_cont, fun _ _ => rfl, ?_, hf_shell⟩
    change Disjoint (f '' parabLens2D)
      (K_out ∪ C.scaledEmbed '' {z : Euc4 | cliffRhoSq z ≤ cliffR0 ^ 2} ∪ C.scaledEmbed '' B_box)
    rw [hBne, Set.image_empty, Set.union_empty]
    exact hf_avoid_out.union_right hf_avoid_car


#print axioms cdx24P2_cliffRadPush_clear_compactGuard_one
end Poincare4DModern.Core
