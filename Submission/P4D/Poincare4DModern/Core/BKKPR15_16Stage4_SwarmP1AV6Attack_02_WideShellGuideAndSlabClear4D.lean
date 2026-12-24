import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02A_ScaleAndGuideRoute4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02B_CupRetractModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `v6` Positive Repairs — Module 02: Unconditional Continuous `Slab(k)` Retraction
(`BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D`)

Re-exports `02A` (double-`chain3` scale budget, repaired non-vacuous guide-chart route constructors
fixing Obs 9A, punctured-envelope Round-2 closer fixing Obs 9D) and proves unconditional continuous
5-face cup retraction clearing ALL 3D `v6attack_capBOuterSlab Qv k` (zero smooth/Lipschitz
regularity, zero new `Extra` field, preserving `BoundaryS1`, `bodyObstacle_v4`, Whitney cores,
full outer collars, all `swarmLiftParTorus`, and `HasControlDiameter`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SlabClearGlobal

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Single-Label Continuous `Slab(k)` Retraction (ZERO Regularity Assumption!)**:
Pushes ANY raw continuous disc `D : C(ClosedD2, M)` (even space-filling!) off the 3D outer slab
`v6attack_capBOuterSlab Qv k` while fixing `BoundaryS1` verbatim, avoiding any closed `Z_obs`
disjoint from `Slab(k) \ Body_k.thickening` (containing `Body_k.thickening`), and moving points
ONLY inside `(Qv.Q.cornerChart k).chart.imgBall`. -/
theorem v6attack_disc_clear_single_slab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (k : Qv.Q.S.κ) {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hBody_sub : (Qv.Q.transverseSurface k).body.thickening ⊆ Z_obs)
    (hSlab_obs : Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening) Z_obs)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) Z_obs)
    (hD_bdry : Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
      (v6attack_capBOuterSlab Qv k)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      Disjoint (Set.range D') (v6attack_capBOuterSlab Qv k) ∧
      Disjoint (Set.range D') Z_obs ∧
      (∀ x : ClosedD2, D' x = D x ∨
        (D x ∈ (Qv.Q.cornerChart k).chart.imgBall ∧ D' x ∈ (Qv.Q.cornerChart k).chart.imgBall)) := by
  classical
  let ch := (Qv.Q.cornerChart k).chart
  have hsc4 : 4 * ch.scale ≤ ch.radius := (Qv.Q.cornerChart k).scale_four.le
  have hsc_lt : 4 * ch.scale < ch.radius := (Qv.Q.cornerChart k).scale_four
  have hch_cont : ContinuousOn ch.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    ch.scaledEmbed_continuousOn hsc4
  have hch_inj : Set.InjOn ch.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    ch.scaledEmbed_injOn hsc4
  have hSlab_eq : v6attack_capBOuterSlab Qv k = ch.scaledEmbed '' modelSlabBSet := by
    unfold v6attack_capBOuterSlab; rw [v6attack_modelSlabB_eq]
  have hB3_sub4 : Metric.ball (0 : Euc4) 3 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hB3_sub_rad : Metric.ball (0 : Euc4) 3 ⊆ Metric.ball (0 : Euc4) (ch.radius / ch.scale) :=
    Metric.ball_subset_ball (by
      have := (lt_div_iff₀ ch.scale_pos).mpr hsc_lt; linarith)
  have hmem_imgBall : ∀ z ∈ Metric.ball (0 : Euc4) 3, ch.scaledEmbed z ∈ ch.imgBall := fun z hz =>
    ⟨ch.scaledAffine z, Metric.ball_subset_closedBall (ch.scaledAffine_mem_ball_of_mem_ball (hB3_sub_rad hz)), rfl⟩
  have hmem_src : ∀ z ∈ Metric.ball (0 : Euc4) 3, ch.scaledEmbed z ∈ ch.e.source := fun z hz =>
    ch.e.map_target (ch.closedBall_subset_target (Metric.ball_subset_closedBall
      (ch.scaledAffine_mem_ball_of_mem_ball (hB3_sub_rad hz))))
  let invCh : M → Euc4 := fun y => ch.scaledAffineHomeo.symm (ch.e y)
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 3, invCh (ch.scaledEmbed z) = z := fun z hz => by
    dsimp only [invCh, SmoothChart4D.scaledEmbed]
    rw [ch.e.right_inv (ch.closedBall_subset_target (Metric.ball_subset_closedBall
      (ch.scaledAffine_mem_ball_of_mem_ball (hB3_sub_rad hz))))]
    exact ch.scaledAffineHomeo.symm_apply_apply z
  have hinv_cont : ContinuousOn invCh ch.e.source :=
    ch.scaledAffineHomeo.symm.continuous.comp_continuousOn ch.e.continuousOn_toFun
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hD_cl : IsClosed (Set.range D) := (isCompact_range D.continuous).isClosed
  have hBdry_cl : IsClosed (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z))) :=
    (isCompact_range (D.continuous.comp
      (continuous_subtype_val.subtype_mk fun z : BoundaryS1 => sphere_subset_closedBall z.2))).isClosed
  have hMS_sub3 : modelSlabBSet ⊆ Metric.ball (0 : Euc4) 3 := fun z hz =>
    slabCollar_subset_ball3 (b := 63 / 64) (ε := 1 / 128) (le_refl _) (le_refl _)
      ⟨hz.2.1, ⟨by linarith [hz.1], by linarith [hz.1]⟩,
       ⟨by linarith [hz.2.2.1.1], by linarith [hz.2.2.1.2]⟩,
       ⟨by linarith [hz.2.2.2.1], hz.2.2.2.2⟩⟩
  have hMS_cpt : IsCompact modelSlabBSet := by
    rw [← v6attack_modelSlabB_eq]
    refine ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact.image
      swarmModelMeridianB.framing.continuous
  let S_hit : Set Euc4 := modelSlabBSet ∩ ch.scaledEmbed ⁻¹' Set.range D
  by_cases hHit_ne : S_hit.Nonempty
  · have hShit_cpt : IsCompact S_hit :=
      hMS_cpt.of_isClosed_subset
        ((hch_cont.mono (hMS_sub3.trans hB3_sub4)).preimage_isClosed_of_isClosed hMS_cpt.isClosed hD_cl)
        inter_subset_left
    obtain ⟨z_m, hzm, hzm_max⟩ := hShit_cpt.exists_isMaxOn hHit_ne euc4SndCLM.continuous.norm.continuousOn
    have hzm_lt : ‖euc4SndCLM z_m‖ < 63 / 64 := by
      refine lt_of_le_of_ne hzm.1.2.2.2.2 fun heq => ?_
      have hzm_mem := v6attack_modelSlabB_eq.symm ▸ hzm.1
      rcases hzm_mem with ⟨p, ⟨_, hp_w1⟩, hpeq⟩
      have hup : ‖(p.1 : Euc 2)‖ = 1 := by
        have hns : ‖euc4SndCLM (swarmModelMeridianB.framing p)‖ = (63 / 64) * ‖(p.1 : Euc 2)‖ := by
          have hs : euc4SndCLM (swarmModelMeridianB.framing p) =
              (63 / 64 : ℝ) • swarmDiskShift2D (-(p.1 : Euc 2)) := by
            change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p)) = _
            unfold swarmMeridianBExt
            simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
              AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hp_w1, zero_div, Real.cos_zero, Real.sin_zero]
            congr 1; norm_num
          rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num), norm_swarmDiskShift2D, norm_neg]
        rw [hpeq, heq] at hns; linarith
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hup⟩
      have hbody : ch.scaledEmbed z_m ∈ (Qv.Q.transverseSurface k).body.thickening := by
        rw [hLift.body_thickening_eq k]
        refine ⟨z_m, ?_, rfl⟩
        rw [← hpeq]; change swarmModelMeridianB.framing pa.1 ∈ _
        rw [swarmModelMeridianB.agrees_boundary pa]
        exact swarmModelStage.toThickened.basisB_subset swarmModelIdx0 ⟨pa, rfl⟩
      exact Set.disjoint_left.mp hD_obs hzm.2 (hBody_sub hbody)
    let b : ℝ := (max (63 / 128) ‖euc4SndCLM z_m‖ + 63 / 64) / 2
    have hb_lo : 63 / 128 < b := by dsimp only [b]; linarith [le_max_left (63 / 128) ‖euc4SndCLM z_m‖]
    have hb_gt_m : ‖euc4SndCLM z_m‖ < b := by
      dsimp only [b]; linarith [le_max_right (63 / 128) ‖euc4SndCLM z_m‖, hzm_lt]
    have hb_lt : b < 63 / 64 := by
      dsimp only [b]; linarith [max_lt (by norm_num : (63 / 128 : ℝ) < 63 / 64) hzm_lt]
    have hD_miss_hi : ∀ z ∈ modelSlabBSet, b ≤ ‖euc4SndCLM z‖ → ch.scaledEmbed z ∉ Set.range D :=
      fun z hz hge hmem => by
        have hm : ‖euc4SndCLM z‖ ≤ ‖euc4SndCLM z_m‖ := hzm_max ⟨hz, hmem⟩
        linarith [hb_gt_m, hge, hm]
    let μ_bad : Euc4 → ℝ := fun z =>
      max |‖euc4FstCLM z‖ - 63 / 64|
        (max (max (slabYMinus - euc4FstCLM z 1 / ‖euc4FstCLM z‖)
                  (euc4FstCLM z 1 / ‖euc4FstCLM z‖ - slabYPlus))
             (63 / 128 - ‖euc4SndCLM z‖))
    let C₀ := slabCollar b (1 / 128)
    have hC₀_cpt : IsCompact C₀ := isCompact_slabCollar hb_lt.le (by norm_num) (le_refl _)
    have hC₀_sub3 : C₀ ⊆ Metric.ball (0 : Euc4) 3 := slabCollar_subset_ball3 hb_lt.le (le_refl _)
    have hμ_cont : ContinuousOn μ_bad C₀ := by
      have hdiv : ContinuousOn (fun z : Euc4 => euc4FstCLM z 1 / ‖euc4FstCLM z‖) C₀ :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4FstCLM.continuous).continuousOn.div
          euc4FstCLM.continuous.norm.continuousOn fun _ hz => by linarith [hz.2.1.1]
      exact (euc4FstCLM.continuous.norm.sub continuous_const).abs.continuousOn.sup
        (((continuousOn_const.sub hdiv).sup (hdiv.sub continuousOn_const)).sup
          (continuousOn_const.sub euc4SndCLM.continuous.norm.continuousOn))
    have hμ_zero_imp : ∀ z ∈ C₀, μ_bad z ≤ 0 → z ∈ modelSlabBSet := fun z hz hle =>
      ⟨by have := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _)); linarith,
       hz.1,
       ⟨by linarith [(le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hle))],
        by linarith [(le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hle))]⟩,
       ⟨by linarith [(le_max_right _ _).trans ((le_max_right _ _).trans hle)], hz.2.2.2.2.trans hb_lt.le⟩⟩
    have hMS_b_not_body : ∀ z ∈ modelSlabBSet, ‖euc4SndCLM z‖ ≤ b →
        ch.scaledEmbed z ∉ (Qv.Q.transverseSurface k).body.thickening := by
      intro z hz hzb hmem
      rw [hLift.body_thickening_eq k] at hmem; rcases hmem with ⟨w, hw, hweq⟩
      have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelStage_thickening_subset_ball2 hw))
      have hzw : w = z := hch_inj hw4 (hB3_sub4 (hMS_sub3 hz)) hweq
      subst hzw
      have hle := swarm_oblig2B_modelStage_thickening_norm_sq_le hw
      rw [hz.1] at hle
      nlinarith [hzb, hb_lt]
    have hex_eps_closed : ∀ {A : Set Euc4}, IsClosed A → A ⊆ C₀ → Disjoint A modelSlabBSet →
        ∃ ε > 0, ε ≤ 1 / 128 ∧ Disjoint A (slabCollar b ε) := by
      intro A hAcl hAsub hAdisj
      by_cases hAne : A.Nonempty
      · obtain ⟨za, hza, hza_min⟩ := (hC₀_cpt.of_isClosed_subset hAcl hAsub).exists_isMinOn
          hAne (hμ_cont.mono hAsub)
        have hpos : 0 < μ_bad za := by
          by_contra hle; push Not at hle
          exact Set.disjoint_left.mp hAdisj hza (hμ_zero_imp za (hAsub hza) hle)
        refine ⟨min (1 / 128) (μ_bad za / 2), lt_min (by norm_num) (half_pos hpos), min_le_left _ _, ?_⟩
        rw [Set.disjoint_left]; intro z hzA hzC
        have hge : μ_bad za ≤ μ_bad z := hza_min hzA
        have hεm : min (1 / 128) (μ_bad za / 2) ≤ μ_bad za / 2 := min_le_right _ _
        have h1 : |‖euc4FstCLM z‖ - 63 / 64| ≤ μ_bad za / 2 :=
          abs_le.mpr ⟨by linarith [hzC.2.1.1], by linarith [hzC.2.1.2]⟩
        have h2a : slabYMinus - euc4FstCLM z 1 / ‖euc4FstCLM z‖ ≤ μ_bad za / 2 := by
          linarith [hzC.2.2.1.1]
        have h2b : euc4FstCLM z 1 / ‖euc4FstCLM z‖ - slabYPlus ≤ μ_bad za / 2 := by
          linarith [hzC.2.2.1.2]
        have h3 : 63 / 128 - ‖euc4SndCLM z‖ ≤ μ_bad za / 2 := by linarith [hzC.2.2.2.1]
        have hle : μ_bad z ≤ μ_bad za / 2 := max_le h1 (max_le (max_le h2a h2b) h3)
        linarith [hpos, hge, hle]
      · rw [Set.not_nonempty_iff_eq_empty] at hAne
        exact ⟨1 / 128, by norm_num, le_refl _, by rw [hAne]; exact empty_disjoint _⟩
    let Z_comb := Z_obs ∪ Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z))
    obtain ⟨ε₁, hε₁0, hε₁le, hDisj1⟩ := hex_eps_closed (A := C₀ ∩ ch.scaledEmbed ⁻¹' Z_comb)
      ((hch_cont.mono (hC₀_sub3.trans hB3_sub4)).preimage_isClosed_of_isClosed
        hC₀_cpt.isClosed (hZ_cl.union hBdry_cl))
      inter_subset_left
      (Set.disjoint_left.mpr fun z ⟨hzC, hzZ⟩ hzM => by
        rcases hzZ with hzo | hzb
        · exact Set.disjoint_left.mp hSlab_obs
            ⟨hSlab_eq ▸ ⟨z, hzM, rfl⟩, hMS_b_not_body z hzM hzC.2.2.2.2⟩ hzo
        · exact Set.disjoint_left.mp hD_bdry hzb (hSlab_eq ▸ ⟨z, hzM, rfl⟩))
    obtain ⟨ε₂, hε₂0, hε₂le, hDisj2⟩ := hex_eps_closed
      (A := (C₀ ∩ ch.scaledEmbed ⁻¹' Set.range D) ∩ {z : Euc4 | ‖euc4SndCLM z‖ = b})
      (((hch_cont.mono (hC₀_sub3.trans hB3_sub4)).preimage_isClosed_of_isClosed
        hC₀_cpt.isClosed hD_cl).inter (isClosed_eq euc4SndCLM.continuous.norm continuous_const))
      (inter_subset_left.trans inter_subset_left)
      (Set.disjoint_left.mpr fun z ⟨⟨_, hzD⟩, hzb⟩ hzM =>
        hD_miss_hi z hzM hzb.symm.le hzD)
    let ε : ℝ := min ε₁ ε₂
    have hε0 : 0 < ε := lt_min hε₁0 hε₂0
    have hε_le : ε ≤ 1 / 128 := (min_le_left _ _).trans hε₁le
    have hC_mono {e₁ e₂ : ℝ} (h : e₁ ≤ e₂) : slabCollar b e₁ ⊆ slabCollar b e₂ :=
      fun _ hz => ⟨hz.1, ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩,
        ⟨by linarith [hz.2.2.1.1], by linarith [hz.2.2.1.2]⟩,
        ⟨by linarith [hz.2.2.2.1], hz.2.2.2.2⟩⟩
    have hC_sub3 : slabCollar b ε ⊆ Metric.ball (0 : Euc4) 3 :=
      (hC_mono hε_le).trans hC₀_sub3
    let U_cl : Set M := ch.scaledEmbed '' slabCollar b ε
    let U_op : Set M := ch.scaledEmbed '' slabCollarOpen b ε
    have hUcl_closed : IsClosed U_cl :=
      ((isCompact_slabCollar hb_lt.le hε0 hε_le).image_of_continuousOn
        (hch_cont.mono (hC_sub3.trans hB3_sub4))).isClosed
    have hsub_op : slabCollarOpen b ε ⊆ slabCollar b ε := fun _ hz =>
      ⟨hz.1.le, ⟨hz.2.1.1.le, hz.2.1.2.le⟩, ⟨hz.2.2.1.1.le, hz.2.2.1.2.le⟩,
        ⟨hz.2.2.2.1.le, hz.2.2.2.2.le⟩⟩
    have hUop_open : IsOpen U_op :=
      ch.scaledEmbed_isOpen_of_subset_ball (isOpen_slabCollarOpen hε_le)
        (hsub_op.trans (hC_sub3.trans hB3_sub_rad))
    let A : Set ClosedD2 := D ⁻¹' U_cl
    let B : Set ClosedD2 := D ⁻¹' U_opᶜ
    have hA_cl : IsClosed A := hUcl_closed.preimage D.continuous
    have hB_cl : IsClosed B := hUop_open.isClosed_compl.preimage D.continuous
    have hAB_univ : A ∪ B = Set.univ := by
      ext x; simp only [A, B, mem_union, mem_preimage, mem_compl_iff, mem_univ, iff_true]
      by_cases hx : D x ∈ U_op
      · left; rcases hx with ⟨z, hz, hzeq⟩; exact ⟨z, hsub_op hz, hzeq⟩
      · right; exact hx
    have hinv_mem : ∀ x ∈ A, invCh (D x) ∈ slabCollar b ε ∧ ‖euc4SndCLM (invCh (D x))‖ < b := by
      intro x ⟨z, hz, hzeq⟩
      have hiz : invCh (D x) = z := by rw [← hzeq]; exact hinv_left z (hC_sub3 hz)
      rw [hiz]; refine ⟨hz, lt_of_le_of_ne hz.2.2.2.2 fun heq => ?_⟩
      exact Set.disjoint_left.mp hDisj2 ⟨⟨hC_mono hε_le hz, ⟨x, hzeq.symm⟩⟩, heq⟩
        (hC_mono (min_le_right _ _) hz)
    let g : ClosedD2 → M := fun x => if x ∈ A then ch.scaledEmbed (slabRetract4D b ε (invCh (D x))) else D x
    have hg_A : ContinuousOn g A := by
      have heq : EqOn g (fun x => ch.scaledEmbed (slabRetract4D b ε (invCh (D x)))) A :=
        fun x hx => by simp only [g, hx, ↓reduceIte]
      refine ContinuousOn.congr ?_ heq
      have h1 : ContinuousOn (fun x => invCh (D x)) A :=
        hinv_cont.comp D.continuous.continuousOn fun x ⟨z, hz, hzeq⟩ => hzeq ▸ hmem_src z (hC_sub3 hz)
      have h2 : ContinuousOn (fun x => slabRetract4D b ε (invCh (D x))) A :=
        (continuousOn_slabRetract4D hb_lo hε0.le hε_le).comp h1 hinv_mem
      exact (hch_cont.mono (hC_sub3.trans hB3_sub4)).comp h2 fun x hx =>
        (slabRetract4D_props hb_lo hε0 hε_le (hinv_mem x hx).1 (hinv_mem x hx).2).1
    have hg_B : ContinuousOn g B := by
      refine D.continuous.continuousOn.congr fun x hxB => ?_
      by_cases hxA : x ∈ A
      · simp only [g, hxA, ↓reduceIte]
        rcases hxA with ⟨z, hz, hzeq⟩
        have hiz : invCh (D x) = z := by rw [← hzeq]; exact hinv_left z (hC_sub3 hz)
        have hnotOp : z ∉ slabCollarOpen b ε := fun hop => hxB ⟨z, hop, hzeq⟩
        have hnotTop : ‖euc4SndCLM z‖ < b := by
          have := (hinv_mem x ⟨z, hz, hzeq⟩).2; rwa [hiz] at this
        rw [hiz, (slabRetract4D_props hb_lo hε0 hε_le hz hnotTop).2.2 hnotOp, hzeq]
      · simp only [g, hxA, ↓reduceIte]
    have hg_cont : Continuous g := continuousOn_univ.mp <|
      hAB_univ ▸ hg_A.union_of_isClosed hg_B hA_cl hB_cl
    refine ⟨⟨g, hg_cont⟩, ?_, ?_, ?_, ?_⟩
    · intro u; change g (boundaryS1ToD2 u) = _
      have hnotA : boundaryS1ToD2 u ∉ A := by
        rintro ⟨z, hz, hzeq⟩
        exact Set.disjoint_left.mp hDisj1
          ⟨hC_mono hε_le hz, Or.inr ⟨u, hzeq.symm⟩⟩ (hC_mono (min_le_left _ _) hz)
      simp only [g, hnotA, ↓reduceIte]
    · rw [Set.disjoint_left, hSlab_eq]; rintro _ ⟨x, rfl⟩ ⟨w, hw, hweq⟩
      have hweq' : g x = ch.scaledEmbed w := hweq.symm
      by_cases hxA : x ∈ A
      · simp only [g, hxA, ↓reduceIte] at hweq'
        have hpr := slabRetract4D_props hb_lo hε0 hε_le (hinv_mem x hxA).1 (hinv_mem x hxA).2
        have heq := hch_inj (hB3_sub4 (hC_sub3 hpr.1)) (hB3_sub4 (hMS_sub3 hw)) hweq'
        exact hpr.2.1 (heq ▸ hw)
      · simp only [g, hxA, ↓reduceIte] at hweq'
        by_cases hwb : ‖euc4SndCLM w‖ ≤ b
        · exact hxA ⟨w, ⟨hw.2.1, ⟨by linarith [hw.1], by linarith [hw.1]⟩,
            ⟨by linarith [hw.2.2.1.1], by linarith [hw.2.2.1.2]⟩,
            ⟨by linarith [hw.2.2.2.1], hwb⟩⟩, hweq'.symm⟩
        · exact hD_miss_hi w hw (le_of_not_ge hwb) ⟨x, hweq'⟩
    · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxZ
      change g x ∈ Z_obs at hxZ
      by_cases hxA : x ∈ A
      · simp only [g, hxA, ↓reduceIte] at hxZ
        have hpr := (slabRetract4D_props hb_lo hε0 hε_le (hinv_mem x hxA).1 (hinv_mem x hxA).2).1
        exact Set.disjoint_left.mp hDisj1
          ⟨hC_mono hε_le hpr, Or.inl hxZ⟩ (hC_mono (min_le_left _ _) hpr)
      · simp only [g, hxA, ↓reduceIte] at hxZ; exact Set.disjoint_left.mp hD_obs ⟨x, rfl⟩ hxZ
    · intro x; change g x = D x ∨ (D x ∈ ch.imgBall ∧ g x ∈ ch.imgBall)
      by_cases hxA : x ∈ A
      · right; simp only [g, hxA, ↓reduceIte]
        rcases hxA with ⟨z, hz, hzeq⟩
        have hpr := (slabRetract4D_props hb_lo hε0 hε_le (hinv_mem x ⟨z, hz, hzeq⟩).1
          (hinv_mem x ⟨z, hz, hzeq⟩).2).1
        exact ⟨hzeq ▸ hmem_imgBall z (hC_sub3 hz), hmem_imgBall _ (hC_sub3 hpr)⟩
      · left; simp only [g, hxA, ↓reduceIte]
  · rw [Set.not_nonempty_iff_eq_empty] at hHit_ne
    refine ⟨D, fun _ => rfl, ?_, hD_obs, fun _ => Or.inl rfl⟩
    rw [Set.disjoint_left, hSlab_eq]; rintro _ ⟨x, rfl⟩ ⟨z, hz, hzeq⟩
    have : z ∈ S_hit := ⟨hz, ⟨x, hzeq.symm⟩⟩; rw [hHit_ne] at this; exact this

/-- **All-Label Continuous `Slab(k)` Retraction (`v6attack_disc_clear_all_capBOuterSlabs`)**:
Uses `V6AttackFrontier2Extra.cornerChart_lf` + `cornerChart_pw` to clear ANY raw continuous disc
`D : C(ClosedD2, M)` off `⋃ k, v6attack_capBOuterSlab Qv k` simultaneously across ALL `k : Qv.Q.S.κ`,
preserving `BoundaryS1`, any closed obstacle `Z_obs`, and `HasControlDiameter` via `chain3`! -/
theorem v6attack_disc_clear_all_capBOuterSlabs
    {η η_in η_out : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : V6AttackFrontier2Extra Qv)
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ch : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_out 3 (by omega) t)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hBody_sub : ∀ k, (Qv.Q.transverseSurface k).body.thickening ⊆ Z_obs)
    (hSlab_obs : ∀ k, Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening) Z_obs)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) Z_obs)
    (hD_small : HasControlDiameter r η_in (Set.range D))
    (hD_bdry : ∀ k, Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
      (v6attack_capBOuterSlab Qv k)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k, Disjoint (Set.range D') (v6attack_capBOuterSlab Qv k)) ∧
      Disjoint (Set.range D') Z_obs ∧
      HasControlDiameter r η_out (Set.range D') := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hSlab_sub_img (k : Qv.Q.S.κ) :
      v6attack_capBOuterSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    have hp2 := swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩
    have hlt : 2 < (Qv.Q.cornerChart k).chart.radius / (Qv.Q.cornerChart k).chart.scale := by
      have := (lt_div_iff₀ (Qv.Q.cornerChart k).chart.scale_pos).mpr (Qv.Q.cornerChart k).scale_four
      linarith
    exact ⟨(Qv.Q.cornerChart k).chart.scaledAffine _,
      Metric.ball_subset_closedBall ((Qv.Q.cornerChart k).chart.scaledAffine_mem_ball_of_mem_ball
        (Metric.ball_subset_ball hlt.le hp2)), rfl⟩
  have hFin : {k : Qv.Q.S.κ | ((Qv.Q.cornerChart k).chart.imgBall ∩ Set.range D).Nonempty}.Finite :=
    hEx.cornerChart_lf.finite_nonempty_inter_compact (isCompact_range D.continuous)
  suffices hInd : ∀ s : Finset Qv.Q.S.κ, ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k ∈ s, Disjoint (Set.range D') (v6attack_capBOuterSlab Qv k)) ∧
      Disjoint (Set.range D') Z_obs ∧
      (∀ x : ClosedD2, D' x = D x ∨
        ∃ k ∈ s, D x ∈ (Qv.Q.cornerChart k).chart.imgBall ∧ D' x ∈ (Qv.Q.cornerChart k).chart.imgBall) by
    obtain ⟨D', hbd, hclr, hobs, hrel⟩ := hInd hFin.toFinset
    refine ⟨D', hbd, fun k => ?_, hobs, v6attack_hasControlDiameter_of_chain3_rel hη_in hη_ch hD_small ?_⟩
    · by_cases hk : k ∈ hFin.toFinset
      · exact hclr k hk
      · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxS
        have hxI := hSlab_sub_img k hxS
        rcases hrel x with hEq | ⟨l, hl, _, hxIl⟩
        · exact hk (hFin.mem_toFinset.mpr ⟨D x, hEq ▸ hxI, ⟨x, rfl⟩⟩)
        · have hkl : k ≠ l := fun h => hk (h ▸ hl)
          exact Set.disjoint_left.mp (hEx.cornerChart_pw hkl) hxI hxIl
    · intro x
      rcases hrel x with hEq | ⟨k, _, h1, h2⟩
      · exact Or.inl hEq
      · exact Or.inr ⟨(Qv.Q.cornerChart k).chart.imgBall, h1, h2, (Qv.Q.cornerChart k).imgBall_small⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨D, fun _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim, hD_obs, fun _ => Or.inl rfl⟩
  | @insert k s hks ih =>
    obtain ⟨D₁, hbd₁, hclr₁, hobs₁, hrel₁⟩ := ih
    have hbd_disj : Disjoint (Set.range (fun z : BoundaryS1 => D₁ (boundaryS1ToD2 z)))
        (v6attack_capBOuterSlab Qv k) := by
      have heq : (fun z : BoundaryS1 => D₁ (boundaryS1ToD2 z)) =
          fun z : BoundaryS1 => D (boundaryS1ToD2 z) := funext hbd₁
      rw [heq]; exact hD_bdry k
    obtain ⟨D₂, hbd₂, hclr_k, hobs₂, hrel₂⟩ :=
      v6attack_disc_clear_single_slab Qv hLift k hZ_cl (hBody_sub k) (hSlab_obs k) D₁ hobs₁ hbd_disj
    refine ⟨D₂, fun z => (hbd₂ z).trans (hbd₁ z), fun l hl => ?_, hobs₂, fun x => ?_⟩
    · rcases Finset.mem_insert.mp hl with rfl | hls
      · exact hclr_k
      · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxS
        rcases hrel₂ x with hEq | ⟨_, hxIk⟩
        · exact Set.disjoint_left.mp (hclr₁ l hls) ⟨x, hEq.symm⟩ hxS
        · exact Set.disjoint_left.mp (hEx.cornerChart_pw (fun h : k = l => hks (h ▸ hls)))
            hxIk (hSlab_sub_img l hxS)
    · rcases hrel₂ x with hEq₂ | ⟨hD₁k, hD₂k⟩
      · rcases hrel₁ x with hEq₁ | ⟨l, hl, h1, h2⟩
        · exact Or.inl (hEq₂.trans hEq₁)
        · exact Or.inr ⟨l, Finset.mem_insert_of_mem hl, h1, hEq₂ ▸ h2⟩
      · rcases hrel₁ x with hEq₁ | ⟨l, hl, _, hD₁l⟩
        · exact Or.inr ⟨k, Finset.mem_insert_self _ _, hEq₁ ▸ hD₁k, hD₂k⟩
        · exact (Set.disjoint_left.mp (hEx.cornerChart_pw (fun h : k = l => hks (h ▸ hl)))
            hD₁k hD₁l).elim

/-- Standard full obstacle `bodyObstacle_v4 ∪ whitneyCores ∪ outerCollars` (includes all
`swarmLiftParTorus` images via `subset_body_union_puncture`). -/
def v6attack_stdStage3Obstacle
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  Qv.Q.bodyObstacle_v4 ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) ∪
    (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)

/-- **Flagship Msg 09 §2.3 Theorem (`v6attack_disc_clear_all_slabs_std`)**:
For ANY raw continuous disc `D : C(ClosedD2, M)` (zero smoothness/Lipschitz required!) avoiding
`v6attack_stdStage3Obstacle Qv` (or simply `Qv.Q.bodyObstacle_v4` — take `Z_obs := Qv.Q.bodyObstacle_v4`
above if `D` only avoids `bodyObstacle_v4`), with boundary avoiding `⋃ k, Slab(k)` (automatic for
all parallel subcap `whitneySegLoop`s under `V6AttackFrontier2Extra`!), retracts `D` rel `BoundaryS1`
to `D' : C(ClosedD2, M)` avoiding **all** 3D `v6attack_capBOuterSlab Qv k` AND **all** of
`Qv.Q.bodyObstacle_v4` (including every `swarmLiftParTorus`), with `HasControlDiameter r η_out`! -/
theorem v6attack_disc_clear_all_slabs_bodyObs
    {η η_in η_out : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : V6AttackFrontier2Extra Qv)
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ch : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_out 3 (by omega) t)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) Qv.Q.bodyObstacle_v4)
    (hD_small : HasControlDiameter r η_in (Set.range D))
    (hD_bdry : ∀ k, Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
      (v6attack_capBOuterSlab Qv k)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k, Disjoint (Set.range D') (v6attack_capBOuterSlab Qv k)) ∧
      Disjoint (Set.range D') Qv.Q.bodyObstacle_v4 ∧
      (∀ (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
        Disjoint ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D)
          (Set.range D')) ∧
      HasControlDiameter r η_out (Set.range D') := by
  have hSlab_disj_bodyObs (k : Qv.Q.S.κ) :
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening)
        Qv.Q.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; rintro x ⟨⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩, hxNotBody⟩ hxObs
    let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
      Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
    have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
        Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) :=
      ⟨p, Qv.capB_matches_model_collar k p hp_half⟩
    rcases hxObs with (hK | hCol) | hBP
    · rcases hmem with ⟨q, hq⟩; rw [← Qv.capSmooth_eq k jB] at hq
      exact Set.disjoint_left.mp (Qv.capSmooth k jB).disc.disjoint_K ⟨q, hq⟩ hK
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
        (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩))
        (Set.image_subset_range _ _ hm)
    · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
      · by_cases hkm : k = m
        · subst hkm; exact hxNotBody hB
        · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm jB) hmem hB
      · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m jB) hmem hP
  obtain ⟨D', hbd, hclr, hobs, hsm⟩ :=
    v6attack_disc_clear_all_capBOuterSlabs (hLift := hLift) hEx hη_in hη_ch Qv.swarm_bodyObstacle_v4_closed
      (fun k => (subset_union_left.trans (Set.subset_iUnion
        (fun m => (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) k)).trans
        subset_union_right)
      hSlab_disj_bodyObs D hD_obs hD_small hD_bdry
  refine ⟨D', hbd, hclr, hobs, fun l sgn α ρ hα hρ0 hρ => ?_, hsm⟩
  exact hobs.symm.mono_left
    ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture.trans
      ((Set.subset_iUnion
        (fun m => (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) l).trans
        subset_union_right))

/-- Variant of `v6attack_disc_clear_all_slabs_bodyObs` that ALSO preserves avoidance of **all**
Whitney cores and **all** full outer collars (`v6attack_stdStage3Obstacle Qv`). -/
theorem v6attack_disc_clear_all_slabs_std
    {η η_in η_out : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : V6AttackFrontier2Extra Qv)
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ch : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_out 3 (by omega) t)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) (v6attack_stdStage3Obstacle Qv))
    (hD_small : HasControlDiameter r η_in (Set.range D))
    (hD_bdry : ∀ k, Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
      (v6attack_capBOuterSlab Qv k)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k, Disjoint (Set.range D') (v6attack_capBOuterSlab Qv k)) ∧
      Disjoint (Set.range D') (v6attack_stdStage3Obstacle Qv) ∧
      HasControlDiameter r η_out (Set.range D') := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hW_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) :=
    (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
      fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
  have hAnn_cpt : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hCol_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  have hStd_cl : IsClosed (v6attack_stdStage3Obstacle Qv) :=
    (Qv.swarm_bodyObstacle_v4_closed.union hW_cl).union hCol_cl
  refine v6attack_disc_clear_all_capBOuterSlabs (hLift := hLift) hEx hη_in hη_ch hStd_cl
    (fun k => ((subset_union_left.trans (Set.subset_iUnion
      (fun m => (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) k)).trans
      subset_union_right).trans (subset_union_left.trans subset_union_left))
    (fun k => ?_) D hD_obs hD_small hD_bdry
  rw [Set.disjoint_left]; rintro x ⟨⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩, hxNotBody⟩ hxObs
  let jB : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  have hmem : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) ∈
      Set.range (preparedCapFraming (Qv.Q.transverseSurface k) jB) :=
    ⟨p, Qv.capB_matches_model_collar k p hp_half⟩
  rcases hxObs with (((hK | hCol) | hBP) | hW) | hFullCol
  · rcases hmem with ⟨q, hq⟩; rw [← Qv.capSmooth_eq k jB] at hq
    exact Set.disjoint_left.mp (Qv.capSmooth k jB).disc.disjoint_K ⟨q, hq⟩ hK
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
      (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩))
      (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hBP with ⟨m, hB | hP⟩
    · by_cases hkm : k = m
      · subst hkm; exact hxNotBody hB
      · exact Set.disjoint_left.mp (Qv.cap_foreign_body_clear k m hkm jB) hmem hB
    · exact Set.disjoint_left.mp (Qv.cap_puncture_clear k m jB) hmem hP
  · exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k jB) hmem hW
  · rcases Set.mem_iUnion.mp hFullCol with ⟨m, hm⟩
    exact Set.disjoint_left.mp (Qv.Q.transverse_full_collar_clear k m)
      (Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, hmem⟩)) hm

/-- **Full Model-Exact Neck-and-Slab Retraction (`v6attack_disc_clear_all_neckAndSlabs`)**:
Simultaneously clears ANY raw continuous disc `D : C(ClosedD2, M)` (zero smooth/Lipschitz
regularity!) off the ENTIRE `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` (both the `η = 1/16`
contraction neck, which lies inside `Body_k.thickening ∪ range (torusPuncture k).framing ⊆ Z_obs`,
AND the 3D outer `w 1 = 0` slab `v6attack_capBOuterSlab Qv k`), directly discharging
`SwarmP1AF3R2Sub1_SlabRetraction` without importing any active-writer file! -/
theorem v6attack_disc_clear_all_neckAndSlabs
    {η η_in η_out : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : V6AttackFrontier2Extra Qv)
    {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    (hBody_sub : Qv.Q.bodyObstacle_v4 ⊆ Z_obs)
    (hSlab_obs : ∀ k : Qv.Q.S.κ,
      Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening) Z_obs)
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ball : ∀ t, stage4PieceRadius_A3 η t ≤ chainControlRadius η_out 3 (by omega) t)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) Z_obs)
    (hD_bdry : ∀ k : Qv.Q.S.κ,
      Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k))
    (hD_small : HasControlDiameter r η_in (Set.range D)) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      Disjoint (Set.range D') Z_obs ∧
      HasControlDiameter r η_out (Set.range D') := by
  have hBP_sub (k : Qv.Q.S.κ) :
      (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing ⊆ Z_obs :=
    ((Set.subset_iUnion
      (fun m => (Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) k).trans
      subset_union_right).trans hBody_sub
  obtain ⟨D', hbd, hclr_slab, hobs, hsm⟩ :=
    v6attack_disc_clear_all_capBOuterSlabs (hLift := hLift) hEx hη_in hη_ball hZ_cl
      (fun k => subset_union_left.trans (hBP_sub k)) hSlab_obs D hD_obs hD_small hD_bdry
  refine ⟨D', hbd, fun k => Disjoint.union_right ?_ (hclr_slab k), hobs, hsm⟩
  refine hobs.mono_right (Subset.trans ?_ (hBP_sub k))
  rintro _ ⟨u, hu, rfl⟩
  rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
  · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩

end SlabClearGlobal

end Poincare4DModern.Core
