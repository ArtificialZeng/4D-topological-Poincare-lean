import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_02_NativeScaleAndHandoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub2 — Module 03: Obstruction-9A-Free Centerline Guide-Route Engine
(`BKKPR15_16Stage4_SwarmP1AF3_S2_03_RepairedGuideRoute4D`)

Unconditionally discharges **Sublemma 2 (`F3S2Sub2_CenterlineGuideRouteEngine`)** from `01_Skeleton4D`,
replacing `#62 v2`'s vacuous `v5geom_wideShellRoute_of_guideChart_4d` (proved unconditionally `False`
in Obstructions 9A-1 & 9A-2) with a genuine 4D IFT + compact-tube shrinking constructor:

1. **Compact-Tube Shrinking (`f3s2_guideBox_disj_closed_of_centerline`)**:
   If a continuous map `E` on `close3GuideBox L R₀ ε₀` maps the 1D centerline `[0, L] × {0}` outside
   any closed set `Z`, compactness yields positive shrunk radii `0 < R' ≤ R₀`, `0 < ε' ≤ ε₀` such
   that the entire closed guide box `E '' close3GuideBox L R' ε'` is disjoint from `Z`.
2. **Unconditional Discharge of Sublemma 2 (`f3s2_sub2_centerlineGuideRouteEngine`)**:
   Constructs `H_start`, `H_end`, and fixed `r_H > 0` via `geom2B_exists_local_pullback_germ` **FIRST**,
   then shrinks `(R_cap, ε_cap)` **AFTER** `r_H` is fixed so `E '' close3GuideBox L R_cap ε_cap`
   simultaneously avoids the compact far torus complement (`r_H / 2`), the compact far cap core
   complement (`r_H / 2`), AND the closed obstacle `Z_avoid`, outputting a literal
   `SwarmV5Close.SwarmV5CloseTransversePunctureRoute Qv hLift C`.
3. **Native-Scale Guide-Route Control Diameter (`f3s2_route_hollowEnv_small_native`)**:
   Any guide route whose box lies inside a set of diameter `< f3s2NativeFillRadius η_fill` has
   `HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
   R.hollowEnv`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Compact-Tube Shrinking Around the 1D Guide Centerline -/

section CenterlineShrinking

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma f3s2_close3GuideBox_mono {L R₁ R₂ ε₁ ε₂ : ℝ} (hR : R₁ ≤ R₂) (hε : ε₁ ≤ ε₂) :
    SwarmV5.close3GuideBox L R₁ ε₁ ⊆ SwarmV5.close3GuideBox L R₂ ε₂ :=
  fun _ hp => ⟨hp.1.trans hR, ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩, hp.2.2.trans hε⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma f3s2_close3HollowGuideBox_sub_box {L R ε : ℝ} :
    SwarmV5.close3HollowGuideBox L R ε ⊆ SwarmV5.close3GuideBox L R ε :=
  fun _ hp => hp.1

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Compact-tube shrinking around the 1D centerline `t ↦ E (0, (t, 0))` (`t ∈ [0, L]`):
if `E` is continuous on `close3GuideBox L R₀ ε₀` and the 1D centerline avoids a closed set `Z`,
there exist shrunk positive radii `0 < R' ≤ R₀`, `0 < ε' ≤ ε₀` such that the entire closed guide
box `E '' close3GuideBox L R' ε'` is disjoint from `Z`. -/
theorem f3s2_guideBox_disj_closed_of_centerline
    {E : Euc4 → M} {L R₀ ε₀ : ℝ} (hR₀ : 0 < R₀) (hε₀ : 0 < ε₀)
    (hE_cont : ContinuousOn E (SwarmV5.close3GuideBox L R₀ ε₀))
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hSeg : ∀ t ∈ Set.Icc (0 : ℝ) L, E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∉ Z) :
    ∃ R' ε', 0 < R' ∧ R' ≤ R₀ ∧ 0 < ε' ∧ ε' ≤ ε₀ ∧
      Disjoint (E '' SwarmV5.close3GuideBox L R' ε') Z := by
  let B₀ := SwarmV5.close3GuideBox L R₀ ε₀
  have hB₀_cpt : IsCompact B₀ := by
    have hEq : B₀ = SwarmV5Geom.v5geomWideShellBox L R₀ ε₀ 0 := by
      ext p; simp [B₀, SwarmV5Geom.v5geomWideShellBox, norm_nonneg]
    rw [hEq]; exact SwarmV5Geom.isCompact_v5geomWideShellBox L R₀ ε₀ 0
  let S : Set Euc4 := B₀ ∩ E ⁻¹' Z
  have hS_cpt : IsCompact S :=
    hB₀_cpt.of_isClosed_subset
      (hE_cont.preimage_isClosed_of_isClosed hB₀_cpt.isClosed hZ_cl) inter_subset_left
  by_cases hSne : S.Nonempty
  · let μ : Euc4 → ℝ := fun p =>
      max ‖euc4FstCLM p‖ (max (max (-euc4SndCLM p 0) (euc4SndCLM p 0 - L)) |euc4SndCLM p 1|)
    have hμ_cont : Continuous μ :=
      euc4FstCLM.continuous.norm.max
        (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous).neg.max
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous).sub
            continuous_const)).max
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous).abs))
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_cpt.exists_isMinOn hSne hμ_cont.continuousOn
    have hμ_pos : 0 < μ p₀ := by
      refine lt_of_le_of_ne (le_trans (norm_nonneg _) (le_max_left _ _)) fun h0 => ?_
      have h1 : ‖euc4FstCLM p₀‖ = 0 := le_antisymm (h0.symm ▸ le_max_left _ _) (norm_nonneg _)
      have h2a : -euc4SndCLM p₀ 0 ≤ 0 :=
        (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h0.symm.le))
      have h2b : euc4SndCLM p₀ 0 - L ≤ 0 :=
        (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans h0.symm.le))
      have h3 : |euc4SndCLM p₀ 1| = 0 := le_antisymm
        ((le_max_right _ _).trans ((le_max_right _ _).trans h0.symm.le)) (abs_nonneg _)
      have hp_eq : p₀ = euc2ProdToEuc4 (0, WithLp.toLp 2 ![euc4SndCLM p₀ 0, 0]) := by
        have hf0 : euc4FstCLM p₀ = 0 := norm_eq_zero.mp h1
        have hs1 : euc4SndCLM p₀ 1 = 0 := abs_eq_zero.mp h3
        ext i; fin_cases i
        · exact congrArg (fun v : Euc 2 => v 0) hf0
        · exact congrArg (fun v : Euc 2 => v 1) hf0
        · rfl
        · exact hs1
      exact hSeg (euc4SndCLM p₀ 0) ⟨by linarith, by linarith⟩ (hp_eq ▸ hp₀.2)
    let R' : ℝ := min R₀ (μ p₀ / 2)
    let ε' : ℝ := min ε₀ (μ p₀ / 2)
    refine ⟨R', ε', lt_min hR₀ (half_pos hμ_pos), min_le_left _ _,
      lt_min hε₀ (half_pos hμ_pos), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hpZ
    have hpS : p ∈ S := ⟨f3s2_close3GuideBox_mono (min_le_left _ _) (min_le_left _ _) hp, hpZ⟩
    have hge : μ p₀ ≤ μ p := hp₀_min hpS
    have hε'le : ε' ≤ μ p₀ / 2 := min_le_right _ _
    have hp2 : -ε' ≤ euc4SndCLM p 0 ∧ euc4SndCLM p 0 ≤ L + ε' := hp.2.1
    have hle1 : ‖euc4FstCLM p‖ ≤ μ p₀ / 2 := hp.1.trans (min_le_right _ _)
    have hle2a : -euc4SndCLM p 0 ≤ μ p₀ / 2 := by linarith [hp2.1, hε'le]
    have hle2b : euc4SndCLM p 0 - L ≤ μ p₀ / 2 := by linarith [hp2.2, hε'le]
    have hle3 : |euc4SndCLM p 1| ≤ μ p₀ / 2 := hp.2.2.trans (min_le_right _ _)
    have hμ_le : μ p ≤ μ p₀ / 2 := max_le hle1 (max_le (max_le hle2a hle2b) hle3)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨R₀, ε₀, hR₀, le_refl _, hε₀, le_refl _,
      Set.disjoint_left.mpr fun _ ⟨p, hp, hpeq⟩ hpZ => by
        have : p ∈ S := ⟨hp, by rwa [Set.mem_preimage, hpeq]⟩; rw [hSne] at this; exact this⟩

end CenterlineShrinking

/-! ## Section 2: Unconditional Discharge of Sublemma 2 (`F3S2Sub2_CenterlineGuideRouteEngine`) -/

section Sublemma2RouteEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA 2 (`f3s2_sub2_centerlineGuideRouteEngine`)**:
Obstruction-9A-free 4D IFT punctured guide-tube route builder! Converts ANY 1D centerline-isolated
guide chart `G : F3S2CenterlineGuideChart Qv hLift C Z_avoid` (with `IsClosed Z_avoid`) into a
literal `R : SwarmV5Close.SwarmV5CloseTransversePunctureRoute Qv hLift C` with positive shrunk
radii `R.R_cap ≤ G.R₀`, `R.ε_cap ≤ G.ε₀`, satisfying closed-box obstacle avoidance
`Disjoint (R.E '' SwarmV5.close3GuideBox R.L R.R_cap R.ε_cap) Z_avoid`. -/
theorem f3s2_sub2_centerlineGuideRouteEngine : F3S2Sub2_CenterlineGuideRouteEngine := by
  intro M _ _ _ _ r K ι η P Qv hLift b C Z_avoid hZ_cl G
  have hα16 : |G.α| ≤ 1 / 16 := by rw [abs_of_pos G.hα0]; linarith [G.hα]
  have hρ32 : G.ρ_par ≤ 1 / 32 := by linarith [G.hα, G.hρ]
  let T_par := SwarmV5.swarmLiftParTorus Qv hLift G.l_t false hα16 G.hρ0 hρ32
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
  have h0_mem : euc2ProdToEuc4 (0, (0 : Euc 2)) ∈ G.U_E := G.hBox_sub <| by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, G.hR₀.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith [G.hL, G.hε₀]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, G.hε₀.le]
  have hL_mem : euc2ProdToEuc4 (0, WithLp.toLp 2 ![G.L, 0]) ∈ G.U_E := G.hBox_sub <| by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, G.hR₀.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith [G.hL, G.hε₀]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, G.hε₀.le]
  -- Step 1: Build start local pullback germ `H_start` at `0` via 4D IFT
  let shiftS : Euc4 → Euc4 :=
    fun w => euc2ProdToEuc4 (G.u_s + (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  let G_start : Euc4 → M := fun w => C.disc.extMap (shiftS w)
  have hshiftS_eq : shiftS = fun w => euc2ProdToEuc4 (G.u_s, 0) + w := funext fun w => by
    ext i; fin_cases i <;> simp [shiftS, euc2ProdToEuc4, euc4ToEuc2Prod]
  have hshiftS_cd : ContDiff ℝ ∞ shiftS := by
    rw [hshiftS_eq]; exact contDiff_const.add contDiff_id
  have hGs_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_start Set.univ :=
    (C.disc.contMDiff_extMap.comp hshiftS_cd.contMDiff).contMDiffOn
  have hGs_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_start 0) ∘ G_start) 0) := by
    let p₀ : StandardHandle :=
      (⟨G.u_s, mem_closedBall_zero_iff.mpr G.hu_s_open.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have h0 : shiftS 0 = handleToEuc4 p₀ := by rw [hshiftS_eq]; simp [p₀, handleToEuc4]
    have hfd_shift : HasFDerivAt shiftS (ContinuousLinearMap.id ℝ Euc4) 0 := by
      rw [hshiftS_eq]
      exact (hasFDerivAt_const (euc2ProdToEuc4 (G.u_s, 0)) (0 : Euc4)).add
        (hasFDerivAt_id (0 : Euc4)) |>.congr_fderiv (zero_add _)
    have hC_diff :
        DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (shiftS 0)) ∘ C.disc.extMap) (shiftS 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (shiftS 0)
            C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hc := fderiv_comp (g := chartAt Euc4 (G_start 0) ∘ C.disc.extMap)
      (f := shiftS) 0 hC_diff hfd_shift.differentiableAt
    rw [hfd_shift.fderiv, ContinuousLinearMap.comp_id] at hc
    have hGs0 : G_start 0 = C.disc.extMap (handleToEuc4 p₀) := by dsimp only [G_start]; rw [h0]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (G_start 0) ∘ C.disc.extMap) ∘ shiftS) 0)
    rw [hc, h0, hGs0]; exact C.bij_fderiv p₀
  have hHit_s' : G.E (euc2ProdToEuc4 (0, (0 : Euc 2))) = G_start 0 := by
    rw [h00, G.hHit_start]; dsimp only [G_start, discCoreMap4D]; rw [hshiftS_eq]; simp
  obtain ⟨r_Hs, H_start, hrHs0, hHs_cd, hHs0, hHs_bij, hAs_bij, hHs_ax, hHs_lift⟩ :=
    geom2B_exists_local_pullback_germ G.hUE_open h0_mem G.hE_cd (G.hE_bij _ h0_mem)
      isOpen_univ trivial hGs_cd hGs_bij hHit_s'
      (by convert G.hTr_start using 2
          dsimp only [G_start, shiftS, discCoreMap4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
  -- Step 2: Build end local pullback germ `H_end` at `(0, (L, 0))` via 4D IFT
  let refl4 : Euc4 → Euc4 :=
    fun w => euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, tgReflX2D false (euc4ToEuc2Prod w).2)
  have hrefl4_inv : ∀ w : Euc4, refl4 (refl4 w) = w := fun w => by
    ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_0 : refl4 0 = 0 := by
    ext i; fin_cases i <;> simp [refl4, euc2ProdToEuc4, euc4ToEuc2Prod, tgReflX2D]
  have hrefl4_cd : ContDiff ℝ ∞ refl4 := by
    have htg : ContDiff ℝ ∞ (tgReflX2D false) := by
      have hpi : ContDiff ℝ ∞ (fun v : Euc 2 => fun i : Fin 2 => ![-v 0, v 1] i) :=
        contDiff_pi.mpr fun i => by
          fin_cases i
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (htg.comp euc4SndCLM.contDiff))
  have hrefl4_bij : Function.Bijective (fderiv ℝ refl4 0) := by
    have hcomp := fderiv_comp (g := refl4) (f := refl4) 0
      (hrefl4_cd.differentiable (by simp) _) (hrefl4_cd.differentiable (by simp) _)
    rw [show refl4 ∘ refl4 = id from funext hrefl4_inv, fderiv_id, hrefl4_0] at hcomp
    have hinj : Function.Injective (fderiv ℝ refl4 0) := fun v₁ v₂ hv => by
      have h1 : fderiv ℝ refl4 0 (fderiv ℝ refl4 0 v₁) = v₁ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp.symm
      have h2 : fderiv ℝ refl4 0 (fderiv ℝ refl4 0 v₂) = v₂ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp.symm
      rw [← h1, hv, h2]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let G_end : Euc4 → M := fun w => T_par.torusMap (torusChordMap (refl4 w))
  let B2 : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 2}
  let U_Ge : Set Euc4 := refl4 ⁻¹' (B2 ∩ torusChordMap ⁻¹' T_par.torusOpenDom)
  have hB2_open : IsOpen B2 := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have h0_B2 : (0 : Euc4) ∈ B2 := by
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2
    rw [← h00, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num
  have hchord0_full : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← h00]; exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hchord0_dom : torusChordMap 0 ∈ T_par.torusOpenDom := T_par.htor_dom_full hchord0_full
  have hUGe_open : IsOpen U_Ge :=
    (contDiffOn_torusChordMap_ball.continuousOn.isOpen_inter_preimage hB2_open T_par.htor_open).preimage
      hrefl4_cd.continuous
  have h0_UGe : (0 : Euc4) ∈ U_Ge := by
    change refl4 0 ∈ B2 ∩ torusChordMap ⁻¹' T_par.torusOpenDom
    rw [hrefl4_0]; exact ⟨h0_B2, hchord0_dom⟩
  have hGe_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_end U_Ge :=
    (T_par.htor_cd.comp (contDiffOn_torusChordMap_ball.mono inter_subset_left).contMDiffOn
      inter_subset_right).comp hrefl4_cd.contMDiff.contMDiffOn (fun _ hw => hw)
  have hGe_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_end 0) ∘ G_end) 0) := by
    have hchord_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
      contDiffOn_torusChordMap_ball.contDiffAt (hB2_open.mem_nhds h0_B2)
    have hT_diff : DifferentiableAt ℝ
        (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) (torusChordMap 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
          (mem_chart_source Euc4 _)).comp (torusChordMap 0)
            (T_par.htor_cd.contMDiffAt (T_par.htor_open.mem_nhds hchord0_dom)))).differentiableAt
        (by simp)
    have hc1 := fderiv_comp (g := chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap)
      (f := torusChordMap) 0 hT_diff (hchord_cd0.differentiableAt (by simp))
    have hc2 := fderiv_comp
      (g := (chartAt Euc4 (T_par.torusMap (torusChordMap 0)) ∘ T_par.torusMap) ∘ torusChordMap)
      (f := refl4) 0 (by rw [hrefl4_0]; exact hT_diff.comp 0 (hchord_cd0.differentiableAt (by simp)))
      (hrefl4_cd.differentiable (by simp) 0)
    rw [hrefl4_0, hc1] at hc2
    have hcb : Function.Bijective (fderiv ℝ torusChordMap 0) := by
      rw [← h00]; exact torusChordMap_bijective_fderiv (by simp) (by simp) (by simp)
    have hG0 : G_end 0 = T_par.torusMap (torusChordMap 0) := by dsimp only [G_end]; rw [hrefl4_0]
    change Function.Bijective
      (fderiv ℝ (((chartAt Euc4 (G_end 0) ∘ T_par.torusMap) ∘ torusChordMap) ∘ refl4) 0)
    rw [hG0, hc2, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ((T_par.htor_bij _ hchord0_dom).comp hcb).comp hrefl4_bij
  have hHit_e' : G.E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![G.L, 0])) = G_end 0 := by
    dsimp only [G_end]; rw [hrefl4_0]; exact G.hHit_end
  have hTr_e' : IsManifoldTransverseAt 4 (fun s : Euc 2 => G.E (euc2ProdToEuc4 (0, s)))
      (fun u : Euc 2 => G_end (euc2ProdToEuc4 (u, 0))) (WithLp.toLp 2 ![G.L, 0]) 0 := by
    convert G.hTr_end using 2
    dsimp only [G_end, refl4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [show tgReflX2D false 0 = 0 from by ext i; fin_cases i <;> simp [tgReflX2D]]
  obtain ⟨r_He, H_end, hrHe0, hHe_cd, hHe0, hHe_bij, hAe_bij, hHe_ax, hHe_lift⟩ :=
    geom2B_exists_local_pullback_germ G.hUE_open hL_mem G.hE_cd (G.hE_bij _ hL_mem)
      hUGe_open h0_UGe hGe_cd hGe_bij hHit_e' hTr_e'
  -- Step 3: Fix `r_H` FIRST, then shrink `(R_cap, ε_cap)` simultaneously off far torus, far cap core, and `Z_avoid`
  let r_H : ℝ := min (min r_Hs r_He) (min (1 / 8) (1 - ‖G.u_s‖))
  have hrH0 : 0 < r_H := lt_min (lt_min hrHs0 hrHe0) (lt_min (by norm_num) (by linarith [G.hu_s_open]))
  have hrH_lt : r_H < 1 / 4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hrH_s : r_H ≤ r_Hs := (min_le_left _ _).trans (min_le_left _ _)
  have hrH_e : r_H ≤ r_He := (min_le_left _ _).trans (min_le_right _ _)
  have hus_rH : ‖G.u_s‖ + r_H / 2 < 1 := by
    have hle : r_H ≤ 1 - ‖G.u_s‖ := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let K_far_T : Set M :=
    T_par.torusMap '' (swarmFullThickTorus4D \ SwarmV5.close3ChordBall (r_H / 2))
  let K_far_C : Set M := C.disc.core '' {u : ClosedD2 | r_H / 2 ≤ ‖(u : Euc 2) - G.u_s‖}
  have hKfarT_cl : IsClosed K_far_T :=
    ((SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.diff
      (SwarmV5.isOpen_close3ChordBall (r_H / 2))).image_of_continuousOn
      (T_par.htor_cd.continuousOn.mono (sdiff_subset.trans T_par.htor_dom_full))).isClosed
  have hKfarC_cl : IsClosed K_far_C := by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    exact ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      C.disc.core.continuous).isClosed
  have hSeg_all : ∀ t ∈ Set.Icc (0 : ℝ) G.L,
      G.E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])) ∉ (K_far_T ∪ K_far_C ∪ Z_avoid) := by
    intro t ht hmem
    rcases hmem with (hT | hC) | hZ
    · rcases hT with ⟨z, ⟨hz_full, hz_not⟩, hz_eq⟩
      have ⟨_, hzeq⟩ := G.hArc_end_iso t ht z hz_full hz_eq.symm
      subst hzeq
      have hinv := SwarmV5.close3ChordInv_torusChordMap (q := (0 : Euc 2)) (v := 0)
        (by simp) (by simp) (by simp)
      apply hz_not
      refine ⟨h00.symm ▸ hinv.1, ?_⟩
      rw [← h00, ← SwarmV5.close3ChordInv_fst, hinv.2, euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]
      exact half_pos hrH0
    · rcases hC with ⟨u, hu_far, hu_eq⟩
      have ⟨_, hu_eqs⟩ := G.hArc_start_iso t ht u hu_eq.symm
      change r_H / 2 ≤ ‖(u : Euc 2) - G.u_s‖ at hu_far
      rw [hu_eqs, sub_self, norm_zero] at hu_far
      linarith
    · exact G.hArc_avoid t ht hZ
  obtain ⟨R_cap, ε_cap, hRcap0, hRcap_le, hεcap0, hεcap_le, hBox_disj_all⟩ :=
    f3s2_guideBox_disj_closed_of_centerline G.hR₀ G.hε₀ (G.hE_cd.continuousOn.mono G.hBox_sub)
      ((hKfarT_cl.union hKfarC_cl).union hZ_cl) hSeg_all
  refine ⟨{
    l_t := G.l_t, α := G.α, ρ_par := G.ρ_par
    hα0 := G.hα0, hα := G.hα, hρ0 := G.hρ0, hρ := G.hρ
    E := G.E, U_E := G.U_E
    hUE_open := G.hUE_open, hE_cd := G.hE_cd, hE_bij := G.hE_bij, hE_inj := G.hE_inj
    L := G.L, R_cap := R_cap, ε_cap := ε_cap, r_H := r_H
    r_start_max := G.r_start_max, ρ_max_in := G.ρ_max_in
    hL := G.hL, hRcap := hRcap0, hεcap := hεcap0, hrH0 := hrH0, hrH_lt := hrH_lt
    hrs_max := G.hrs_max, hρ_max_in := G.hρ_max_in
    hBox_sub := (f3s2_close3GuideBox_mono hRcap_le hεcap_le).trans G.hBox_sub
    u_s := G.u_s, hu_s_rH := hus_rH
    H_start := H_start, H_end := H_end
    hHs_cd := hHs_cd.mono (Metric.ball_subset_ball hrH_s)
    hHs0 := hHs0, hHs_bij := hHs_bij, hAs_bij := hAs_bij
    hHs_axis := fun u hu0 hult => hHs_ax u hu0 (lt_of_lt_of_le hult hrH_s)
    hHs_sub := fun z hz => by
      have h := (hHs_lift z (Metric.ball_subset_ball hrH_s hz)).1
      rwa [h00, zero_add] at h
    hHs_eq := fun u v huv => by
      have h := (hHs_lift _ (Metric.ball_subset_ball hrH_s huv)).2
      rw [h00, zero_add] at h
      simpa [G_start, shiftS, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hHe_cd := hHe_cd.mono (Metric.ball_subset_ball hrH_e)
    hHe0 := hHe0, hHe_bij := hHe_bij, hAe_bij := hAe_bij
    hHe_axis := fun u hu0 hult => hHe_ax u hu0 (lt_of_lt_of_le hult hrH_e)
    hHe_sub := fun z hz => (hHe_lift z (Metric.ball_subset_ball hrH_e hz)).1
    hHe_eq := fun u v huv => by
      have h := (hHe_lift _ (Metric.ball_subset_ball hrH_e huv)).2
      simpa [G_end, refl4, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    hBox_disj_far := hBox_disj_all.mono_right (subset_union_left.trans subset_union_left)
    hHollowBox_disj_core_far :=
      (hBox_disj_all.mono_right (subset_union_right.trans subset_union_left)).symm.mono_right
        (Set.image_mono f3s2_close3HollowGuideBox_sub_box)
    hTorus_disj_core := G.hTorus_disj_core },
    rfl, rfl, rfl, rfl, rfl, hRcap_le, hεcap_le, rfl, rfl,
    hBox_disj_all.mono_right subset_union_right⟩

end Sublemma2RouteEngine

/-! ## Section 3: Native-Scale Guide-Route Control Diameter -/

section GuideRouteDiameter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every lifted parallel torus `swarmLiftParTorus` sits inside `(Qv.Q.cornerChart l).chart.imgBall`. -/
lemma f3s2_parTorus_subset_cornerImgBall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ⊆
      (Qv.Q.cornerChart l).chart.imgBall := by
  rintro _ ⟨z, hz, rfl⟩
  rw [(SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap_eq z]
  exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
    ⟨swarmParTorusMap sgn α ρ z,
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn hα hρ0 hρ hz), rfl⟩

/-- **Native-Scale Guide-Route `hollowEnv` Control Diameter**:
If a guide route `R : SwarmV5Close.SwarmV5CloseTransversePunctureRoute Qv hLift C` at native
`stage4TwoRoundEta_v4 η_fill` has its closed guide box inside a controlled set `N_box` of diameter
`< f3s2NativeFillRadius η_fill`, then `R.hollowEnv` has
`HasControlDiameter r (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)) R.hollowEnv`! -/
theorem f3s2_route_hollowEnv_small_native
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    {C : SmoothCap4D b}
    (R : SwarmV5Close.SwarmV5CloseTransversePunctureRoute Qv hLift C)
    {N_box : Set M}
    (hBox_sub : R.E '' SwarmV5.close3GuideBox R.L R.R_cap R.ε_cap ⊆ N_box)
    (hN_small : HasControlDiameter r (f3s2NativeFillRadius η_fill) N_box) :
    HasControlDiameter r
      (SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      R.hollowEnv := by
  let η_top := SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)
  have hα16 : |R.α| ≤ 1 / 16 := by rw [abs_of_pos R.hα0]; linarith [R.hα]
  have hρ32 : R.ρ_par ≤ 1 / 32 := by linarith [R.hα, R.hρ]
  let T_par := SwarmV5.swarmLiftParTorus Qv hLift R.l_t false hα16 R.hρ0 hρ32
  have hBall_small : HasControlDiameter r (f3s2NativeFillRadius η_fill)
      (Qv.Q.cornerChart R.l_t).chart.imgBall :=
    hasControlDiameter_mono_radius (f3s2_scale_pieceRadius_le_nativeFill η_fill)
      (Qv.Q.cornerChart R.l_t).imgBall_small
  let z_mid : M := R.E (euc2ProdToEuc4 (0, WithLp.toLp 2 ![R.L, 0]))
  have hz_box : z_mid ∈ N_box := hBox_sub ⟨euc2ProdToEuc4 (0, WithLp.toLp 2 ![R.L, 0]), by
    refine ⟨?_, ?_, ?_⟩
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, R.hRcap.le]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4]; constructor <;> linarith [R.hL, R.hεcap]
    · simp [euc4ToEuc2Prod_euc2ProdToEuc4, R.hεcap.le], rfl⟩
  have hz_ball : z_mid ∈ (Qv.Q.cornerChart R.l_t).chart.imgBall := by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by ext i; fin_cases i <;> rfl
    have heq : z_mid = T_par.torusMap (torusChordMap 0) := by
      have h := R.hHe_eq 0 0 (by rw [h00]; exact Metric.mem_ball_self R.hrH0)
      rw [h00, R.hHe0, add_zero] at h
      have htg0 : tgReflX2D false 0 = 0 := by ext i; fin_cases i <;> simp [tgReflX2D]
      rw [htg0, h00] at h
      exact h
    rw [heq]
    exact f3s2_parTorus_subset_cornerImgBall Qv hLift R.l_t false hα16 R.hρ0 hρ32
      ⟨torusChordMap 0, by rw [← h00]; exact torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp), rfl⟩
  have hHol_sub : R.hollowEnv ⊆ N_box ∪ (Qv.Q.cornerChart R.l_t).chart.imgBall := by
    refine union_subset ((Set.image_mono f3s2_close3HollowGuideBox_sub_box).trans
      (hBox_sub.trans subset_union_left)) ?_
    exact ((Set.image_mono fun _ hp => hp.1).trans
      (f3s2_parTorus_subset_cornerImgBall Qv hLift R.l_t false hα16 R.hρ0 hρ32)).trans
      subset_union_right
  refine HasControlDiameter.mono hHol_sub ?_
  intro x hx y hy
  let p : Fin 4 → HalfLine := ![r x, r z_mid, r z_mid, r y]
  have hstep : ∀ i : Fin 3,
      dist (p i.castSucc) (p i.succ) < chainControlRadius η_top 3 (by omega) (p i.castSucc) := by
    intro i; fin_cases i
    · change dist (r x) (r z_mid) < f3s2NativeFillRadius η_fill (r x)
      rcases hx with hxN | hxB
      · exact hN_small x hxN z_mid hz_box
      · exact hBall_small x hxB z_mid hz_ball
    · change dist (r z_mid) (r z_mid) < f3s2NativeFillRadius η_fill (r z_mid)
      rw [dist_self]; exact (f3s2NativeFillRadius η_fill).pos _
    · change dist (r z_mid) (r y) < f3s2NativeFillRadius η_fill (r z_mid)
      rcases hy with hyN | hyB
      · exact hN_small z_mid hz_box y hyN
      · exact hBall_small z_mid hz_ball y hyB
  exact (chainControlRadius_step_bound η_top (by omega : 1 ≤ 3) (k := 3) (le_refl 3) p hstep).trans_lt
    (chainControlRadius_mul_lt η_top (by omega : 1 ≤ 3) (r x))

end GuideRouteDiameter

#print axioms f3s2_sub2_centerlineGuideRouteEngine
#print axioms f3s2_route_hollowEnv_small_native

end Poincare4DModern.Core
