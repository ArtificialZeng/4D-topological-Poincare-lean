import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5d): Simultaneous Multi-Disc Cap Tubing
(`OAI_SwarmP1BDirect_Step1_MultiCapTube4D`)

Exports `step1_cap_multi_tube_into_caps`: given a `SmoothCap4D b`, `m` pairwise-disjoint embedded
interior discs `closedBall (x_s k) (4 * r_k k)` of `C`, matched tube necks `φ_tube k`, and target
caps `D_tgt k`, replaces all `m` inner discs `closedBall (x_s k) (r_k k)` simultaneously by calling
`smooth_cap_tube_into_cap` once on each local embedded disc `closedBall (x_s k) ((9 / 4) * r_k k)`
and patching all `m` seams via `glueSmooth4DAlongSeam` + `extend_contMDiffOn_standardHandle_to_euc4`,
yielding exact punctured-cap range control without iterative cross-contamination.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section MultiDiscCapTubing

set_option maxHeartbeats 800000 in
/-- **Simultaneous Multi-Disc Cap Tubing (`step1_cap_multi_tube_into_caps`)**:
Replaces `m` pairwise-disjoint inner discs `closedBall (x_s k) (r_k k)` of `C : SmoothCap4D b`
simultaneously with matched tube necks `φ_tube k` and target caps `D_tgt k`, returning `C' : SmoothCap4D b`
whose range lies strictly inside
`(C outside ⋃ k, B(x_s k, r_k k)) ∪ ⋃ k, (V_col k ∪ V_in k ∪ tubeImg k ∪ Set.range (D_tgt k))`. -/
theorem step1_cap_multi_tube_into_caps
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {m : ℕ} (x_s : Fin m → Euc2) (r_k L wScale : Fin m → ℝ)
    (hrk0 : ∀ k, 0 < r_k k)
    (hx_in : ∀ k, ‖x_s k‖ + 4 * r_k k < 1)
    (hx_disj : Pairwise fun k₁ k₂ => 4 * r_k k₁ + 4 * r_k k₂ < ‖x_s k₁ - x_s k₂‖)
    (hC_inj_ball : ∀ k, Set.InjOn C.disc.extMap
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hL : ∀ k, 0 < L k) (hw0 : ∀ k, 0 < wScale k) (hw : ∀ k, wScale k ≤ tubeMaxWidth)
    (U_tube : Fin m → Set Euc4) (φ_tube : Fin m → Euc4 → M)
    (b_tgt : Fin m → FramedDiskBoundary M K) (D_tgt : ∀ k : Fin m, SmoothCap4D (b_tgt k))
    (V_col V_in : Fin m → Set M)
    (hUtube_open : ∀ k, IsOpen (U_tube k))
    (hVcol_open : ∀ k, IsOpen (V_col k)) (hVin_open : ∀ k, IsOpen (V_in k))
    (hTube_sub : ∀ k, tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k)
    (hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k))
    (hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w))
    (hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOuter_match : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube k (tubeNeck4D 1 (L k) (wScale k) z) = C.disc.extMap (affDisc4D (x_s k) (r_k k) z))
    (hInner_match : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube k (tubeNeck4D 1 (L k) (wScale k) z) =
        (D_tgt k).flipV.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
    (hTube_K : ∀ k, Disjoint (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) K)
    (hTube_bdy : ∀ k, Disjoint (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) (Set.range b.map))
    (hTube_disj_Cband : ∀ k, Disjoint
      (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (C.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
        ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDtgt_disj_tube : ∀ k, Disjoint
      ((D_tgt k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hDtgt_disj_Cband : ∀ k, Disjoint
      (Set.range (D_tgt k).disc.framing)
      (C.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
        ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDtgt_disj_bdy : ∀ k, Disjoint (Set.range (D_tgt k).disc.framing) (Set.range b.map))
    (hVcol_band : ∀ k, C.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
      ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ (9 / 4 : ℝ) * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_col k)
    (hVcol_K : ∀ k, Disjoint (V_col k) K) (hVcol_bdy : ∀ k, Disjoint (V_col k) (Set.range b.map))
    (hVin_seam : ∀ k, Set.range (b_tgt k).map ⊆ V_in k)
    (hVin_K : ∀ k, Disjoint (V_in k) K) (hVin_bdy : ∀ k, Disjoint (V_in k) (Set.range b.map))
    (hVin_disj_Cband : ∀ k, Disjoint (V_in k)
      (C.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
        ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) :
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, (∀ k : Fin m, (27 / 8 : ℝ) * r_k k ≤ ‖(p.1 : Euc2) - x_s k‖) →
        C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆
        (C.disc.framing '' {p : StandardHandle | ∀ k : Fin m, r_k k ≤ ‖(p.1 : Euc2) - x_s k‖}) ∪
        ⋃ k : Fin m, (V_col k ∪ V_in k ∪
          (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
          Set.range (D_tgt k).disc.framing) := by
  classical
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  -- Step 1: Open neighborhood `U₀ ⊇ handleToEuc4 '' StandardHandle` where `C.disc.extMap` has bijective `fderiv`.
  have hUC_open : ∃ U₀ : Set Euc4, IsOpen U₀ ∧
      handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U₀ ∧
      ∀ z ∈ U₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
        ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
      intro p
      let z₀ := handleToEuc4 p
      let e := chartAt Euc4 (C.disc.extMap z₀)
      have hz₀_src : C.disc.extMap z₀ ∈ e.source := mem_chart_source Euc4 _
      let V₀ : Set Euc4 := C.disc.extMap ⁻¹' e.source
      have hV₀_open : IsOpen V₀ := e.open_source.preimage C.disc.contMDiff_extMap.continuous
      have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) V₀ :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
            C.disc.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
      have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) V₀ := by
        have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ C.disc.extMap)) V₀ :=
          hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
        have hmat : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) := by
          refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
          have heval : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
              (L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
          simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
        have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) =
            (fun L : Euc4 →L[ℝ] Euc4 =>
              Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) ∘ (fderiv ℝ (e ∘ C.disc.extMap)) := by
          funext z; exact (LinearMap.det_toMatrix _ _).symm
        rw [hEq]; exact hmat.comp_continuousOn hfd_cont
      let V : Set Euc4 := V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0}
      refine ⟨V, hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨hz₀_src, ?_⟩, fun z hz => ?_⟩
      · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ C.disc.extMap) z₀).toLinearMap (C.bij_fderiv p)
        have hunit : IsUnit (fderiv ℝ (e ∘ C.disc.extMap) z₀).toLinearMap :=
          ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
            LinearMap.ext fun x => eqv.apply_symm_apply x,
            LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
        exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
      · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
        have hinj_e : Function.Injective (fderiv ℝ (e ∘ C.disc.extMap) z) := fun a b hab => by
          have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
          change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) a =
              ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) b at h1
          have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap = 1 := by
            rw [← hu]; exact Units.inv_mul u
          simpa [hinv] using h1
        have hbij_e : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) z) :=
          ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
        exact (bijective_fderiv_iff_chart_4d C.disc.contMDiff_extMap.contMDiffAt
          (IsManifold.chart_mem_maximalAtlas _) hz.1).mpr hbij_e
    choose V hV_open hV_mem hV_bij using hpt
    refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, ?_, fun z hz => ?_⟩
    · rintro _ ⟨p, -, rfl⟩; exact mem_iUnion.mpr ⟨p, hV_mem p⟩
    · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp
  obtain ⟨U₀, hU₀_open, hHandle_sub_U₀, hU₀_bij⟩ := hUC_open
  -- Step 2: For each `k : Fin m` independently, build the local replaced cap on `closedBall (x_s k) ((9/4) * r_k k)`
  -- via `smooth_cap_tube_into_cap` and glue it smoothly onto `C` across `‖u - x_s k‖ = (9/4) * r_k k`!
  have hPerK : ∀ k : Fin m,
      let R_k := (9 / 4 : ℝ) * r_k k
      ∃ (δ_k : ℝ) (W_k : Set Euc4) (F_glue_k : Euc4 → M),
        0 < δ_k ∧ δ_k ≤ 1 / 8 ∧ IsOpen W_k ∧
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_k ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_glue_k W_k ∧
        (∀ z ∈ W_k, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_glue_k z) ∘ F_glue_k) z)) ∧
        (∀ z ∈ W_k, 5 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ → F_glue_k z = C.disc.extMap (affDisc4D (x_s k) R_k z)) ∧
        (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
          F_glue_k z ∈
            (C.disc.framing '' {q : StandardHandle | r_k k ≤ ‖(q.1 : Euc2) - x_s k‖ ∧ ‖(q.1 : Euc2) - x_s k‖ ≤ (27 / 8 : ℝ) * r_k k}) ∪
            V_col k ∪ V_in k ∪ (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' K_ann)) ∪
            Set.range (D_tgt k).disc.framing) := by
    intro k
    let R_k : ℝ := (9 / 4 : ℝ) * r_k k
    have hRk0 : 0 < R_k := by dsimp only [R_k]; linarith [hrk0 k]
    have haff_norm : ∀ z : Euc4,
        ‖(euc4ToEuc2Prod (affDisc4D (x_s k) R_k z)).1 - x_s k‖ = R_k * ‖(euc4ToEuc2Prod z).1‖ ∧
        (euc4ToEuc2Prod (affDisc4D (x_s k) R_k z)).2 = (euc4ToEuc2Prod z).2 := fun z => by
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hRk0, and_self]
    have haff_mem_handle : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        ∃ p : StandardHandle, affDisc4D (x_s k) R_k z = handleToEuc4 p ∧
          ‖(p.1 : Euc2) - x_s k‖ = R_k * ‖(euc4ToEuc2Prod z).1‖ := fun z hz1 hz2 => by
      have hnorm : ‖x_s k + R_k • (euc4ToEuc2Prod z).1‖ ≤ 1 := by
        calc ‖x_s k + R_k • (euc4ToEuc2Prod z).1‖ ≤ ‖x_s k‖ + ‖R_k • (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
          _ = ‖x_s k‖ + R_k * ‖(euc4ToEuc2Prod z).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRk0]
          _ ≤ ‖x_s k‖ + R_k * (3 / 2) := by nlinarith [hz1, hRk0]
          _ ≤ 1 := by dsimp only [R_k]; linarith [hx_in k, hrk0 k]
      refine ⟨(⟨x_s k + R_k • (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hnorm⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), rfl, ?_⟩
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hRk0]
    have haff_sub_4 : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        ‖(euc4ToEuc2Prod (affDisc4D (x_s k) R_k z)).1 - x_s k‖ ≤ 4 * r_k k ∧
        ‖(euc4ToEuc2Prod (affDisc4D (x_s k) R_k z)).2‖ ≤ 1 := fun z hz1 hz2 => by
      rw [(haff_norm z).1, (haff_norm z).2]
      exact ⟨by dsimp only [R_k]; nlinarith [hrk0 k], hz2⟩
    have hloc_inj_H : Set.InjOn (fun p : StandardHandle => C.disc.extMap (affDisc4D (x_s k) R_k (handleToEuc4 p))) Set.univ := by
      intro p₁ _ p₂ _ hEq
      have h1 := haff_sub_4 (handleToEuc4 p₁) (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p₁.1.2).trans (by norm_num))
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2)
      have h2 := haff_sub_4 (handleToEuc4 p₂) (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p₂.1.2).trans (by norm_num))
        (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2)
      have hEqA := hC_inj_ball k h1 h2 hEq
      have hEqE := congrArg (affDisc4DInv (x_s k) R_k) hEqA
      rw [affDisc4D_leftInv (x_s k) hRk0.ne', affDisc4D_leftInv (x_s k) hRk0.ne'] at hEqE
      exact isEmbedding_handleToEuc4.injective hEqE
    have hloc_cont : Continuous (fun p : StandardHandle => C.disc.extMap (affDisc4D (x_s k) R_k (handleToEuc4 p))) :=
      C.disc.contMDiff_extMap.continuous.comp ((contDiff_affDisc4D (x_s k) R_k).continuous.comp isEmbedding_handleToEuc4.continuous)
    let b_loc : FramedDiskBoundary M K :=
      { map := fun q : attachingRegion => C.disc.extMap (affDisc4D (x_s k) R_k (handleToEuc4 q.1))
        isEmbedding := by
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
          have : CompactSpace StandardHandle := inferInstance
          have hAttCpt : IsCompact {p : StandardHandle | (p.1 : Euc2) ∈ Metric.sphere (0 : Euc2) 1} :=
            (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
          have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hAttCpt
          exact ((hloc_cont.comp continuous_subtype_val).isClosedEmbedding fun q₁ q₂ h =>
            Subtype.ext (hloc_inj_H (mem_univ _) (mem_univ _) h)).isEmbedding
        disjoint_obstacle := by
          rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hK
          dsimp only at hK
          obtain ⟨p, hp, _⟩ := haff_mem_handle (handleToEuc4 q.1)
            (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp q.1.1.2).trans (by norm_num))
            (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2)
          rw [hp, C.disc.extMap_eq] at hK
          exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hK }
    let C_loc : SmoothCap4D b_loc :=
      { disc :=
          { framing := ⟨fun p => C.disc.extMap (affDisc4D (x_s k) R_k (handleToEuc4 p)), hloc_cont⟩
            agrees_boundary := fun _ => rfl
            disjoint_K := by
              rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
              change C.disc.extMap (affDisc4D (x_s k) R_k (handleToEuc4 p)) ∈ K at hK
              obtain ⟨q, hq, _⟩ := haff_mem_handle (handleToEuc4 p)
                (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans (by norm_num))
                (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
              rw [hq, C.disc.extMap_eq] at hK
              exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, rfl⟩ hK
            locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, hloc_inj_H⟩
            extMap := C.disc.extMap ∘ affDisc4D (x_s k) R_k
            contMDiff_extMap := C.disc.contMDiff_extMap.comp (contDiff_affDisc4D (x_s k) R_k).contMDiff
            extMap_eq := fun _ => rfl }
        bij_fderiv := fun p => by
          obtain ⟨q, hq, _⟩ := haff_mem_handle (handleToEuc4 p)
            (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans (by norm_num))
            (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
          let z := handleToEuc4 p
          let e := chartAt Euc4 (C.disc.extMap (affDisc4D (x_s k) R_k z))
          have hcd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (affDisc4D (x_s k) R_k z) :=
            contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)
          change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ affDisc4D (x_s k) R_k) z)
          rw [fderiv_comp z (hcd.differentiableAt (by simp)) ((contDiff_affDisc4D (x_s k) R_k).differentiable (by simp) z)]
          exact (hq ▸ C.bij_fderiv q).comp (affDisc4D_bijective_fderiv (x_s k) hRk0.ne' z)
        open_disj_bdy := by
          rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
          have hpq := hloc_inj_H (mem_univ _) (mem_univ _) hEq.symm
          have h1 : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
          have h2 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          rw [hpq] at h1; linarith }
    let K_outer_band : Set M := C.disc.extMap '' {z : Euc4 | R_k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
      ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ (27 / 8 : ℝ) * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
    have hKouter_cl : IsClosed K_outer_band := by
      have hsub_cl : IsClosed {z : Euc4 | R_k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
          ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ (27 / 8 : ℝ) * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
        (isClosed_le continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
          ((isClosed_le (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))
      have hsub_cpt : IsCompact {z : Euc4 | R_k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
          ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ (27 / 8 : ℝ) * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
        (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hsub_cl fun z hz => by
          rw [mem_closedBall_zero_iff]
          have h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
            have := norm_add_le ((euc4ToEuc2Prod z).1 - x_s k) (x_s k)
            rw [sub_add_cancel] at this; linarith [hz.2.1, hx_in k, hrk0 k]
          have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
            simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
          nlinarith only [hsq, h1, hz.2.2, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
      exact (hsub_cpt.image C.disc.contMDiff_extMap.continuous).isClosed
    let V_out_in : Set M := V_col k \ K_outer_band
    have hVout_in_open : IsOpen V_out_in := (hVcol_open k).sdiff hKouter_cl
    have haff_comp : ∀ z : Euc4, affDisc4D (x_s k) R_k (affDisc4D 0 (4 / 9 : ℝ) z) = affDisc4D (x_s k) (r_k k) z := fun z => by
      dsimp only [affDisc4D, R_k]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, smul_smul,
        show (9 / 4 : ℝ) * r_k k * (4 / 9) = r_k k by ring]
    have hCloc_collar_img : C_loc.disc.extMap '' {z : Euc4 | 4 / 9 ≤ ‖(euc4ToEuc2Prod z).1 - 0‖ ∧
        ‖(euc4ToEuc2Prod z).1 - 0‖ ≤ (3 / 2 : ℝ) * (4 / 9) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
        C.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
          ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
      rintro _ ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      rw [sub_zero] at h1 h2
      refine ⟨affDisc4D (x_s k) R_k z, ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [(haff_norm z).1]; dsimp only [R_k]; nlinarith [hrk0 k]
      · rw [(haff_norm z).1]; dsimp only [R_k]; nlinarith [hrk0 k]
      · rw [(haff_norm z).2]; exact h3
    have hbloc_sub_Cband : Set.range b_loc.map ⊆ C.disc.extMap '' {z : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod z).1 - x_s k‖ ∧
        ‖(euc4ToEuc2Prod z).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
      rintro _ ⟨q, rfl⟩
      have hq1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
        simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
      refine ⟨affDisc4D (x_s k) R_k (handleToEuc4 q.1), ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [(haff_norm _).1, hq1, mul_one]; dsimp only [R_k]; linarith [hrk0 k]
      · rw [(haff_norm _).1, hq1, mul_one]; dsimp only [R_k]; linarith [hrk0 k]
      · rw [(haff_norm _).2]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2
    -- Call `smooth_cap_tube_into_cap` ONCE on `C_loc` at `u₀ = 0, δ₀ = 4/9`!
    obtain ⟨C_loc', _, hCloc'_rng⟩ := smooth_cap_tube_into_cap C_loc (D_tgt k)
      (u₀ := 0) (δ₀ := 4 / 9) (by norm_num) (by simp; norm_num)
      (hL k) (hw0 k) (hw k) (hUtube_open k) hVout_in_open (hVin_open k)
      (hTube_sub k) (hφ_cd k) (hφ_bij k) (hφ_inj k)
      (fun z₁ hz₁ z₂ hz₂ hEq => by
        have h1' : ‖(euc4ToEuc2Prod z₁).1‖ ≤ 3 / 2 := by
          have hz1b : ‖(euc4ToEuc2Prod z₁).1 - 0‖ ≤ (3 / 2 : ℝ) * (4 / 9) := hz₁.2.1
          rw [sub_zero] at hz1b; linarith
        have h2' : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 3 / 2 := by
          have hz2b : ‖(euc4ToEuc2Prod z₂).1 - 0‖ ≤ (3 / 2 : ℝ) * (4 / 9) := hz₂.2.1
          rw [sub_zero] at hz2b; linarith
        have hEqA := hC_inj_ball k (haff_sub_4 z₁ h1' hz₁.2.2) (haff_sub_4 z₂ h2' hz₂.2.2) hEq
        have hEqE := congrArg (affDisc4DInv (x_s k) R_k) hEqA
        rwa [affDisc4D_leftInv (x_s k) hRk0.ne', affDisc4D_leftInv (x_s k) hRk0.ne'] at hEqE)
      (fun z hz1 hz2 => by rw [hOuter_match k z hz1 hz2, ← haff_comp z]; rfl)
      (hInner_match k) (hTube_K k)
      ((hTube_disj_Cband k).mono_right hbloc_sub_Cband)
      ((hTube_disj_Cband k).mono_right hCloc_collar_img)
      (hDtgt_disj_tube k)
      ((hDtgt_disj_Cband k).mono_right hCloc_collar_img)
      ((hDtgt_disj_Cband k).mono_right hbloc_sub_Cband)
      (by
        rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [sub_zero] at hz1
        have hmem_v : C.disc.extMap (affDisc4D (x_s k) R_k z) ∈ V_col k := by
          apply hVcol_band k
          refine ⟨affDisc4D (x_s k) R_k z, ⟨?_, ?_, ?_⟩, rfl⟩
          · rw [(haff_norm z).1, hz1]; dsimp only [R_k]; linarith [hrk0 k]
          · rw [(haff_norm z).1, hz1]; dsimp only [R_k]; linarith [hrk0 k]
          · rw [(haff_norm z).2]; exact hz2
        refine ⟨hmem_v, ?_⟩
        rintro ⟨w, ⟨hw1, hw2, hw3⟩, hEq⟩
        have hb1 := haff_sub_4 z (by linarith) hz2
        have hb2 : ‖(euc4ToEuc2Prod w).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1 :=
          ⟨by linarith [hrk0 k], hw3⟩
        have hzw := hC_inj_ball k hb2 hb1 hEq
        have hnorm : ‖(euc4ToEuc2Prod w).1 - x_s k‖ = r_k k := by
          rw [hzw, (haff_norm z).1, hz1]; dsimp only [R_k]; ring
        dsimp only [R_k] at hw1; linarith [hrk0 k])
      ((hVcol_K k).mono_left sdiff_subset)
      (by
        rw [Set.disjoint_left]; intro y hyV hyb
        exact hyV.2 (by
          rcases hyb with ⟨q, rfl⟩
          have hq1 : ‖(euc4ToEuc2Prod (handleToEuc4 q.1)).1‖ = 1 := by
            simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp q.2
          refine ⟨affDisc4D (x_s k) R_k (handleToEuc4 q.1), ⟨?_, ?_, ?_⟩, rfl⟩
          · rw [(haff_norm _).1, hq1, mul_one]
          · rw [(haff_norm _).1, hq1, mul_one]; dsimp only [R_k]; linarith [hrk0 k]
          · rw [(haff_norm _).2]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2))
      (hVin_seam k) (hVin_K k)
      ((hVin_disj_Cband k).mono_right hbloc_sub_Cband)
      ((hVin_disj_Cband k).mono_right hCloc_collar_img)
    have hUin_ex : ∃ Uin : Set Euc4, IsOpen Uin ∧
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uin ∧
        ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (C_loc'.disc.extMap z) ∘ C_loc'.disc.extMap) z) := by
      have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
          ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (C_loc'.disc.extMap z) ∘ C_loc'.disc.extMap) z) := by
        intro p
        let z₀ := handleToEuc4 p
        let e := chartAt Euc4 (C_loc'.disc.extMap z₀)
        let V₀ : Set Euc4 := C_loc'.disc.extMap ⁻¹' e.source
        have hV₀_open : IsOpen V₀ := e.open_source.preimage C_loc'.disc.contMDiff_extMap.continuous
        have hcd : ContDiffOn ℝ ∞ (e ∘ C_loc'.disc.extMap) V₀ :=
          contMDiffOn_iff_contDiffOn.mp
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
              C_loc'.disc.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
        have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C_loc'.disc.extMap) z).toLinearMap) V₀ := by
          have hfd_cont := hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
          have hmat : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
              Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) := by
            refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
            have heval : Continuous (fun L : Euc4 →L[ℝ] Euc4 =>
                (L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
              (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
            simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
          have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ C_loc'.disc.extMap) z).toLinearMap) =
              (fun L : Euc4 →L[ℝ] Euc4 =>
                Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
                  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap)) ∘ (fderiv ℝ (e ∘ C_loc'.disc.extMap)) := by
            funext z; exact (LinearMap.det_toMatrix _ _).symm
          rw [hEq]; exact hmat.comp_continuousOn hfd_cont
        let V : Set Euc4 := V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C_loc'.disc.extMap) z).toLinearMap ≠ 0}
        refine ⟨V, hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
        · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ C_loc'.disc.extMap) z₀).toLinearMap (C_loc'.bij_fderiv p)
          have hunit : IsUnit (fderiv ℝ (e ∘ C_loc'.disc.extMap) z₀).toLinearMap :=
            ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
              LinearMap.ext fun x => eqv.apply_symm_apply x,
              LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
          exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
        · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
          have hinj_e : Function.Injective (fderiv ℝ (e ∘ C_loc'.disc.extMap) z) := fun a b hab => by
            have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
            change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C_loc'.disc.extMap) z).toLinearMap) a =
                ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C_loc'.disc.extMap) z).toLinearMap) b at h1
            have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C_loc'.disc.extMap) z).toLinearMap = 1 := by
              rw [← hu]; exact Units.inv_mul u
            simpa [hinv] using h1
          have hbij_e : Function.Bijective (fderiv ℝ (e ∘ C_loc'.disc.extMap) z) :=
            ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
          exact (bijective_fderiv_iff_chart_4d C_loc'.disc.contMDiff_extMap.contMDiffAt
            (IsManifold.chart_mem_maximalAtlas _) hz.1).mpr hbij_e
      choose V hV_open hV_mem hV_bij using hpt
      refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, fun z hz => ?_, fun z hz => ?_⟩
      · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
        have hpz : handleToEuc4 p = z := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
        exact mem_iUnion.mpr ⟨p, hpz ▸ hV_mem p⟩
      · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp
    obtain ⟨Uin_k, hUin_open, hUin_sub, hUin_bij⟩ := hUin_ex
    let Uout_k : Set Euc4 := affDisc4D (x_s k) R_k ⁻¹' U₀
    have hUout_open : IsOpen Uout_k := hU₀_open.preimage (contDiff_affDisc4D (x_s k) R_k).continuous
    let F_out_k : Euc4 → M := C.disc.extMap ∘ affDisc4D (x_s k) R_k
    have hFout_bij : ∀ z ∈ Uout_k, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out_k z) ∘ F_out_k) z) := fun z hz => by
      let e := chartAt Euc4 (F_out_k z)
      have hcd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (affDisc4D (x_s k) R_k z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D (x_s k) R_k z)
            C.disc.contMDiff_extMap.contMDiffAt)
      change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ affDisc4D (x_s k) R_k) z)
      rw [fderiv_comp z (hcd.differentiableAt (by simp)) ((contDiff_affDisc4D (x_s k) R_k).differentiable (by simp) z)]
      exact (hU₀_bij _ hz).comp (affDisc4D_bijective_fderiv (x_s k) hRk0.ne' z)
    have hDisj_loc_outer : Disjoint
        (C_loc'.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
        (F_out_k '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
      rw [Set.disjoint_left]
      rintro y ⟨z₁, ⟨hz1, hz2⟩, rfl⟩ ⟨z₂, ⟨hw1, hw2, hw3⟩, hEq⟩
      let p₁ : StandardHandle := (⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
        ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz2⟩)
      have hp1z : handleToEuc4 p₁ = z₁ := by dsimp [p₁, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z₁
      have hy_open : C_loc'.disc.extMap z₁ ∈ C_loc'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨p₁, mem_ball_zero_iff.mpr hz1, by rw [← C_loc'.disc.extMap_eq, hp1z]⟩
      have hy_band : F_out_k z₂ ∈ C.disc.extMap '' {w : Euc4 | r_k k ≤ ‖(euc4ToEuc2Prod w).1 - x_s k‖ ∧
          ‖(euc4ToEuc2Prod w).1 - x_s k‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
        refine ⟨affDisc4D (x_s k) R_k z₂, ⟨?_, ?_, ?_⟩, rfl⟩
        · rw [(haff_norm z₂).1]; dsimp only [R_k]; nlinarith [hrk0 k]
        · rw [(haff_norm z₂).1]; dsimp only [R_k]; nlinarith [hrk0 k]
        · rw [(haff_norm z₂).2]; exact hw3
      have hy_outer : F_out_k z₂ ∈ K_outer_band := by
        refine ⟨affDisc4D (x_s k) R_k z₂, ⟨?_, ?_, ?_⟩, rfl⟩
        · rw [(haff_norm z₂).1]; nlinarith [hRk0]
        · rw [(haff_norm z₂).1]; dsimp only [R_k]; nlinarith [hrk0 k]
        · rw [(haff_norm z₂).2]; exact hw3
      have hy_rng := hCloc'_rng ⟨p₁, by rw [← C_loc'.disc.extMap_eq, hp1z]⟩
      rcases hy_rng with ((((hCloc | hVout) | hVin) | hTube) | hDtgt)
      · rcases hCloc with ⟨q, hq, hEqQ⟩
        have hEqA := hC_inj_ball k
          (haff_sub_4 (handleToEuc4 q) (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp q.1.2).trans (by norm_num))
            (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2))
          (haff_sub_4 z₂ (by linarith) hw3) (hEqQ.trans hEq.symm)
        have hqz := congrArg (affDisc4DInv (x_s k) R_k) hEqA
        rw [affDisc4D_leftInv (x_s k) hRk0.ne', affDisc4D_leftInv (x_s k) hRk0.ne'] at hqz
        have hnorm_eq : ‖(q.1 : Euc2)‖ = ‖(euc4ToEuc2Prod z₂).1‖ := by
          have := congrArg (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) hqz
          simpa [handleToEuc4] using this
        have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (by linarith)
        let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact Set.disjoint_left.mp C_loc'.open_disj_bdy hy_open ⟨qa, hEqQ⟩
      · exact hVout.2 (hEq ▸ hy_outer)
      · exact Set.disjoint_left.mp (hVin_disj_Cband k) hVin (hEq ▸ hy_band)
      · rcases hTube with ⟨_, ⟨w, ⟨hw1', hw2', hw3'⟩, rfl⟩, hEqT⟩
        by_cases hlt1 : ‖(euc4ToEuc2Prod w).1‖ < 1
        · exact Set.disjoint_left.mp (hTube_disj_Cband k) ⟨_, ⟨w, ⟨hw1', hlt1, hw3'⟩, rfl⟩, hEqT⟩ (hEq ▸ hy_band)
        · have heq1 : ‖(euc4ToEuc2Prod w).1‖ = 1 := le_antisymm hw2' (not_lt.mp hlt1)
          rw [hOuter_match k w heq1 hw3'] at hEqT
          have hwb : ‖(euc4ToEuc2Prod (affDisc4D (x_s k) (r_k k) w)).1 - x_s k‖ = r_k k := by
            simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hrk0 k), heq1, mul_one]
          have hEqA := hC_inj_ball k
            ⟨by linarith [hwb, hrk0 k], by simpa [affDisc4D] using hw3'⟩
            (haff_sub_4 z₂ (by linarith) hw3) (hEqT.trans hEq.symm)
          have hnorm := congrArg (fun u : Euc4 => ‖(euc4ToEuc2Prod u).1 - x_s k‖) hEqA
          rw [hwb, (haff_norm z₂).1] at hnorm
          dsimp only [R_k] at hnorm; nlinarith [hrk0 k, hw1]
      · exact Set.disjoint_left.mp (hDtgt_disj_Cband k) hDtgt (hEq ▸ hy_band)
    obtain ⟨δ_k, W_k, F_glue_k, hδk0, hδk8, hWk_open, hWk_sub, hFg_cd, hFg_bij,
        hFg_in, hFg_out, hFg_V, hFg_out_img, _⟩ :=
      glueSmooth4DAlongSeam (ε₀ := 1 / 2) (ρ := 1) (by norm_num) le_rfl zero_lt_one le_rfl
        hUout_open hUin_open (hVcol_open k)
        (fun z hz => by
          obtain ⟨p, hp, _⟩ := haff_mem_handle z (by linarith [hz.2.1]) hz.2.2
          change affDisc4D (x_s k) R_k z ∈ U₀; rw [hp]; exact hHandle_sub_U₀ ⟨p, mem_univ _, rfl⟩)
        hUin_sub
        (C.disc.contMDiff_extMap.comp (contDiff_affDisc4D (x_s k) R_k).contMDiff).contMDiffOn
        hFout_bij
        (fun z₁ hz₁ z₂ hz₂ hEq => by
          have hEqA := hC_inj_ball k (haff_sub_4 z₁ (by linarith [hz₁.2.1]) hz₁.2.2)
            (haff_sub_4 z₂ (by linarith [hz₂.2.1]) hz₂.2.2) hEq
          have hEqE := congrArg (affDisc4DInv (x_s k) R_k) hEqA
          rwa [affDisc4D_leftInv (x_s k) hRk0.ne', affDisc4D_leftInv (x_s k) hRk0.ne'] at hEqE)
        C_loc'.disc.contMDiff_extMap.contMDiffOn hUin_bij
        (fun z hz1 hz2 => by
          let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
          have hpz : handleToEuc4 p.1 = z := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
          rw [← hpz, C_loc'.disc.extMap_eq, C_loc'.disc.agrees_boundary p]; rfl)
        hDisj_loc_outer
        (by
          rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
          apply hVcol_band k
          refine ⟨affDisc4D (x_s k) R_k z, ⟨?_, ?_, ?_⟩, rfl⟩
          · rw [(haff_norm z).1, hz1, mul_one]; dsimp only [R_k]; linarith [hrk0 k]
          · rw [(haff_norm z).1, hz1, mul_one]
          · rw [(haff_norm z).2]; exact hz2)
    refine ⟨δ_k, W_k, F_glue_k, hδk0, hδk8, hWk_open,
      (by convert hWk_sub using 2; ext z; norm_num), hFg_cd, hFg_bij,
      fun z hz h54 => hFg_out z hz (by linarith), fun z hz1 hz2 => ?_⟩
    have hzW : z ∈ W_k := hWk_sub ⟨by linarith, hz2⟩
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_k
    · rw [hFg_in z hzW h1]
      let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
      have hpz : handleToEuc4 p = z := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      have hmem := hCloc'_rng ⟨p, by rw [← C_loc'.disc.extMap_eq, hpz]⟩
      rcases hmem with ((((hCloc | hVout) | hVin) | hTube) | hDtgt)
      · rcases hCloc with ⟨q, hq, hEqQ⟩
        have hq' : (4 / 9 : ℝ) ≤ ‖(q.1 : Euc2)‖ := by simpa using hq
        obtain ⟨qC, hqC, hqC_norm⟩ := haff_mem_handle (handleToEuc4 q)
          (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp q.1.2).trans (by norm_num))
          (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2)
        refine Or.inl (Or.inl (Or.inl (Or.inl ⟨qC, ⟨?_, ?_⟩, ?_⟩)))
        · rw [hqC_norm]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, R_k]; nlinarith [hrk0 k, hq']
        · rw [hqC_norm]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, R_k]
          nlinarith [hrk0 k, mem_closedBall_zero_iff.mp q.1.2]
        · rw [← C.disc.extMap_eq, ← hqC]; exact hEqQ
      · exact Or.inl (Or.inl (Or.inl (Or.inr hVout.1)))
      · exact Or.inl (Or.inl (Or.inr hVin))
      · exact Or.inl (Or.inr hTube)
      · exact Or.inr hDtgt
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · exact Or.inl (Or.inl (Or.inl (Or.inr (hFg_V z h1.le h2 hz2))))
      · push Not at h2
        rcases hFg_out_img z h2.le (by linarith) hz2 with ⟨w, ⟨hw1, hw2, hw3⟩, hEqw⟩
        obtain ⟨qC, hqC, hqC_norm⟩ := haff_mem_handle w (by linarith) hw3
        refine Or.inl (Or.inl (Or.inl (Or.inl ⟨qC, ⟨?_, ?_⟩, ?_⟩)))
        · rw [hqC_norm]; dsimp only [R_k]; nlinarith [hrk0 k]
        · rw [hqC_norm]; dsimp only [R_k]; nlinarith [hrk0 k]
        · rw [← C.disc.extMap_eq, ← hqC]; exact hEqw
  choose δ_k W_k F_glue_k hδk0 _hδk8 hWk_open hWk_sub hFg_cd hFg_bij hFg_out hFg_rng using hPerK
  -- Step 3: Patch all `m` local gluings `F_glue_k k` simultaneously into `C.disc.extMap`!
  let R_k : Fin m → ℝ := fun k => (9 / 4 : ℝ) * r_k k
  have hRk0 : ∀ k, 0 < R_k k := fun k => by dsimp only [R_k]; linarith [hrk0 k]
  have hBall_pw : ∀ {k₁ k₂ : Fin m}, k₁ ≠ k₂ → ∀ z : Euc4,
      ‖(euc4ToEuc2Prod z).1 - x_s k₁‖ < (27 / 8 : ℝ) * r_k k₁ →
      (27 / 8 : ℝ) * r_k k₂ < ‖(euc4ToEuc2Prod z).1 - x_s k₂‖ := fun {k₁ k₂} hne z h1 => by
    have htri := norm_add_le (x_s k₁ - (euc4ToEuc2Prod z).1) ((euc4ToEuc2Prod z).1 - x_s k₂)
    rw [show x_s k₁ - (euc4ToEuc2Prod z).1 + ((euc4ToEuc2Prod z).1 - x_s k₂) = x_s k₁ - x_s k₂ by abel,
      norm_sub_rev (x_s k₁) (euc4ToEuc2Prod z).1] at htri
    linarith [hx_disj hne, hrk0 k₁, hrk0 k₂]
  let F_patch : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - x_s k‖ < (27 / 8 : ℝ) * r_k k then
      let k := Classical.choose h
      F_glue_k k (affDisc4DInv (x_s k) (R_k k) z)
    else C.disc.extMap z
  let V_in_k : Fin m → Set Euc4 := fun k =>
    (affDisc4DInv (x_s k) (R_k k) ⁻¹' W_k k) ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - x_s k‖ < (27 / 8 : ℝ) * r_k k}
  let V_out_all : Set Euc4 := U₀ ∩
    ⋂ k : Fin m, ({z : Euc4 | (45 / 16 : ℝ) * r_k k < ‖(euc4ToEuc2Prod z).1 - x_s k‖} ∩
      ((affDisc4DInv (x_s k) (R_k k) ⁻¹' W_k k) ∪ {z : Euc4 | (27 / 8 : ℝ) * r_k k < ‖(euc4ToEuc2Prod z).1 - x_s k‖}))
  have hVink_open : ∀ k, IsOpen (V_in_k k) := fun k =>
    ((hWk_open k).preimage (contDiff_affDisc4DInv (x_s k) (R_k k)).continuous).inter
      (isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const)
  have hVout_open : IsOpen V_out_all :=
    hU₀_open.inter (isOpen_iInter_of_finite fun k =>
      (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
        (((hWk_open k).preimage (contDiff_affDisc4DInv (x_s k) (R_k k)).continuous).union
          (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm)))
  have hFpatch_Vk : ∀ (k : Fin m) (z : Euc4), z ∈ V_in_k k →
      F_patch z = F_glue_k k (affDisc4DInv (x_s k) (R_k k) z) := fun k z hz => by
    have hz2 : ‖(euc4ToEuc2Prod z).1 - x_s k‖ < (27 / 8 : ℝ) * r_k k := hz.2
    have hex : ∃ j : Fin m, ‖(euc4ToEuc2Prod z).1 - x_s j‖ < (27 / 8 : ℝ) * r_k j := ⟨k, hz2⟩
    dsimp only [F_patch]; rw [dite_eq_left hex]
    have hk_eq : Classical.choose hex = k := by
      by_contra hne
      have hgt := hBall_pw hne z (Classical.choose_spec hex)
      linarith
    rw [hk_eq]
  have hFpatch_Vout : ∀ z ∈ V_out_all, F_patch z = C.disc.extMap z := fun z hz => by
    dsimp only [F_patch]
    by_cases hex : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - x_s k‖ < (27 / 8 : ℝ) * r_k k
    · rw [dite_eq_left hex]
      let k := Classical.choose hex
      have hlt : ‖(euc4ToEuc2Prod z).1 - x_s k‖ < (27 / 8 : ℝ) * r_k k := Classical.choose_spec hex
      have hzk := mem_iInter.mp hz.2 k
      have hzW : affDisc4DInv (x_s k) (R_k k) z ∈ W_k k :=
        hzk.2.resolve_right fun h => by linarith [show (27 / 8 : ℝ) * r_k k < ‖(euc4ToEuc2Prod z).1 - x_s k‖ from h]
      have hge54 : 5 / 4 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv (x_s k) (R_k k) z)).1‖ := by
        simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
        rw [inv_mul_eq_div, le_div_iff₀ (hRk0 k)]
        have hgt : (45 / 16 : ℝ) * r_k k < ‖(euc4ToEuc2Prod z).1 - x_s k‖ := hzk.1
        dsimp only [R_k]; linarith
      rw [hFg_out k _ hzW hge54, affDisc4D_rightInv (x_s k) (hRk0 k).ne']
    · exact dite_eq_right hex
  let V_tot : Set Euc4 := (⋃ k : Fin m, V_in_k k) ∪ V_out_all
  have hVtot_open : IsOpen V_tot := (isOpen_iUnion hVink_open).union hVout_open
  have hHandle_sub_Vtot : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ V_tot := by
    rintro _ ⟨p, -, rfl⟩
    let z := handleToEuc4 p
    have hv1 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    by_cases hex : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - x_s k‖ < (27 / 8 : ℝ) * r_k k
    · rcases hex with ⟨k, hk⟩
      left; refine mem_iUnion.mpr ⟨k, hWk_sub k ⟨?_, ?_⟩, hk⟩
      · simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
        rw [inv_mul_eq_div, div_le_iff₀ (hRk0 k)]; dsimp only [R_k]; linarith
      · simpa [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1
    · push Not at hex
      right; refine ⟨hHandle_sub_U₀ ⟨p, mem_univ _, rfl⟩, mem_iInter.mpr fun k => ⟨?_, ?_⟩⟩
      · change (45 / 16 : ℝ) * r_k k < ‖(euc4ToEuc2Prod z).1 - x_s k‖
        linarith [hex k, hrk0 k]
      · by_cases hgt : (27 / 8 : ℝ) * r_k k < ‖(euc4ToEuc2Prod z).1 - x_s k‖
        · exact Or.inr hgt
        · left; refine hWk_sub k ⟨?_, ?_⟩
          · simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
            rw [inv_mul_eq_div, div_le_iff₀ (hRk0 k)]; dsimp only [R_k]; linarith
          · simpa [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4] using hv1
  have hFpatch_md : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_patch V_tot := by
    intro z hz
    rcases hz with hz1 | hz2
    · rcases mem_iUnion.mp hz1 with ⟨k, hzk⟩
      have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_glue_k k ∘ affDisc4DInv (x_s k) (R_k k)) z :=
        ((hFg_cd k).contMDiffAt ((hWk_open k).mem_nhds hzk.1)).comp z
          (contDiff_affDisc4DInv (x_s k) (R_k k)).contMDiff.contMDiffAt
      exact (hmd1.congr_of_eventuallyEq (Filter.eventually_of_mem ((hVink_open k).mem_nhds hzk) (hFpatch_Vk k))).contMDiffWithinAt
    · exact (C.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVout_open.mem_nhds hz2) hFpatch_Vout)).contMDiffWithinAt
  have hFpatch_bij : ∀ z ∈ V_tot, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_patch z) ∘ F_patch) z) := by
    intro z hz
    rcases hz with hz1 | hz2
    · rcases mem_iUnion.mp hz1 with ⟨k, hzk⟩
      have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z]
          ((chartAt Euc4 (F_glue_k k (affDisc4DInv (x_s k) (R_k k) z)) ∘ F_glue_k k) ∘ affDisc4DInv (x_s k) (R_k k)) := by
        filter_upwards [(hVink_open k).mem_nhds hzk] with w hw
        simp only [Function.comp_def, hFpatch_Vk k w hw, hFpatch_Vk k z hzk]
      have hcd_g : ContDiffAt ℝ ∞ (chartAt Euc4 (F_glue_k k (affDisc4DInv (x_s k) (R_k k) z)) ∘ F_glue_k k)
          (affDisc4DInv (x_s k) (R_k k) z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            ((hFg_cd k).contMDiffAt ((hWk_open k).mem_nhds hzk.1)))
      rw [hev.fderiv_eq, fderiv_comp z (hcd_g.differentiableAt (by simp))
        ((contDiff_affDisc4DInv (x_s k) (R_k k)).differentiable (by simp) z)]
      exact (hFg_bij k _ hzk.1).comp (affDisc4DInv_bijective_fderiv (x_s k) (hRk0 k).ne' z)
    · have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z] (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) := by
        filter_upwards [hVout_open.mem_nhds hz2] with w hw
        simp only [Function.comp_def, hFpatch_Vout w hw, hFpatch_Vout z hz2]
      rw [hev.fderiv_eq]; exact hU₀_bij z hz2.1
  obtain ⟨E_glob, hE_md, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hVtot_open hHandle_sub_Vtot hFpatch_md
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_patch (handleToEuc4 p)) ∘ F_patch) := by
      filter_upwards [hE_ev (handleToEuc4 p) ⟨p, mem_univ _, rfl⟩] with w hw
      simp only [Function.comp_def, hw, hE_eq p]
    rw [hev.fderiv_eq]; exact hFpatch_bij (handleToEuc4 p) (hHandle_sub_Vtot ⟨p, mem_univ _, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_md.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ := hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hPatch_out : ∀ p : StandardHandle, (∀ k : Fin m, (27 / 8 : ℝ) * r_k k ≤ ‖(p.1 : Euc2) - x_s k‖) →
      F_patch (handleToEuc4 p) = C.disc.framing p := fun p hp => by
    rw [← C.disc.extMap_eq p]
    dsimp only [F_patch]
    exact dite_eq_right fun ⟨k, hk⟩ => by
      have hk' : ‖(p.1 : Euc2) - x_s k‖ < (27 / 8 : ℝ) * r_k k := by simpa [handleToEuc4] using hk
      linarith [hp k]
  have hPatch_range : ∀ p : StandardHandle,
      F_patch (handleToEuc4 p) ∈
        (C.disc.framing '' {q : StandardHandle | ∀ k : Fin m, r_k k ≤ ‖(q.1 : Euc2) - x_s k‖}) ∪
        ⋃ k : Fin m, (V_col k ∪ V_in k ∪
          (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' K_ann)) ∪
          Set.range (D_tgt k).disc.framing) := fun p => by
    by_cases hex : ∃ k : Fin m, ‖(p.1 : Euc2) - x_s k‖ < (27 / 8 : ℝ) * r_k k
    · rcases hex with ⟨k, hk⟩
      have hzk : handleToEuc4 p ∈ V_in_k k := by
        refine ⟨hWk_sub k ⟨?_, ?_⟩, by simpa [handleToEuc4] using hk⟩
        · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
          rw [inv_mul_eq_div, div_le_iff₀ (hRk0 k)]; dsimp only [R_k]; linarith
        · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      rw [hFpatch_Vk k (handleToEuc4 p) hzk]
      have hmem := hFg_rng k (affDisc4DInv (x_s k) (R_k k) (handleToEuc4 p)) (by
        simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
        rw [inv_mul_eq_div, div_le_iff₀ (hRk0 k)]; dsimp only [R_k]; linarith)
        (by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      rcases hmem with ((((hC | hV) | hVi) | hT) | hD)
      · rcases hC with ⟨q, ⟨hq1, hq2⟩, hEqQ⟩
        left; refine ⟨q, fun j => ?_, hEqQ⟩
        by_cases hjk : j = k
        · rwa [hjk]
        · have htri := norm_add_le (x_s k - (q.1 : Euc2)) ((q.1 : Euc2) - x_s j)
          rw [show x_s k - (q.1 : Euc2) + ((q.1 : Euc2) - x_s j) = x_s k - x_s j by abel,
            norm_sub_rev (x_s k) (q.1 : Euc2)] at htri
          linarith [hx_disj (Ne.symm hjk), hrk0 k, hrk0 j, hq2]
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inl (Or.inl (Or.inl hV))⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inl (Or.inl (Or.inr hVi))⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inl (Or.inr hT)⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inr hD⟩)
    · push Not at hex
      left; rw [hPatch_out p hex]
      exact ⟨p, fun k => by linarith [hex k, hrk0 k], rfl⟩
  have hPatch_open_range : ∀ p : StandardHandle, (p.1 : Euc2) ∈ OpenD2 →
      F_patch (handleToEuc4 p) ∈
        (C.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) ∪
        ⋃ k : Fin m, (V_col k ∪ V_in k ∪
          (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
            ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
          Set.range (D_tgt k).disc.framing) := fun p hp => by
    by_cases hex : ∃ k : Fin m, ‖(p.1 : Euc2) - x_s k‖ < (27 / 8 : ℝ) * r_k k
    · rcases hex with ⟨k, hk⟩
      have hzk : handleToEuc4 p ∈ V_in_k k := by
        refine ⟨hWk_sub k ⟨?_, ?_⟩, by simpa [handleToEuc4] using hk⟩
        · simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
            Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
          rw [inv_mul_eq_div, div_le_iff₀ (hRk0 k)]; dsimp only [R_k]; linarith
        · simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      rw [hFpatch_Vk k (handleToEuc4 p) hzk]
      have hmem := hFg_rng k (affDisc4DInv (x_s k) (R_k k) (handleToEuc4 p)) (by
        simp only [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul,
          Real.norm_eq_abs, abs_inv, abs_of_pos (hRk0 k)]
        rw [inv_mul_eq_div, div_le_iff₀ (hRk0 k)]; dsimp only [R_k]; linarith)
        (by simpa [affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
      rcases hmem with ((((hC | hV) | hVi) | hT) | hD)
      · rcases hC with ⟨q, ⟨_, hq2⟩, hEqQ⟩
        left; refine ⟨q, mem_ball_zero_iff.mpr ?_, hEqQ⟩
        have htri := norm_add_le ((q.1 : Euc2) - x_s k) (x_s k)
        rw [sub_add_cancel] at htri; linarith [hx_in k, hrk0 k]
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inl (Or.inl (Or.inl hV))⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inl (Or.inl (Or.inr hVi))⟩)
      · rcases hT with ⟨_, ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩, hEqT⟩
        by_cases hlt1 : ‖(euc4ToEuc2Prod w).1‖ < 1
        · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inl (Or.inr ⟨_, ⟨w, ⟨hw1, hlt1, hw3⟩, rfl⟩, hEqT⟩)⟩)
        · have heq1 : ‖(euc4ToEuc2Prod w).1‖ = 1 := le_antisymm hw2 (not_lt.mp hlt1)
          rw [hOuter_match k w heq1 hw3] at hEqT
          left
          have hnorm : ‖x_s k + r_k k • (euc4ToEuc2Prod w).1‖ < 1 := by
            calc ‖x_s k + r_k k • (euc4ToEuc2Prod w).1‖ ≤ ‖x_s k‖ + ‖r_k k • (euc4ToEuc2Prod w).1‖ := norm_add_le _ _
              _ = ‖x_s k‖ + r_k k * ‖(euc4ToEuc2Prod w).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrk0 k)]
              _ < 1 := by rw [heq1, mul_one]; linarith [hx_in k, hrk0 k]
          let q : StandardHandle := (⟨x_s k + r_k k • (euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hnorm.le⟩,
            ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw3⟩)
          refine ⟨q, mem_ball_zero_iff.mpr hnorm, ?_⟩
          rw [← C.disc.extMap_eq]; exact hEqT
      · exact Or.inr (mem_iUnion.mpr ⟨k, Or.inr hD⟩)
    · push Not at hex
      left; rw [hPatch_out p hex]; exact ⟨p, hp, rfl⟩
  let C' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            change E_glob (handleToEuc4 p.1) = b.map p
            rw [hE_eq p.1, hPatch_out p.1 (fun k => by
              have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
              have htri := norm_add_le ((p.1.1 : Euc2) - x_s k) (x_s k)
              rw [sub_add_cancel, h1] at htri
              linarith [hx_in k, hrk0 k]), C.disc.agrees_boundary p]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            change E_glob (handleToEuc4 p) ∈ K at hK
            rw [hE_eq p] at hK
            rcases hPatch_range p with hC | hU
            · rcases hC with ⟨q, _, hEqQ⟩
              exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, hEqQ⟩ hK
            · rcases mem_iUnion.mp hU with ⟨k, (((hV | hVi) | hT) | hD)⟩
              · exact Set.disjoint_left.mp (hVcol_K k) hV hK
              · exact Set.disjoint_left.mp (hVin_K k) hVi hK
              · exact Set.disjoint_left.mp (hTube_K k) hT hK
              · exact Set.disjoint_left.mp (D_tgt k).disc.disjoint_K hD hK
          locally_injective := hE_loc_inj
          extMap := E_glob
          contMDiff_extMap := hE_md
          extMap_eq := fun _ => rfl }
      bij_fderiv := hE_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyb
        change E_glob (handleToEuc4 p) ∈ Set.range b.map at hyb
        rw [hE_eq p] at hyb
        rcases hPatch_open_range p hp with hC | hU
        · exact Set.disjoint_left.mp C.open_disj_bdy hC hyb
        · rcases mem_iUnion.mp hU with ⟨k, (((hV | hVi) | hT) | hD)⟩
          · exact Set.disjoint_left.mp (hVcol_bdy k) hV hyb
          · exact Set.disjoint_left.mp (hVin_bdy k) hVi hyb
          · exact Set.disjoint_left.mp (hTube_bdy k) hT hyb
          · exact Set.disjoint_left.mp (hDtgt_disj_bdy k) hD hyb }
  refine ⟨C', fun p hp => by change E_glob (handleToEuc4 p) = _; rw [hE_eq p, hPatch_out p hp], ?_⟩
  rintro _ ⟨p, rfl⟩
  change E_glob (handleToEuc4 p) ∈ _
  rw [hE_eq p]
  exact hPatch_range p

end MultiDiscCapTubing

end Poincare4DModern.Core
