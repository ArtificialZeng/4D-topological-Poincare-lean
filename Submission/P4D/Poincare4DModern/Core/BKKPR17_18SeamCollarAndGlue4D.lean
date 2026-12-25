import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 17–18 — Multi-Puncture Cap Gluing & Arbitrary Torus Seam-Collar Smoothing

This module provides two core geometric building blocks shared by asymmetric contraction,
symmetric contraction + push-off, and multi-stage tower surgery:

1. **`glueCapsIntoPuncturedBase4D`**:
   Glues `m` smooth caps `D k : SmoothCap4D (b_k k)` simultaneously into `m` pairwise-disjoint
   punctures `closedBall (c k) (r k) ⊂ OpenD2` of ANY smooth immersed punctured base
   `F_base : U_base → M` via `glueSmooth4DAlongSeam`, producing a single `C : SmoothCap4D b`
   agreeing identically with `F_base` outside the uniform collar `‖u - c k‖ ≥ (1 + ε_col) * r k`.
2. **Algebraic Chord Coordinates & Smooth `S¹`-Diffeomorphism Lifting (`chordS1`, `torusChordMap`,
   `exists_smooth_circle_diffeo_lift`, `torusRayCollar2D`, `exists_torus_seam_collar_4d`)**:
   - `chordS1 s := (1 - s²/2, s · √(1 - s²/4))` satisfies `‖chordS1 s‖ = 1` and
     `‖chordS1 s - torusBaseE0‖² = s²` identically, mapping the round Euclidean circle
     `‖q‖ = 1/4` onto `torusPuncturedBdry`.
   - `exists_smooth_circle_diffeo_lift` lifts any `C^∞` diffeomorphism `σ : S¹ → S¹` to a `C^∞`
     angle function `α : ℝ → ℝ` with `α(t + 2π) = α(t) + 2π · ε` (`ε = ±1`) and `ε · α'(t) > 0`
     using the elementary angular-velocity integral `ω(t) = σ₀ σ₁' - σ₁ σ₀'`.
   - `exists_torus_seam_collar_4d` smoothly isotopes ANY `SmoothModelSurfaceStage4D`'s arbitrary
     `seamParam j : BoundaryS1 ≃ₜ torusPuncturedBdry` across the annulus `{5/9 ≤ ‖u‖ ≤ 1}` in
     `modelPuncturedTorus4D` onto `torusPolarMap (mobiusPants2D ((5/9) • conjEps ε u), v)` at
     `‖u‖ = 5/9`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Multi-Puncture Smooth Cap Gluing (`glueCapsIntoPuncturedBase4D`) -/

section MultiPunctureCapGluing

/-- Open neighborhood of `handleToEuc4 '' StandardHandle` on which `C.disc.extMap` has
bijective chart differential everywhere. -/
lemma SmoothCap4D.exists_open_bij_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    ∃ U : Set Euc4, IsOpen U ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U ∧
      ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
  have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
      ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (C.disc.extMap z₀)
    let V₀ : Set Euc4 := C.disc.extMap ⁻¹' e.source
    have hV₀_open : IsOpen V₀ := e.open_source.preimage C.disc.contMDiff_extMap.continuous
    have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) V₀ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          C.disc.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) V₀ := by
      have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ C.disc.extMap)) V₀ :=
        hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
      have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) =
          (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘ (fderiv ℝ (e ∘ C.disc.extMap)) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0},
      hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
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
  refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, fun z hz => ?_, fun z hz => ?_⟩
  · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
    have hpz : handleToEuc4 p = z := by
      dsimp only [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    exact mem_iUnion.mpr ⟨p, hpz ▸ hV_mem p⟩
  · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp

/-- **Universal Multi-Puncture Smooth Cap Gluing (`glueCapsIntoPuncturedBase4D`)**:
Given a smooth immersed `m`-punctured disc base `F_base : U_base → M` matching `b` on `∂D² × D²`
and `m` smooth caps `D k : SmoothCap4D (b_k k)` matching `F_base ∘ affDisc4D (c k) (r k)` along
each puncture seam `∂B(c k, r k) × D²` with open interiors disjoint from the punctured base, glues
all `m` caps simultaneously via `glueSmooth4DAlongSeam` to produce a single `C : SmoothCap4D b`
that agrees identically with `F_base` outside the uniform collar `‖u - c k‖ ≥ (1 + ε_col) * r k`! -/
theorem glueCapsIntoPuncturedBase4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {m : ℕ}
    (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ k, 0 < r k)
    (hc_in : ∀ k, ‖c k‖ + r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => r k₁ + r k₂ < ‖c k₁ - c k₂‖)
    (F_base : Euc4 → M) (U_base : Set Euc4)
    (hUbase_open : IsOpen U_base)
    (hFbase_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_base U_base)
    (hFbase_bij : ∀ z ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_base z) ∘ F_base) z))
    (hFbase_dom : handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖} ⊆ U_base)
    (hFbase_inj : Set.InjOn F_base (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}))
    (hFbase_K : Disjoint (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖})) K)
    (hFbase_b : ∀ p : attachingRegion, F_base (handleToEuc4 p.1) = b.map p)
    (b_k : Fin m → FramedDiskBoundary M K)
    (hb_k_eq : ∀ (k : Fin m) (p : attachingRegion),
      (b_k k).map p = F_base (affDisc4D (c k) (r k) (handleToEuc4 p.1)))
    (D : ∀ k : Fin m, SmoothCap4D (b_k k))
    (hD_open_disj_base : ∀ k : Fin m,
      Disjoint ((D k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_seam : ∀ k : Fin m, Set.range (b_k k).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_b : Disjoint V_amb (Set.range b.map)) :
    ∃ (C : SmoothCap4D b) (ε_col : ℝ), 0 < ε_col ∧
      (∀ k, ‖c k‖ + (1 + ε_col) * r k < 1) ∧
      (∀ p : StandardHandle, (∀ k, (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖) →
        C.disc.framing p = F_base (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        (F_base '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖})) ∪
        (⋃ k : Fin m, Set.range (D k).disc.framing) ∪ V_amb := by
  classical
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}
  -- Step 1: Uniform collar margin `ε_col ∈ (0, 1/2]` so all collars are pairwise disjoint and inside `OpenD2`.
  let sEps1 : Finset ℝ := insert (1 / 2 : ℝ) (Finset.univ.image fun k : Fin m => (1 - (‖c k‖ + r k)) / (2 * r k))
  let sEps2 : Finset ℝ := (Finset.univ.offDiag).image fun pq : Fin m × Fin m =>
    (‖c pq.1 - c pq.2‖ - (r pq.1 + r pq.2)) / (2 * (r pq.1 + r pq.2))
  let sEps : Finset ℝ := sEps1 ∪ sEps2
  have hsEps_ne : sEps.Nonempty := (Finset.insert_nonempty _ _).mono Finset.subset_union_left
  let ε_col : ℝ := sEps.min' hsEps_ne
  have hεcol_pos : 0 < ε_col := by
    dsimp only [ε_col]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · rcases Finset.mem_insert.mp hv1 with rfl | hv1'
      · norm_num
      · rcases Finset.mem_image.mp hv1' with ⟨k, -, rfl⟩
        exact div_pos (by linarith only [hc_in k]) (by linarith only [hr0 k])
    · rcases Finset.mem_image.mp hv2 with ⟨⟨k₁, k₂⟩, hne, rfl⟩
      have hne' : k₁ ≠ k₂ := (Finset.mem_offDiag.mp hne).2.2
      exact div_pos (by linarith only [hc_disj hne']) (by linarith only [hr0 k₁, hr0 k₂])
  have hεcol_le : ε_col ≤ 1 / 2 :=
    Finset.min'_le sEps _ (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  have hcol_in : ∀ k : Fin m, ‖c k‖ + (1 + ε_col) * r k < 1 := fun k => by
    have hle : ε_col ≤ (1 - (‖c k‖ + r k)) / (2 * r k) :=
      Finset.min'_le sEps _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)))
    have hmul : ε_col * (2 * r k) ≤ 1 - (‖c k‖ + r k) := (le_div_iff₀ (by linarith only [hr0 k])).mp hle
    nlinarith only [hc_in k, hr0 k, hmul, hεcol_pos]
  have hcol_disj : Pairwise fun k₁ k₂ : Fin m =>
      (1 + ε_col) * r k₁ + (1 + ε_col) * r k₂ < ‖c k₁ - c k₂‖ := fun k₁ k₂ hne => by
    have hle : ε_col ≤ (‖c k₁ - c k₂‖ - (r k₁ + r k₂)) / (2 * (r k₁ + r k₂)) :=
      Finset.min'_le sEps _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k₁, k₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩))
    have hmul : ε_col * (2 * (r k₁ + r k₂)) ≤ ‖c k₁ - c k₂‖ - (r k₁ + r k₂) :=
      (le_div_iff₀ (by linarith only [hr0 k₁, hr0 k₂])).mp hle
    nlinarith only [hc_disj hne, hr0 k₁, hr0 k₂, hmul, hεcol_pos]
  have hcollar_mem_Pbase : ∀ (k : Fin m) (w : Euc4),
      1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col →
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      affDisc4D (c k) (r k) w ∈ handleToEuc4 '' P_base := fun k w hw1 hw2 hwv => by
    have hu_norm : ‖c k + r k • (euc4ToEuc2Prod w).1‖ < 1 := by
      calc ‖c k + r k • (euc4ToEuc2Prod w).1‖ ≤ ‖c k‖ + ‖r k • (euc4ToEuc2Prod w).1‖ := norm_add_le _ _
        _ = ‖c k‖ + r k * ‖(euc4ToEuc2Prod w).1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
        _ ≤ ‖c k‖ + (1 + ε_col) * r k := by nlinarith only [hw2, hr0 k]
        _ < 1 := hcol_in k
    let p : StandardHandle := (⟨c k + r k • (euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hu_norm.le⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
    refine ⟨p, fun l => ?_, rfl⟩
    by_cases hlk : l = k
    · subst hlk
      change r l ≤ ‖(c l + r l • (euc4ToEuc2Prod w).1) - c l‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l)]
      nlinarith only [hw1, hr0 l]
    · have hsep := hcol_disj hlk
      have hdk : ‖(c k + r k • (euc4ToEuc2Prod w).1) - c k‖ ≤ (1 + ε_col) * r k := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
        nlinarith only [hw2, hr0 k]
      have htri : ‖c l - c k‖ ≤ ‖(c k + r k • (euc4ToEuc2Prod w).1) - c l‖ +
          ‖(c k + r k • (euc4ToEuc2Prod w).1) - c k‖ := by
        rw [show c l - c k = ((c k + r k • (euc4ToEuc2Prod w).1) - c k) -
            ((c k + r k • (euc4ToEuc2Prod w).1) - c l) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      change r l ≤ ‖(c k + r k • (euc4ToEuc2Prod w).1) - c l‖
      nlinarith only [hsep, hdk, htri, hr0 l, hεcol_pos]
  -- Step 2: Seam-glue each `D k` onto `F_base ∘ affDisc4D (c k) (r k)`.
  have hglue_k : ∀ k : Fin m, ∃ (δ : ℝ) (W : Set Euc4) (F_g : Euc4 → M),
      0 < δ ∧ δ ≤ 1 / 8 ∧ IsOpen W ∧
      {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_g W ∧
      (∀ w ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_g w) ∘ F_g) w)) ∧
      (∀ w ∈ W, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ → F_g w = (D k).disc.extMap w) ∧
      (∀ w ∈ W, 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ → F_g w = F_base (affDisc4D (c k) (r k) w)) ∧
      (∀ w : Euc4, 1 - δ ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → F_g w ∈ V_amb) ∧
      (∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
        F_g w ∈ (F_base ∘ affDisc4D (c k) (r k)) ''
          {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + ε_col ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := fun k => by
    obtain ⟨Uin, hUin_open, hUin_sub, hUin_bij⟩ := (D k).exists_open_bij_fderiv
    let F_out : Euc4 → M := F_base ∘ affDisc4D (c k) (r k)
    let Uout : Set Euc4 := (affDisc4D (c k) (r k)) ⁻¹' U_base
    have hUout_open : IsOpen Uout := hUbase_open.preimage (contDiff_affDisc4D (c k) (r k)).continuous
    have hOut_sub : {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ Uout :=
      fun w hw => hFbase_dom (hcollar_mem_Pbase k w hw.1 hw.2.1 hw.2.2)
    have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
      hFbase_cd.comp (contDiff_affDisc4D (c k) (r k)).contMDiff.contMDiffOn (fun _ hw => hw)
    have hFout_bij : ∀ w ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out w) ∘ F_out) w) :=
      fun w hw => by
        let e := chartAt Euc4 (F_out w)
        have hfb_at : ContDiffAt ℝ ∞ (e ∘ F_base) (affDisc4D (c k) (r k) w) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D (c k) (r k) w)
              (hFbase_cd.contMDiffAt (hUbase_open.mem_nhds hw)))
        change Function.Bijective (fderiv ℝ ((e ∘ F_base) ∘ affDisc4D (c k) (r k)) w)
        rw [fderiv_comp w (hfb_at.differentiableAt (by simp))
          ((contDiff_affDisc4D (c k) (r k)).differentiable (by simp) w)]
        exact (hFbase_bij (affDisc4D (c k) (r k) w) hw).comp (affDisc4D_bijective_fderiv (c k) (hr0 k).ne' w)
    have hFout_inj : Set.InjOn F_out {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := fun w₁ hw₁ w₂ hw₂ hEq => by
      have h1 := hFbase_inj (hcollar_mem_Pbase k w₁ hw₁.1 hw₁.2.1 hw₁.2.2)
        (hcollar_mem_Pbase k w₂ hw₂.1 hw₂.2.1 hw₂.2.2) hEq
      have h2 := congrArg (affDisc4DInv (c k) (r k)) h1
      rwa [affDisc4D_leftInv (c k) (hr0 k).ne', affDisc4D_leftInv (c k) (hr0 k).ne'] at h2
    have hAgree : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ = 1 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
        (D k).disc.extMap w = F_out w := fun w hw1 hw2 => by
      let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩), mem_sphere_zero_iff_norm.mpr hw1⟩
      have hp : handleToEuc4 p.1 = w := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
      rw [← hp, (D k).disc.extMap_eq, (D k).disc.agrees_boundary, hb_k_eq k p]; rfl
    have hDisj : Disjoint
        ((D k).disc.extMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})
        (F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
      refine (hD_open_disj_base k).mono ?_ ?_
      · rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
        let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩)
        refine ⟨p, mem_ball_zero_iff.mpr hw1, ?_⟩
        rw [← (D k).disc.extMap_eq]
        change (D k).disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod w)) = (D k).disc.extMap w
        rw [euc2ProdToEuc4_euc4ToEuc2Prod]
      · rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨affDisc4D (c k) (r k) w, hcollar_mem_Pbase k w h1 h2 h3, rfl⟩
    have hSeamV : F_out '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ V_amb := by
      refine Subset.trans ?_ (hVamb_seam k)
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩), mem_sphere_zero_iff_norm.mpr hw1⟩
      have hp : handleToEuc4 p.1 = w := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
      exact ⟨p, by rw [hb_k_eq k p, hp]; rfl⟩
    obtain ⟨δ, W, F_g, hδ0, hδ8, hW_open, hW_sub, hFg_cd, hFg_bij, hFg_in, hFg_out, hFg_V, hFg_img⟩ :=
      glueSmooth4DAlongSeam (ε₀ := ε_col) (ρ := 1) hεcol_pos hεcol_le zero_lt_one le_rfl
        hUout_open hUin_open hVamb_open hOut_sub hUin_sub
        hFout_cd hFout_bij hFout_inj
        (D k).disc.contMDiff_extMap.contMDiffOn hUin_bij
        hAgree hDisj hSeamV
    exact ⟨δ, W, F_g, hδ0, hδ8, hW_open, hW_sub, hFg_cd, hFg_bij, hFg_in, hFg_out, hFg_V, hFg_img.1⟩
  choose δ_k W_k F_g hδk0 hδk8 hWk_open hWk_sub hFg_cd hFg_bij hFg_in hFg_out hFg_V hFg_img using hglue_k
  -- Step 3: Patch `F_base` and all `F_g k ∘ affDisc4DInv (c k) (r k)` on an open cover of `StandardHandle`.
  let F_patch : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + 3 / 4 * ε_col) * r k then
      F_g h.choose (affDisc4DInv (c h.choose) (r h.choose) z)
    else F_base z
  let W_b : Set Euc4 := U_base ∩ ⋂ k : Fin m, {z : Euc4 | (1 + 3 / 4 * ε_col) * r k < ‖(euc4ToEuc2Prod z).1 - c k‖}
  let W_h : Fin m → Set Euc4 := fun k =>
    (affDisc4DInv (c k) (r k)) ⁻¹' (W_k k ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + ε_col})
  let W_p : Set Euc4 := W_b ∪ ⋃ k : Fin m, W_h k
  have hWb_open : IsOpen W_b :=
    hUbase_open.inter (isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm))
  have hWh_open : ∀ k : Fin m, IsOpen (W_h k) := fun k =>
    ((hWk_open k).inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).preimage
      (contDiff_affDisc4DInv (c k) (r k)).continuous
  have hWp_open : IsOpen W_p := hWb_open.union (isOpen_iUnion hWh_open)
  have haffInv_norm : ∀ (k : Fin m) (z : Euc4),
      ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ = ‖(euc4ToEuc2Prod z).1 - c k‖ / r k := fun k z => by
    simp only [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos (hr0 k), inv_mul_eq_div]
  have hFpatch_b : Set.EqOn F_patch F_base W_b := fun z hz => by
    dsimp only [F_patch]
    split_ifs with hex
    · exfalso
      have h1 := hex.choose_spec
      have h2 : (1 + 3 / 4 * ε_col) * r hex.choose < ‖(euc4ToEuc2Prod z).1 - c hex.choose‖ :=
        mem_iInter.mp hz.2 hex.choose
      linarith only [h1, h2]
    · rfl
  have hWh_uniq : ∀ (k l : Fin m) (z : Euc4), z ∈ W_h k →
      ‖(euc4ToEuc2Prod z).1 - c l‖ < (1 + ε_col) * r l → l = k := fun k l z hzk hzl => by
    by_contra hne
    have hzk_lt : ‖(euc4ToEuc2Prod z).1 - c k‖ < (1 + ε_col) * r k := by
      have h1 : ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ < 1 + ε_col := hzk.2
      rwa [haffInv_norm, div_lt_iff₀ (hr0 k)] at h1
    have hsep := hcol_disj hne
    have htri : ‖c l - c k‖ ≤ ‖(euc4ToEuc2Prod z).1 - c l‖ + ‖(euc4ToEuc2Prod z).1 - c k‖ := by
      rw [show c l - c k = ((euc4ToEuc2Prod z).1 - c k) - ((euc4ToEuc2Prod z).1 - c l) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    linarith only [hsep, htri, hzk_lt, hzl]
  have hFpatch_h : ∀ k : Fin m, Set.EqOn F_patch (fun z => F_g k (affDisc4DInv (c k) (r k) z)) (W_h k) := by
    intro k z hzk
    dsimp only [F_patch]
    split_ifs with hex
    · have hl : hex.choose = k := hWh_uniq k hex.choose z hzk (by
        have := hex.choose_spec; nlinarith only [this, hr0 hex.choose, hεcol_pos])
      subst hl; rfl
    · push Not at hex
      have hge : (1 + 3 / 4 * ε_col) * r k ≤ ‖(euc4ToEuc2Prod z).1 - c k‖ := hex k
      have hw_gt : 1 + ε_col / 2 ≤ ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) z)).1‖ := by
        rw [haffInv_norm, le_div_iff₀ (hr0 k)]; nlinarith only [hge, hr0 k, hεcol_pos]
      rw [hFg_out k _ hzk.1 hw_gt, affDisc4D_rightInv (c k) (hr0 k).ne']
  have hWp_sub : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ W_p := by
    rintro _ ⟨p, -, rfl⟩
    by_cases hex : ∃ k : Fin m, ‖(p.1 : Euc2) - c k‖ < (1 + ε_col) * r k
    · rcases hex with ⟨k, hk⟩
      right; refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · apply hWk_sub k
        change ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).1‖ ≤ 1 + ε_col ∧
          ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).2‖ ≤ 1
        rw [haffInv_norm, div_le_iff₀ (hr0 k)]
        simp only [handleToEuc4, affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨hk.le, mem_closedBall_zero_iff.mp p.2.2⟩
      · change ‖(euc4ToEuc2Prod (affDisc4DInv (c k) (r k) (handleToEuc4 p))).1‖ < 1 + ε_col
        rw [haffInv_norm, div_lt_iff₀ (hr0 k)]
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hk
    · push Not at hex
      left
      refine ⟨hFbase_dom ⟨p, fun k => by nlinarith only [hex k, hr0 k, hεcol_pos], rfl⟩,
        mem_iInter.mpr fun k => ?_⟩
      change (1 + 3 / 4 * ε_col) * r k < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      nlinarith only [hex k, hr0 k, hεcol_pos]
  have hFpatch_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_patch W_p := by
    intro z hz
    rcases hz with hzb | hzh
    · exact ((hFbase_cd.contMDiffAt (hWb_open.mem_nhds hzb |> Filter.mem_of_superset <| inter_subset_left)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hWb_open.mem_nhds hzb) hFpatch_b)).contMDiffWithinAt
    · rcases mem_iUnion.mp hzh with ⟨k, hzk⟩
      have hgk_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (fun w => F_g k (affDisc4DInv (c k) (r k) w)) (W_h k) :=
        (hFg_cd k).comp (contDiff_affDisc4DInv (c k) (r k)).contMDiff.contMDiffOn (fun _ hw => hw.1)
      exact ((hgk_cd.contMDiffAt ((hWh_open k).mem_nhds hzk)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hWh_open k).mem_nhds hzk) (hFpatch_h k))).contMDiffWithinAt
  have hFpatch_bij : ∀ z ∈ W_p, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_patch z) ∘ F_patch) z) := by
    intro z hz
    rcases hz with hzb | hzh
    · have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z] (chartAt Euc4 (F_base z) ∘ F_base) := by
        rw [hFpatch_b hzb]
        exact Filter.eventually_of_mem (hWb_open.mem_nhds hzb) fun y hy => congrArg _ (hFpatch_b hy)
      rw [hev.fderiv_eq]; exact hFbase_bij z hzb.1
    · rcases mem_iUnion.mp hzh with ⟨k, hzk⟩
      have hev : (chartAt Euc4 (F_patch z) ∘ F_patch) =ᶠ[𝓝 z]
          (chartAt Euc4 (F_g k (affDisc4DInv (c k) (r k) z)) ∘ (F_g k ∘ affDisc4DInv (c k) (r k))) := by
        rw [hFpatch_h k hzk]
        exact Filter.eventually_of_mem ((hWh_open k).mem_nhds hzk) fun y hy => congrArg _ (hFpatch_h k hy)
      rw [hev.fderiv_eq]
      let e := chartAt Euc4 (F_g k (affDisc4DInv (c k) (r k) z))
      have hfg_at : ContDiffAt ℝ ∞ (e ∘ F_g k) (affDisc4DInv (c k) (r k) z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4DInv (c k) (r k) z)
            ((hFg_cd k).contMDiffAt ((hWk_open k).mem_nhds hzk.1)))
      change Function.Bijective (fderiv ℝ ((e ∘ F_g k) ∘ affDisc4DInv (c k) (r k)) z)
      rw [fderiv_comp z (hfg_at.differentiableAt (by simp))
        ((contDiff_affDisc4DInv (c k) (r k)).differentiable (by simp) z)]
      exact (hFg_bij k (affDisc4DInv (c k) (r k) z) hzk.1).comp (affDisc4DInv_bijective_fderiv (c k) (hr0 k).ne' z)
  -- Step 4: Classify `F_patch (handleToEuc4 p)` cleanly for all `p : StandardHandle`!
  have hFpatch_far : ∀ p : StandardHandle, (∀ k : Fin m, (1 + ε_col) * r k ≤ ‖(p.1 : Euc2) - c k‖) →
      F_patch (handleToEuc4 p) = F_base (handleToEuc4 p) := fun p hp => by
    dsimp only [F_patch]
    rw [dite_eq_right]
    rintro ⟨k, hk⟩
    have h1 : (1 + ε_col) * r k ≤ ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp k
    nlinarith only [hk, h1, hr0 k, hεcol_pos]
  have hFpatch_bdy : ∀ p : attachingRegion, F_patch (handleToEuc4 p.1) = b.map p := fun p => by
    rw [hFpatch_far p.1, hFbase_b p]
    intro k
    have hnorm1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have htri := norm_sub_norm_le (p.1.1 : Euc2) (c k)
    linarith only [hnorm1, htri, hcol_in k]
  have hFpatch_img : ∀ p : StandardHandle, F_patch (handleToEuc4 p) ∈
      (F_base '' (handleToEuc4 '' P_base)) ∪ (⋃ k : Fin m, Set.range (D k).disc.framing) ∪ V_amb := fun p => by
    dsimp only [F_patch]
    split_ifs with hex
    · let k := hex.choose
      have hk_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ < (1 + 3 / 4 * ε_col) * r k := hex.choose_spec
      let w : Euc4 := affDisc4DInv (c k) (r k) (handleToEuc4 p)
      have hw1_le : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col := by
        dsimp only [w]; rw [haffInv_norm, div_le_iff₀ (hr0 k)]
        nlinarith only [hk_lt, hr0 k, hεcol_pos]
      have hw2_le : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
        simpa [w, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hw_W : w ∈ W_k k := hWk_sub k ⟨hw1_le, hw2_le⟩
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ_k k
      · rw [hFg_in k w hw_W h1]
        left; right; refine mem_iUnion.mpr ⟨k, ?_⟩
        let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδk0 k])⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2_le⟩)
        refine ⟨q, ?_⟩
        rw [← (D k).disc.extMap_eq]
        change (D k).disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod w)) = (D k).disc.extMap w
        rw [euc2ProdToEuc4_euc4ToEuc2Prod]
      · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
        · exact Or.inr (hFg_V k w (le_of_not_ge h1) h2 hw2_le)
        · left; left
          rcases hFg_img k w (le_of_not_ge h2) hw1_le hw2_le with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hEq⟩
          rw [← hEq]
          exact ⟨affDisc4D (c k) (r k) w', hcollar_mem_Pbase k w' hw'1 hw'2 hw'3, rfl⟩
    · push Not at hex
      left; left
      refine ⟨handleToEuc4 p, ⟨p, fun k => ?_, rfl⟩, rfl⟩
      have hge := hex k
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hge
      nlinarith only [hge, hr0 k, hεcol_pos]
  -- Step 5: Extend `F_patch` smoothly to global `E_glob : Euc4 → M` and assemble `C : SmoothCap4D b`!
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hWp_open hWp_sub hFpatch_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_patch (handleToEuc4 p)) ∘ F_patch) := by
      rw [hE_eq p]
      exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hFpatch_bij (handleToEuc4 p) (hWp_sub ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    have hmem : z₀ ∈ ph.source := hstrict.mem_toOpenPartialHomeomorph_source
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hmem), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  let discOut : CInfFramedDisc b :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => (hE_eq p.1).trans (hFpatch_bdy p)
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq p] at hyK
        rcases hFpatch_img p with (hB | hD) | hV
        · exact Set.disjoint_left.mp hFbase_K hB hyK
        · rcases mem_iUnion.mp hD with ⟨k, hk⟩
          exact Set.disjoint_left.mp (D k).disc.disjoint_K hk hyK
        · exact Set.disjoint_left.mp hVamb_K hV hyK }
  have hopen_disj : Disjoint (discOut.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ ⟨q_b, hqb⟩
    change b.map q_b = E_glob (handleToEuc4 p) at hqb
    rw [hE_eq p, ← hFbase_b q_b] at hqb
    have hqb_P : handleToEuc4 q_b.1 ∈ handleToEuc4 '' P_base := by
      refine ⟨q_b.1, fun k => ?_, rfl⟩
      have hnorm1 : ‖(q_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
      have htri := norm_sub_norm_le (q_b.1.1 : Euc2) (c k)
      linarith only [hnorm1, htri, hc_in k]
    dsimp only [F_patch] at hqb
    split_ifs at hqb with hex
    · let k := hex.choose
      have hk_lt : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ < (1 + 3 / 4 * ε_col) * r k := hex.choose_spec
      let w : Euc4 := affDisc4DInv (c k) (r k) (handleToEuc4 p)
      have hw1_le : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + ε_col := by
        dsimp only [w]; rw [haffInv_norm, div_le_iff₀ (hr0 k)]
        nlinarith only [hk_lt, hr0 k, hεcol_pos]
      have hw2_le : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
        simpa [w, affDisc4DInv, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
      have hw_W : w ∈ W_k k := hWk_sub k ⟨hw1_le, hw2_le⟩
      by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ_k k
      · rw [hFg_in k w hw_W h1] at hqb
        let q : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith only [h1, hδk0 k])⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2_le⟩)
        have hq_open : (q.1 : Euc2) ∈ OpenD2 := by
          rw [OpenD2, mem_ball_zero_iff]; change ‖(euc4ToEuc2Prod w).1‖ < 1; linarith only [h1, hδk0 k]
        have hq_val : (D k).disc.framing q = F_base (handleToEuc4 q_b.1) := by
          rw [← (D k).disc.extMap_eq]; change (D k).disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod w)) = _
          rw [euc2ProdToEuc4_euc4ToEuc2Prod]; exact hqb.symm
        exact Set.disjoint_left.mp (hD_open_disj_base k) ⟨q, hq_open, hq_val⟩ ⟨handleToEuc4 q_b.1, hqb_P, rfl⟩
      · by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
        · exact Set.disjoint_left.mp hVamb_b (hFg_V k w (le_of_not_ge h1) h2 hw2_le) ⟨q_b, (hFbase_b q_b).symm.trans hqb⟩
        · rcases hFg_img k w (le_of_not_ge h2) hw1_le hw2_le with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hEq⟩
          have hmem' := hcollar_mem_Pbase k w' hw'1 hw'2 hw'3
          have hEqz := hFbase_inj hmem' hqb_P (hEq.trans hqb.symm)
          have hnorm_lt : ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) w')).1‖ < 1 := by
            simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4]
            calc ‖c k + r k • (euc4ToEuc2Prod w').1‖ ≤ ‖c k‖ + ‖r k • (euc4ToEuc2Prod w').1‖ := norm_add_le _ _
              _ = ‖c k‖ + r k * ‖(euc4ToEuc2Prod w').1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
              _ ≤ ‖c k‖ + (1 + ε_col) * r k := by nlinarith only [hw'2, hr0 k]
              _ < 1 := hcol_in k
          have hnorm_eq1 : ‖(euc4ToEuc2Prod (handleToEuc4 q_b.1)).1‖ = 1 := by
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp q_b.2
          rw [hEqz] at hnorm_lt; linarith only [hnorm_lt, hnorm_eq1]
    · push Not at hex
      have hp_P : handleToEuc4 p ∈ handleToEuc4 '' P_base := by
        refine ⟨p, fun k => ?_, rfl⟩
        have hge := hex k
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hge
        nlinarith only [hge, hr0 k, hεcol_pos]
      have hEqz := hFbase_inj hp_P hqb_P hqb.symm
      have hnorm_lt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp_open
      have hnorm_eq1 : ‖(q_b.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q_b.2
      have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hEqz
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      linarith only [hnorm_lt, hnorm_eq1, h1]
  refine ⟨⟨discOut, hE_bij, hopen_disj⟩, ε_col, hεcol_pos, hcol_in,
    fun p hp => (hE_eq p).trans (hFpatch_far p hp), ?_⟩
  rintro _ ⟨p, rfl⟩
  change E_glob (handleToEuc4 p) ∈ _
  rw [hE_eq p]
  exact hFpatch_img p

end MultiPunctureCapGluing

/-! ## Part 2 — Algebraic Chord Coordinates & Smooth `S¹` Diffeomorphism Lifting -/

section ChordCoordsAndCircleDiffeoLift

/-- Algebraic chord parametrization of `S¹` around `torusBaseE0 = (1, 0)`:
`chordS1 s = (1 - s²/2, s · √(1 - s²/4))`. Satisfies `‖chordS1 s‖ = 1` and
`‖chordS1 s - torusBaseE0‖² = s²` identically for `|s| ≤ 2`! -/
def chordS1 (s : ℝ) : Euc2 :=
  WithLp.toLp 2 ![1 - s ^ 2 / 2, s * Real.sqrt (1 - s ^ 2 / 4)]

lemma contDiffOn_chordS1 : ContDiffOn ℝ ∞ chordS1 (Set.Ioo (-2) 2) := by
  unfold chordS1
  have hrad : ∀ s ∈ Set.Ioo (-2 : ℝ) 2, 1 - s ^ 2 / 4 ≠ 0 := fun s hs => by
    nlinarith only [hs.1, hs.2]
  have hpi : ContDiffOn ℝ ∞ (fun s : ℝ => fun i : Fin 2 =>
      ![1 - s ^ 2 / 2, s * Real.sqrt (1 - s ^ 2 / 4)] i) (Set.Ioo (-2) 2) := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (contDiffOn_const.sub ((contDiffOn_id.pow 2).div_const 2))
    · exact contDiffOn_id.mul
        ((contDiffOn_const.sub ((contDiffOn_id.pow 2).div_const 4)).sqrt hrad)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma norm_chordS1 {s : ℝ} (hs : |s| ≤ 2) : ‖chordS1 s‖ = 1 := by
  have hrad : 0 ≤ 1 - s ^ 2 / 4 := by
    have hsq : s ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hs, abs_nonneg s]
    linarith only [hsq]
  have hsq : ‖chordS1 s‖ ^ 2 = 1 := by
    rw [euc2_norm_sq_expand]
    simp only [chordS1, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt hrad]
    ring
  nlinarith only [hsq, norm_nonneg (chordS1 s)]

lemma norm_sq_chordS1_sub_e0 {s : ℝ} (hs : |s| ≤ 2) :
    ‖chordS1 s - torusBaseE0‖ ^ 2 = s ^ 2 := by
  have hrad : 0 ≤ 1 - s ^ 2 / 4 := by
    have hsq : s ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hs, abs_nonneg s]
    linarith only [hsq]
  rw [euc2_norm_sq_expand]
  simp only [PiLp.sub_apply, chordS1, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, mul_pow, Real.sq_sqrt hrad]
  ring

/-- Inverse of `chordS1` on `{θ ∈ S¹ | -1 < θ 0}`: `chordInv θ = θ₁ / √((1 + θ₀) / 2)`. -/
def chordInv (θ : Euc2) : ℝ :=
  θ 1 / Real.sqrt ((1 + θ 0) / 2)

lemma contDiffOn_chordInv : ContDiffOn ℝ ∞ chordInv {θ : Euc2 | -1 < θ 0} := by
  unfold chordInv
  have h0 : ContDiffOn ℝ ∞ (fun θ : Euc2 => θ 0) {θ : Euc2 | -1 < θ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun θ : Euc2 => θ 1) {θ : Euc2 | -1 < θ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn
  have hpos : ∀ θ ∈ {θ : Euc2 | -1 < θ 0}, (1 + θ 0) / 2 ≠ 0 := fun θ hθ => by
    change -1 < θ 0 at hθ; linarith only [hθ]
  have hsq : ContDiffOn ℝ ∞ (fun θ : Euc2 => Real.sqrt ((1 + θ 0) / 2)) {θ : Euc2 | -1 < θ 0} :=
    ((contDiffOn_const.add h0).div_const 2).sqrt hpos
  exact h1.div hsq fun θ hθ => Real.sqrt_ne_zero'.mpr (by change -1 < θ 0 at hθ; linarith only [hθ])

lemma chordInv_chordS1 {s : ℝ} (hs : |s| < 2) : chordInv (chordS1 s) = s := by
  have hsq_lt : s ^ 2 < 4 := by rw [← sq_abs]; nlinarith only [hs, abs_nonneg s]
  have hrad_pos : 0 < 1 - s ^ 2 / 4 := by linarith only [hsq_lt]
  have hhalf : (1 + (1 - s ^ 2 / 2)) / 2 = 1 - s ^ 2 / 4 := by ring
  unfold chordInv chordS1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hhalf]
  exact mul_div_cancel_right₀ s (Real.sqrt_pos.mpr hrad_pos).ne'

lemma chordS1_chordInv {θ : Euc2} (hθ : ‖θ‖ = 1) (hθ0 : -1 < θ 0) :
    chordS1 (chordInv θ) = θ := by
  have hsq : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hθ]; norm_num
  have hpos : 0 < (1 + θ 0) / 2 := by linarith only [hθ0]
  have hs2 : chordInv θ ^ 2 = 2 * (1 - θ 0) := by
    unfold chordInv
    rw [div_pow, Real.sq_sqrt hpos.le]
    have h1 : θ 1 ^ 2 = (1 - θ 0) * (1 + θ 0) := by nlinarith only [hsq]
    rw [h1]; field_simp [show (1 : ℝ) + θ 0 ≠ 0 by linarith only [hθ0]]
  have hrad : 1 - chordInv θ ^ 2 / 4 = (1 + θ 0) / 2 := by rw [hs2]; ring
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, chordS1, Matrix.cons_val_zero, hs2]; ring
  · simp only [Fin.mk_one, Fin.isValue, chordS1, Matrix.cons_val_one, hrad]
    unfold chordInv
    exact div_mul_cancel₀ (θ 1) (Real.sqrt_pos.mpr hpos).ne'

/-- 4D algebraic chord map `(q, v) ↦ torusThickMap (chordS1 q₀) (chordS1 q₁) v` onto the
puncture neighborhood of `modelPuncturedTorus4D`. -/
def torusChordMap (z : Euc4) : Euc4 :=
  torusThickMap (chordS1 ((euc4ToEuc2Prod z).1 0)) (chordS1 ((euc4ToEuc2Prod z).1 1)) (euc4ToEuc2Prod z).2

lemma torusChordMap_mem_modelPuncturedTorus4D {z : Euc4}
    (hq_lo : 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖) (hq_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    torusChordMap z ∈ modelPuncturedTorus4D := by
  let q := (euc4ToEuc2Prod z).1
  have hq0 : |q 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_hi
  have hq1 : |q 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_hi
  let θ : BoundaryS1 := ⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by linarith only [hq0]))⟩
  let φ : BoundaryS1 := ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by linarith only [hq1]))⟩
  let v : ClosedD2 := ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩
  refine ⟨((θ, φ), v), ⟨?_, mem_univ v⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
  rw [norm_sq_chordS1_sub_e0 (by linarith only [hq0]), norm_sq_chordS1_sub_e0 (by linarith only [hq1]),
    ← euc2_norm_sq_expand]
  nlinarith only [hq_lo, norm_nonneg q]

/-- **Smooth `S¹`-Diffeomorphism Lifting Theorem (`exists_smooth_circle_diffeo_lift`)**:
Given ANY `C^∞` map `σ : ℝ → Euc2` with `σ(t + 2π) = σ(t)`, `‖σ t‖ = 1`, `deriv σ t ≠ 0`,
and bijectivity on `[0, 2π) → S¹`, constructs an explicit `C^∞` lift `α : ℝ → ℝ` and sign
`ε ∈ {+1, -1}` via `α(t) = θ₀ + ∫₀ᵗ (σ₀ σ₁' - σ₁ σ₀')` such that:
- `(cos (α t), sin (α t)) = σ t` for all `t ∈ ℝ`,
- `α (t + 2π) = α t + 2π * ε` for all `t ∈ ℝ`,
- `0 < ε * deriv α t` for all `t ∈ ℝ`! -/
theorem exists_smooth_circle_diffeo_lift
    {sig : ℝ → Euc2} (hsig_cd : ContDiff ℝ ∞ sig)
    (hsig_per : ∀ t : ℝ, sig (t + 2 * Real.pi) = sig t)
    (hsig_unit : ∀ t : ℝ, ‖sig t‖ = 1)
    (hsig_imm : ∀ t : ℝ, deriv sig t ≠ 0)
    (hsig_inj : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < 2 * Real.pi → 0 ≤ t₂ → t₂ < 2 * Real.pi →
      sig t₁ = sig t₂ → t₁ = t₂)
    (hsig_surj : ∀ u : Euc2, ‖u‖ = 1 → ∃ t : ℝ, 0 ≤ t ∧ t < 2 * Real.pi ∧ sig t = u) :
    ∃ (α : ℝ → ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      ContDiff ℝ ∞ α ∧
      (∀ t : ℝ, WithLp.toLp 2 ![Real.cos (α t), Real.sin (α t)] = sig t) ∧
      (∀ t : ℝ, α (t + 2 * Real.pi) = α t + 2 * Real.pi * ε) ∧
      (∀ t : ℝ, 0 < ε * deriv α t) := by
  let σ₀ : ℝ → ℝ := fun t => sig t 0
  let σ₁ : ℝ → ℝ := fun t => sig t 1
  have hσ₀_cd : ContDiff ℝ ∞ σ₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hsig_cd
  have hσ₁_cd : ContDiff ℝ ∞ σ₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hsig_cd
  have hsq : ∀ t : ℝ, σ₀ t ^ 2 + σ₁ t ^ 2 = 1 := fun t => by
    have h := euc2_norm_sq_expand (sig t); rw [hsig_unit t] at h; linarith only [h]
  have hd_coord : ∀ t : ℝ, deriv σ₀ t = deriv sig t 0 ∧ deriv σ₁ t = deriv sig t 1 := fun t => by
    have hd := (hsig_cd.differentiable (by simp) t).hasDerivAt
    have h0 : HasDerivAt σ₀ (deriv sig t 0) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
    have h1 : HasDerivAt σ₁ (deriv sig t 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t hd
    exact ⟨h0.deriv, h1.deriv⟩
  have horth : ∀ t : ℝ, σ₀ t * deriv σ₀ t + σ₁ t * deriv σ₁ t = 0 := fun t => by
    have h1 : HasDerivAt (fun s => σ₀ s ^ 2 + σ₁ s ^ 2)
        (2 * σ₀ t * deriv σ₀ t + 2 * σ₁ t * deriv σ₁ t) t := by
      have ha := ((hσ₀_cd.differentiable (by simp) t).hasDerivAt.pow 2)
      have hb := ((hσ₁_cd.differentiable (by simp) t).hasDerivAt.pow 2)
      convert ha.add hb using 1; ring
    have h2 : HasDerivAt (fun s => σ₀ s ^ 2 + σ₁ s ^ 2) 0 t := by
      have : (fun s => σ₀ s ^ 2 + σ₁ s ^ 2) = fun _ => (1 : ℝ) := funext hsq
      rw [this]; exact hasDerivAt_const t (1 : ℝ)
    linarith only [h1.unique h2]
  let angVel : ℝ → ℝ := fun t => σ₀ t * deriv σ₁ t - σ₁ t * deriv σ₀ t
  have hω_cd : ContDiff ℝ ∞ angVel :=
    (hσ₀_cd.mul (contDiffOn_univ.mp (hσ₁_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)))).sub
      (hσ₁_cd.mul (contDiffOn_univ.mp (hσ₀_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))))
  have hω_sq : ∀ t : ℝ, angVel t ^ 2 = deriv σ₀ t ^ 2 + deriv σ₁ t ^ 2 := fun t => by
    have h1 : angVel t ^ 2 + (σ₀ t * deriv σ₀ t + σ₁ t * deriv σ₁ t) ^ 2 =
        (σ₀ t ^ 2 + σ₁ t ^ 2) * (deriv σ₀ t ^ 2 + deriv σ₁ t ^ 2) := by dsimp only [angVel]; ring
    rw [horth t, hsq t] at h1; linarith only [h1]
  have hω_ne : ∀ t : ℝ, angVel t ≠ 0 := fun t h0 => by
    have hsum : deriv σ₀ t ^ 2 + deriv σ₁ t ^ 2 = 0 := by rw [← hω_sq t, h0]; norm_num
    have hd0 : deriv σ₀ t = 0 := by nlinarith only [hsum, sq_nonneg (deriv σ₀ t), sq_nonneg (deriv σ₁ t)]
    have hd1 : deriv σ₁ t = 0 := by nlinarith only [hsum, sq_nonneg (deriv σ₀ t), sq_nonneg (deriv σ₁ t)]
    apply hsig_imm t
    ext i; fin_cases i
    · change deriv sig t 0 = 0; rw [← (hd_coord t).1, hd0]
    · change deriv sig t 1 = 0; rw [← (hd_coord t).2, hd1]
  have hω_sign : (∀ t : ℝ, 0 < angVel t) ∨ (∀ t : ℝ, angVel t < 0) := by
    by_cases h0 : 0 < angVel 0
    · left; intro t
      by_contra hle; push Not at hle
      have hlt : angVel t < 0 := lt_of_le_of_ne hle (hω_ne t)
      have h0mem : (0 : ℝ) ∈ Set.Icc (angVel t) (angVel 0) := ⟨hlt.le, h0.le⟩
      rcases le_total t 0 with ht0 | h0t
      · obtain ⟨c, -, hc⟩ := intermediate_value_Icc ht0 hω_cd.continuous.continuousOn h0mem
        exact hω_ne c hc
      · obtain ⟨c, -, hc⟩ := intermediate_value_Icc' h0t hω_cd.continuous.continuousOn h0mem
        exact hω_ne c hc
    · right; intro t
      have hlt0 : angVel 0 < 0 := lt_of_le_of_ne (le_of_not_gt h0) (hω_ne 0)
      by_contra hge; push Not at hge
      have hgt : 0 < angVel t := lt_of_le_of_ne hge (hω_ne t).symm
      have h0mem : (0 : ℝ) ∈ Set.Icc (angVel 0) (angVel t) := ⟨hlt0.le, hgt.le⟩
      rcases le_total 0 t with h0t | ht0
      · obtain ⟨c, -, hc⟩ := intermediate_value_Icc h0t hω_cd.continuous.continuousOn h0mem
        exact hω_ne c hc
      · obtain ⟨c, -, hc⟩ := intermediate_value_Icc' ht0 hω_cd.continuous.continuousOn h0mem
        exact hω_ne c hc
  -- Initial angle `θ₀` with `(cos θ₀, sin θ₀) = σ 0` via `Complex.arg`!
  let z0 : ℂ := ⟨σ₀ 0, σ₁ 0⟩
  have hz0_norm : ‖z0‖ = 1 := by
    have h1 : ‖z0‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h0 := hsq 0
      dsimp only [z0]; nlinarith only [h0]
    nlinarith only [h1, norm_nonneg z0]
  let θ₀ : ℝ := Complex.arg z0
  have hθ₀_cos : Real.cos θ₀ = σ₀ 0 := by
    have := Complex.cos_arg (show z0 ≠ 0 by intro h; rw [h, norm_zero] at hz0_norm; norm_num at hz0_norm)
    simpa [θ₀, hz0_norm, z0] using this
  have hθ₀_sin : Real.sin θ₀ = σ₁ 0 := by
    have := Complex.sin_arg z0
    simpa [θ₀, hz0_norm, z0] using this
  let α : ℝ → ℝ := fun t => θ₀ + ∫ s in (0 : ℝ)..t, angVel s
  have hα_deriv : ∀ t : ℝ, HasDerivAt α (angVel t) t := fun t => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hω_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hω_cd.continuous.stronglyMeasurableAtFilter _ _)
      hω_cd.continuous.continuousAt
    have h2 : HasDerivAt (fun s => θ₀ + ∫ u in (0 : ℝ)..s, angVel u) (0 + angVel t) t :=
      (hasDerivAt_const t θ₀).add h1
    exact h2.congr_deriv (zero_add _)
  have hα_cd : ContDiff ℝ ∞ α := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hα_deriv t).continuousAt
    | succ k =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hα_deriv t).differentiableAt, by simp, ?_⟩
      have hEq : deriv α = angVel := funext fun t => (hα_deriv t).deriv
      rw [hEq]; exact hω_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  -- Verify `(cos (α t), sin (α t)) = σ t` by checking `d/dt (cos(α t) σ₀ t + sin(α t) σ₁ t) = 0`!
  have hcos_sin : ∀ t : ℝ, Real.cos (α t) = σ₀ t ∧ Real.sin (α t) = σ₁ t := by
    have hdot_eq1 : ∀ t : ℝ, Real.cos (α t) * σ₀ t + Real.sin (α t) * σ₁ t = 1 := by
      let h : ℝ → ℝ := fun t => Real.cos (α t) * σ₀ t + Real.sin (α t) * σ₁ t
      have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := fun t => by
        have h1 : HasDerivAt (fun s => Real.cos (α s) * σ₀ s)
            (-(Real.sin (α t)) * angVel t * σ₀ t + Real.cos (α t) * deriv σ₀ t) t :=
          ((Real.hasDerivAt_cos (α t)).comp t (hα_deriv t)).mul
            ((hσ₀_cd.differentiable (by simp) t).hasDerivAt)
        have h2 : HasDerivAt (fun s => Real.sin (α s) * σ₁ s)
            (Real.cos (α t) * angVel t * σ₁ t + Real.sin (α t) * deriv σ₁ t) t :=
          ((Real.hasDerivAt_sin (α t)).comp t (hα_deriv t)).mul
            ((hσ₁_cd.differentiable (by simp) t).hasDerivAt)
        have hσ0' : deriv σ₀ t = -(angVel t * σ₁ t) := by
          have hA := horth t; have hB := hsq t
          have hI : deriv σ₀ t = deriv σ₀ t * (σ₀ t ^ 2 + σ₁ t ^ 2) -
              σ₀ t * (σ₀ t * deriv σ₀ t + σ₁ t * deriv σ₁ t) := by rw [hA, hB]; ring
          rw [hI]; dsimp only [angVel]; ring
        have hσ1' : deriv σ₁ t = angVel t * σ₀ t := by
          have hA := horth t; have hB := hsq t
          have hI : deriv σ₁ t = deriv σ₁ t * (σ₀ t ^ 2 + σ₁ t ^ 2) -
              σ₁ t * (σ₀ t * deriv σ₀ t + σ₁ t * deriv σ₁ t) := by rw [hA, hB]; ring
          rw [hI]; dsimp only [angVel]; ring
        exact (h1.add h2).congr_deriv (by rw [hσ0', hσ1']; ring)
      have hh0 : h 0 = 1 := by
        dsimp only [h, α]
        rw [intervalIntegral.integral_same, add_zero, hθ₀_cos, hθ₀_sin]
        have h0 := hsq 0; nlinarith only [h0]
      intro t
      have hconst : h t = h 0 := is_const_of_deriv_eq_zero (fun x => (hh_deriv x).differentiableAt)
        (fun x => (hh_deriv x).deriv) t 0
      change h t = 1; rw [hconst, hh0]
    intro t
    have h1 := hdot_eq1 t
    have hcs := Real.cos_sq_add_sin_sq (α t)
    have h2 := hsq t
    have hdiff_sq : (Real.cos (α t) - σ₀ t) ^ 2 + (Real.sin (α t) - σ₁ t) ^ 2 = 0 := by
      nlinarith only [h1, hcs, h2]
    exact ⟨by nlinarith only [hdiff_sq, sq_nonneg (Real.cos (α t) - σ₀ t), sq_nonneg (Real.sin (α t) - σ₁ t)],
      by nlinarith only [hdiff_sq, sq_nonneg (Real.cos (α t) - σ₀ t), sq_nonneg (Real.sin (α t) - σ₁ t)]⟩
  have hω_per : ∀ t : ℝ, angVel (t + 2 * Real.pi) = angVel t := fun t => by
    have h0p : ∀ s, σ₀ (s + 2 * Real.pi) = σ₀ s := fun s => congrArg (fun v : Euc2 => v 0) (hsig_per s)
    have h1p : ∀ s, σ₁ (s + 2 * Real.pi) = σ₁ s := fun s => congrArg (fun v : Euc2 => v 1) (hsig_per s)
    have hd0 : deriv σ₀ (t + 2 * Real.pi) = deriv σ₀ t := by
      have h1 : HasDerivAt (fun s => σ₀ (s + 2 * Real.pi)) (deriv σ₀ (t + 2 * Real.pi)) t := by
        have hadd : HasDerivAt (fun s => s + 2 * Real.pi) (1 : ℝ) t := (hasDerivAt_id t).add_const (2 * Real.pi)
        exact ((hσ₀_cd.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp t hadd).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun s => σ₀ (s + 2 * Real.pi)) (deriv σ₀ t) t := by
        rw [show (fun s => σ₀ (s + 2 * Real.pi)) = σ₀ from funext h0p]
        exact (hσ₀_cd.differentiable (by simp) t).hasDerivAt
      exact h1.unique h2
    have hd1 : deriv σ₁ (t + 2 * Real.pi) = deriv σ₁ t := by
      have h1 : HasDerivAt (fun s => σ₁ (s + 2 * Real.pi)) (deriv σ₁ (t + 2 * Real.pi)) t := by
        have hadd : HasDerivAt (fun s => s + 2 * Real.pi) (1 : ℝ) t := (hasDerivAt_id t).add_const (2 * Real.pi)
        exact ((hσ₁_cd.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt.comp t hadd).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun s => σ₁ (s + 2 * Real.pi)) (deriv σ₁ t) t := by
        rw [show (fun s => σ₁ (s + 2 * Real.pi)) = σ₁ from funext h1p]
        exact (hσ₁_cd.differentiable (by simp) t).hasDerivAt
      exact h1.unique h2
    dsimp only [angVel]; rw [h0p t, h1p t, hd0, hd1]
  have hα_shift_const : ∀ t : ℝ, α (t + 2 * Real.pi) - α t = α (2 * Real.pi) - α 0 := by
    let g : ℝ → ℝ := fun t => α (t + 2 * Real.pi) - α t
    have hg_d : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
      have h1 : HasDerivAt (fun s => α (s + 2 * Real.pi)) (angVel (t + 2 * Real.pi)) t := by
        have hadd : HasDerivAt (fun s => s + 2 * Real.pi) (1 : ℝ) t := (hasDerivAt_id t).add_const (2 * Real.pi)
        exact ((hα_deriv (t + 2 * Real.pi)).comp t hadd).congr_deriv (mul_one _)
      have h2 := h1.sub (hα_deriv t)
      rw [hω_per t, sub_self] at h2; exact h2
    intro t
    have := is_const_of_deriv_eq_zero (fun x => (hg_d x).differentiableAt) (fun x => (hg_d x).deriv) t 0
    simpa only [g, zero_add] using this
  -- Show `α(2π) - α(0) = 2π` when `ω > 0`, and `-2π` when `ω < 0`!
  rcases hω_sign with hpos | hneg
  · have hstrict : StrictMono α :=
      strictMono_of_deriv_pos fun t => by rw [(hα_deriv t).deriv]; exact hpos t
    have hdiff_eq : α (2 * Real.pi) - α 0 = 2 * Real.pi := by
      have hlt : α 0 < α (2 * Real.pi) := hstrict (by positivity)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hsmall | hbig
      · -- `α(2π) - α(0) < 2π`: midpoint angle `θ_mid = (α(2π) + α(0) + 2π) / 2` is missed!
        let θ_mid : ℝ := (α (2 * Real.pi) + (α 0 + 2 * Real.pi)) / 2
        let u : Euc2 := WithLp.toLp 2 ![Real.cos θ_mid, Real.sin θ_mid]
        have hu1 : ‖u‖ = 1 := by
          have h1 : ‖u‖ ^ 2 = 1 := by
            rw [euc2_norm_sq_expand]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact Real.cos_sq_add_sin_sq θ_mid
          nlinarith only [h1, norm_nonneg u]
        obtain ⟨t, ht0, ht2pi, hσt⟩ := hsig_surj u hu1
        have hct : Real.cos (α t) = Real.cos θ_mid := by
          rw [(hcos_sin t).1]; exact congrArg (fun v : Euc2 => v 0) hσt
        have hst : Real.sin (α t) = Real.sin θ_mid := by
          rw [(hcos_sin t).2]; exact congrArg (fun v : Euc2 => v 1) hσt
        have hcos_sub : Real.cos (θ_mid - α t) = 1 := by
          rw [Real.cos_sub, ← hct, ← hst]; linarith only [Real.cos_sq_add_sin_sq (α t)]
        have hlo : 0 < θ_mid - α t := by
          have : α t < α (2 * Real.pi) := hstrict ht2pi
          dsimp only [θ_mid]; linarith only [this, hsmall]
        have hhi : θ_mid - α t < 2 * Real.pi := by
          have : α 0 ≤ α t := hstrict.monotone ht0
          dsimp only [θ_mid]; linarith only [this, hsmall]
        have hne1 : Real.cos (θ_mid - α t) < 1 := by
          rcases le_or_gt (θ_mid - α t) Real.pi with hle | hgt
          · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hlo.le, hle⟩ hlo
            simpa only [Real.cos_zero] using this
          · have hsub : 2 * Real.pi - (θ_mid - α t) ∈ Set.Icc 0 Real.pi := ⟨by linarith only [hhi], by linarith only [hgt]⟩
            have hpos' : 0 < 2 * Real.pi - (θ_mid - α t) := by linarith only [hhi]
            have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub hpos'
            rw [Real.cos_two_pi_sub, Real.cos_zero] at this; exact this
        linarith only [hcos_sub, hne1]
      · -- `α(2π) - α(0) > 2π`: by IVT, some `t ∈ (0, 2π)` has `α t = α 0 + 2π`, contradicting `hσ_inj`!
        have hmem_iv : α 0 + 2 * Real.pi ∈ Set.Ioo (α 0) (α (2 * Real.pi)) :=
          ⟨by linarith only [Real.pi_pos], by linarith only [hbig]⟩
        obtain ⟨t, ht_mem, hαt⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          hα_cd.continuous.continuousOn hmem_iv
        have hσt : sig t = sig 0 := by
          ext i; fin_cases i
          · change σ₀ t = σ₀ 0; rw [← (hcos_sin t).1, ← (hcos_sin 0).1, hαt, Real.cos_add_two_pi]
          · change σ₁ t = σ₁ 0; rw [← (hcos_sin t).2, ← (hcos_sin 0).2, hαt, Real.sin_add_two_pi]
        have ht0 := hsig_inj t 0 ht_mem.1.le ht_mem.2 le_rfl (by positivity) hσt
        linarith only [ht_mem.1, ht0]
    refine ⟨α, 1, Or.inl rfl, hα_cd, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · ext i; fin_cases i
      · exact (hcos_sin t).1
      · exact (hcos_sin t).2
    · have := hα_shift_const t; linarith only [this, hdiff_eq]
    · rw [one_mul, (hα_deriv t).deriv]; exact hpos t
  · have hstrict : StrictAnti α :=
      strictAnti_of_deriv_neg fun t => by rw [(hα_deriv t).deriv]; exact hneg t
    have hdiff_eq : α (2 * Real.pi) - α 0 = -(2 * Real.pi) := by
      have hgt : α (2 * Real.pi) < α 0 := hstrict (by positivity)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hbig | hsmall
      · -- `α(2π) < α(0) - 2π`: some `t ∈ (0, 2π)` has `α t = α 0 - 2π`, contradicting `hσ_inj`!
        have hmem_iv : α 0 - 2 * Real.pi ∈ Set.Ioo (α (2 * Real.pi)) (α 0) :=
          ⟨by linarith only [hbig], by linarith only [Real.pi_pos]⟩
        obtain ⟨t, ht_mem, hαt⟩ := intermediate_value_Ioo' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          hα_cd.continuous.continuousOn hmem_iv
        have hσt : sig t = sig 0 := by
          ext i; fin_cases i
          · change σ₀ t = σ₀ 0; rw [← (hcos_sin t).1, ← (hcos_sin 0).1, hαt, Real.cos_sub_two_pi]
          · change σ₁ t = σ₁ 0; rw [← (hcos_sin t).2, ← (hcos_sin 0).2, hαt, Real.sin_sub_two_pi]
        have ht0 := hsig_inj t 0 ht_mem.1.le ht_mem.2 le_rfl (by positivity) hσt
        linarith only [ht_mem.1, ht0]
      · -- `α(0) - 2π < α(2π)`: midpoint angle is missed!
        let θ_mid : ℝ := (α (2 * Real.pi) + (α 0 - 2 * Real.pi)) / 2
        let u : Euc2 := WithLp.toLp 2 ![Real.cos θ_mid, Real.sin θ_mid]
        have hu1 : ‖u‖ = 1 := by
          have h1 : ‖u‖ ^ 2 = 1 := by
            rw [euc2_norm_sq_expand]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact Real.cos_sq_add_sin_sq θ_mid
          nlinarith only [h1, norm_nonneg u]
        obtain ⟨t, ht0, ht2pi, hσt⟩ := hsig_surj u hu1
        have hct : Real.cos (α t) = Real.cos θ_mid := by
          rw [(hcos_sin t).1]; exact congrArg (fun v : Euc2 => v 0) hσt
        have hst : Real.sin (α t) = Real.sin θ_mid := by
          rw [(hcos_sin t).2]; exact congrArg (fun v : Euc2 => v 1) hσt
        have hcos_sub : Real.cos (α t - θ_mid) = 1 := by
          rw [Real.cos_sub, ← hct, ← hst]; linarith only [Real.cos_sq_add_sin_sq (α t)]
        have hlo : 0 < α t - θ_mid := by
          have : α (2 * Real.pi) < α t := hstrict ht2pi
          dsimp only [θ_mid]; linarith only [this, hsmall]
        have hhi : α t - θ_mid < 2 * Real.pi := by
          have : α t ≤ α 0 := hstrict.antitone ht0
          dsimp only [θ_mid]; linarith only [this, hsmall]
        have hne1 : Real.cos (α t - θ_mid) < 1 := by
          rcases le_or_gt (α t - θ_mid) Real.pi with hle | hgt
          · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hlo.le, hle⟩ hlo
            simpa only [Real.cos_zero] using this
          · have hsub : 2 * Real.pi - (α t - θ_mid) ∈ Set.Icc 0 Real.pi := ⟨by linarith only [hhi], by linarith only [hgt]⟩
            have hpos' : 0 < 2 * Real.pi - (α t - θ_mid) := by linarith only [hhi]
            have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub hpos'
            rw [Real.cos_two_pi_sub, Real.cos_zero] at this; exact this
        linarith only [hcos_sub, hne1]
    refine ⟨α, -1, Or.inr rfl, hα_cd, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · ext i; fin_cases i
      · exact (hcos_sin t).1
      · exact (hcos_sin t).2
    · have := hα_shift_const t; linarith only [this, hdiff_eq]
    · rw [(hα_deriv t).deriv]; linarith only [hneg t]

end ChordCoordsAndCircleDiffeoLift

/-! ## Part 3 — Polar Torus Coordinates & Smooth Seam-Collar Isotopy (`exists_torus_seam_collar_4d`) -/

section TorusPolarAndSeamCollar

/-- Polar-to-torus 2D embedding `z ↦ (z / ‖z‖, chordS1 (‖z‖ - 1))` on `{1/2 < ‖z‖ < 3/2}`:
maps `‖z‖ ∈ [1/2, 3/2]` cleanly into `S¹ × S¹` with `‖φ - e₀‖² = (‖z‖ - 1)²` identically! -/
def torusPolar2D (z : Euc2) : Euc2 × Euc2 :=
  ((‖z‖⁻¹) • z, chordS1 (‖z‖ - 1))

/-- 4D flat-core polar torus embedding `(z, v) ↦ torusThickMap (z / ‖z‖) (chordS1 (‖z‖ - 1)) v`. -/
def torusPolar4D (z : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod z
  torusThickMap ((‖p.1‖⁻¹) • p.1) (chordS1 (‖p.1‖ - 1)) p.2

/-- Exact 2D map from chord coordinates `q = (q₀, q₁)` to `z`-space:
`chordToZ q = (1 + q₁) • chordS1 q₀`, satisfying `torusPolar4D (chordToZ q, v) = torusChordMap (q, v)`! -/
def chordToZ (q : Euc2) : Euc2 :=
  (1 + q 1) • chordS1 (q 0)

lemma norm_chordToZ {q : Euc2} (hq0 : |q 0| ≤ 2) (hq1 : -1 < q 1) :
    ‖chordToZ q‖ = 1 + q 1 := by
  unfold chordToZ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hq1]), norm_chordS1 hq0, mul_one]

lemma torusPolar4D_chordToZ {q v : Euc2} (hq0 : |q 0| ≤ 2) (hq1 : -1 < q 1) :
    torusPolar4D (euc2ProdToEuc4 (chordToZ q, v)) = torusChordMap (euc2ProdToEuc4 (q, v)) := by
  unfold torusPolar4D torusChordMap
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_chordToZ hq0 hq1]
  have hne : (1 : ℝ) + q 1 ≠ 0 := by linarith only [hq1]
  have h1 : (1 + q 1)⁻¹ • chordToZ q = chordS1 (q 0) := by
    unfold chordToZ; rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [h1, add_sub_cancel_left]

lemma norm_sq_chordToZ_sub_e0 {q : Euc2} (hq0 : |q 0| ≤ 2) :
    ‖chordToZ q - torusBaseE0‖ ^ 2 = q 1 ^ 2 + (1 + q 1) * q 0 ^ 2 := by
  have hrad : 0 ≤ 1 - q 0 ^ 2 / 4 := by
    have hsq : q 0 ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith only [hq0, abs_nonneg (q 0)]
    linarith only [hsq]
  rw [euc2_norm_sq_expand]
  simp only [PiLp.sub_apply, chordToZ, PiLp.smul_apply, smul_eq_mul, chordS1, torusBaseE0,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, mul_pow, Real.sq_sqrt hrad]
  ring

lemma norm_chordToZ_sub_e0_bounds {q : Euc2} (hq : ‖q‖ = 1 / 4) :
    1 / 5 < ‖chordToZ q - torusBaseE0‖ ∧ ‖chordToZ q - torusBaseE0‖ < 3 / 10 := by
  have hsq : q 0 ^ 2 + q 1 ^ 2 = 1 / 16 := by rw [← euc2_norm_sq_expand, hq]; norm_num
  have hq0 : |q 0| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq.le
  have hq1 : |q 1| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq.le
  have h1 := norm_sq_chordToZ_sub_e0 (by linarith only [hq0] : |q 0| ≤ 2)
  have h2 : q 1 ^ 2 + (1 + q 1) * q 0 ^ 2 = 1 / 16 + q 1 * q 0 ^ 2 := by linarith only [hsq]
  have hq0sq : q 0 ^ 2 ≤ 1 / 16 := by nlinarith only [hsq, sq_nonneg (q 1)]
  have hlo_q1 : -(1 / 4 : ℝ) ≤ q 1 := (abs_le.mp hq1).1
  have hhi_q1 : q 1 ≤ 1 / 4 := (abs_le.mp hq1).2
  have hlo : 3 / 64 ≤ ‖chordToZ q - torusBaseE0‖ ^ 2 := by
    rw [h1, h2]; nlinarith only [hlo_q1, hq0sq, sq_nonneg (q 0)]
  have hhi : ‖chordToZ q - torusBaseE0‖ ^ 2 ≤ 5 / 64 := by
    rw [h1, h2]; nlinarith only [hhi_q1, hq0sq, sq_nonneg (q 0)]
  exact ⟨by nlinarith only [hlo, norm_nonneg (chordToZ q - torusBaseE0)],
    by nlinarith only [hhi, norm_nonneg (chordToZ q - torusBaseE0)]⟩

lemma torusPolar_punctured_of_ray {u : Euc2} (hu : ‖u‖ = 1) {t₁ t₂ : ℝ}
    (ht1 : 0 < t₁) (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ 9 / 20) :
    let g : Euc2 → ℝ := fun z => (‖z‖ - 1) ^ 2 + (2 - 2 * z 0 / ‖z‖)
    g (torusBaseE0 + t₁ • u) ≤ g (torusBaseE0 + t₂ • u) := by
  intro g
  let h : ℝ → ℝ := fun t => g (torusBaseE0 + t • u)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu]; norm_num
  have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) (9 / 20), 0 < ‖torusBaseE0 + t • u‖ := fun t ht => by
    have htri : ‖torusBaseE0‖ - ‖t • u‖ ≤ ‖torusBaseE0 + t • u‖ := by
      have := norm_sub_norm_le torusBaseE0 (-(t • u))
      simpa [norm_neg, sub_neg_eq_add] using this
    have he0 : ‖torusBaseE0‖ = 1 := by
      have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by
        rw [euc2_norm_sq_expand]; simp [torusBaseE0]
      nlinarith only [h1, norm_nonneg torusBaseE0]
    rw [he0, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hu, mul_one] at htri
    linarith only [htri, ht.2]
  have hr_sq : ∀ t : ℝ, ‖torusBaseE0 + t • u‖ ^ 2 = 1 + 2 * t * u 0 + t ^ 2 := fun t => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    nlinarith only [hu_sq]
  have hr_eq : ∀ t : ℝ, ‖torusBaseE0 + t • u‖ = Real.sqrt (1 + 2 * t * u 0 + t ^ 2) := fun t => by
    rw [← hr_sq t, Real.sqrt_sq (norm_nonneg _)]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (9 / 20),
      HasDerivAt h
        (2 * t / (‖torusBaseE0 + t • u‖ ^ 3 * (‖torusBaseE0 + t • u‖ + 1)) *
          ((u 0 + t) * (2 * u 0 + t) * ‖torusBaseE0 + t • u‖ ^ 2 +
            u 1 ^ 2 * (‖torusBaseE0 + t • u‖ + 1))) t := fun t ht => by
    let r : ℝ → ℝ := fun s => Real.sqrt (1 + 2 * s * u 0 + s ^ 2)
    have hr_val : r t = ‖torusBaseE0 + t • u‖ := (hr_eq t).symm
    have hrad_pos : 0 < 1 + 2 * t * u 0 + t ^ 2 := by rw [← hr_sq t]; exact sq_pos_of_pos (hr_pos t ht)
    have hr_d : HasDerivAt r ((u 0 + t) / r t) t := by
      have hp : HasDerivAt (fun s => 1 + 2 * s * u 0 + s ^ 2) (2 * u 0 + 2 * t) t := by
        have h1 : HasDerivAt (fun s => 1 + 2 * s * u 0 + s ^ 2)
            ((0 : ℝ) + 2 * (1 : ℝ) * u 0 + (2 : ℕ) * t ^ (2 - 1) * (1 : ℝ)) t :=
          ((hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (u 0))).add
            ((hasDerivAt_id t).pow 2)
        have hEq : (0 : ℝ) + 2 * (1 : ℝ) * u 0 + (2 : ℕ) * t ^ (2 - 1) * (1 : ℝ) = 2 * u 0 + 2 * t := by
          norm_num
        exact h1.congr_deriv hEq
      have hsqd := hp.sqrt hrad_pos.ne'
      have hEq2 : (2 * u 0 + 2 * t) / (2 * r t) = (u 0 + t) / r t := by
        dsimp only [r]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']
      exact hsqd.congr_deriv hEq2
    have h_eq : h = fun s => (r s - 1) ^ 2 + (2 - 2 * (1 + s * u 0) / r s) := by
      funext s; dsimp only [h, g]
      rw [hr_eq s]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero]
      rfl
    rw [h_eq]
    have hnum_d : HasDerivAt (fun s => 2 * (1 + s * u 0)) (2 * u 0) t := by
      have h1 := (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).mul_const (u 0))).const_mul (2 : ℝ))
      exact h1.congr_deriv (by ring)
    have h1 := ((hr_d.sub_const (1 : ℝ)).pow 2).add
      ((hasDerivAt_const t (2 : ℝ)).sub (hnum_d.div hr_d (by rw [hr_val]; exact (hr_pos t ht).ne')))
    refine h1.congr_deriv ?_
    have hrt_pos : 0 < r t := by rw [hr_val]; exact hr_pos t ht
    have hrt_sq : r t ^ 2 = 1 + 2 * t * u 0 + t ^ 2 := by rw [hr_val]; exact hr_sq t
    rw [hr_val] at hrt_pos hrt_sq ⊢
    norm_num
    field_simp [hrt_pos.ne', (show ‖torusBaseE0 + t • u‖ + 1 ≠ 0 by linarith only [hrt_pos])]
    have hfact : (‖torusBaseE0 + t • u‖ ^ 2 * (‖torusBaseE0 + t • u‖ - 1) * (u 0 + t) +
        -(‖torusBaseE0 + t • u‖ ^ 2 * u 0 - (u 0 + t) * (1 + u 0 * t))) *
        (‖torusBaseE0 + t • u‖ + 1) =
        (‖torusBaseE0 + t • u‖ ^ 2 - 1) * (u 0 + t) * ‖torusBaseE0 + t • u‖ ^ 2 +
        ((u 0 + t) * (1 + u 0 * t) - u 0 * ‖torusBaseE0 + t • u‖ ^ 2) *
          (‖torusBaseE0 + t • u‖ + 1) := by ring
    have hu1 : u 1 ^ 2 = 1 - u 0 ^ 2 := by linarith only [hu_sq]
    have hEq_goal : (‖torusBaseE0 + t • u‖ ^ 2 * (‖torusBaseE0 + t • u‖ - 1) * (u 0 + t) +
        -(‖torusBaseE0 + t • u‖ ^ 2 * u 0 - (u 0 + t) * (1 + u 0 * t))) *
        (‖torusBaseE0 + t • u‖ + 1) =
        t * (‖torusBaseE0 + t • u‖ ^ 2 * (u 0 + t) * (2 * u 0 + t) +
          (‖torusBaseE0 + t • u‖ + 1) * u 1 ^ 2) := by
      rw [hfact, hrt_sq, hu1]; ring
    linarith only [hEq_goal]
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (9 / 20), 0 < deriv h t := fun t ht => by
    rw [(hderiv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have hrp : 0 < ‖torusBaseE0 + t • u‖ := hr_pos t ⟨ht.1.le, ht.2.le⟩
    have hr_lo : 11 / 20 ≤ ‖torusBaseE0 + t • u‖ := by
      have htri : ‖torusBaseE0‖ - ‖t • u‖ ≤ ‖torusBaseE0 + t • u‖ := by
        have := norm_sub_norm_le torusBaseE0 (-(t • u))
        simpa [norm_neg, sub_neg_eq_add] using this
      have he0 : ‖torusBaseE0‖ = 1 := by
        have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
        nlinarith only [h1, norm_nonneg torusBaseE0]
      rw [he0, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le, hu, mul_one] at htri
      linarith only [htri, ht.2]
    have hr_hi : ‖torusBaseE0 + t • u‖ ≤ 29 / 20 := by
      have htri : ‖torusBaseE0 + t • u‖ ≤ ‖torusBaseE0‖ + ‖t • u‖ := norm_add_le _ _
      have he0 : ‖torusBaseE0‖ = 1 := by
        have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
        nlinarith only [h1, norm_nonneg torusBaseE0]
      rw [he0, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le, hu, mul_one] at htri
      linarith only [htri, ht.2]
    refine mul_pos (div_pos (by linarith only [ht.1]) (by positivity)) ?_
    by_cases hneg_p : (u 0 + t) * (2 * u 0 + t) < 0
    · have hu0_lo : -t < u 0 := by nlinarith only [hneg_p, ht.1]
      have hu0_hi : u 0 < 0 := by nlinarith only [hneg_p, ht.1]
      have hu0_sq : u 0 ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith only [hu0_lo, hu0_hi, ht.2]
      have hu1_sq : 319 / 400 ≤ u 1 ^ 2 := by linarith only [hu_sq, hu0_sq]
      have hp_lo : -(1 / 20 : ℝ) ≤ (u 0 + t) * (2 * u 0 + t) := by
        have h1 : (u 0 + t) * (2 * u 0 + t) = 2 * (u 0 + 3 * t / 4) ^ 2 - t ^ 2 / 8 := by ring
        nlinarith only [h1, sq_nonneg (u 0 + 3 * t / 4), ht.1, ht.2]
      have hr_sq_hi : ‖torusBaseE0 + t • u‖ ^ 2 ≤ 3 := by nlinarith only [hr_hi, hrp]
      nlinarith only [hp_lo, hr_sq_hi, hu1_sq, hr_lo, hrp]
    · push Not at hneg_p
      have h1 : 0 ≤ (u 0 + t) * (2 * u 0 + t) * ‖torusBaseE0 + t • u‖ ^ 2 := by positivity
      by_cases hu1 : u 1 = 0
      · have hu0_sq1 : u 0 ^ 2 = 1 := by rw [hu1] at hu_sq; linarith only [hu_sq]
        have hu0_lo : -1 ≤ u 0 := by nlinarith only [hu0_sq1]
        have hp_pos : 0 < (u 0 + t) * (2 * u 0 + t) := by
          have h1' : (u 0 + t) * (2 * u 0 + t) = 2 + 3 * t * u 0 + t ^ 2 := by nlinarith only [hu0_sq1]
          nlinarith only [h1', hu0_lo, ht.1, ht.2]
        have h1_pos : 0 < (u 0 + t) * (2 * u 0 + t) * ‖torusBaseE0 + t • u‖ ^ 2 := by positivity
        have h2 : 0 ≤ u 1 ^ 2 * (‖torusBaseE0 + t • u‖ + 1) := by positivity
        linarith only [h1_pos, h2]
      · have h2_pos : 0 < u 1 ^ 2 * (‖torusBaseE0 + t • u‖ + 1) :=
          mul_pos (sq_pos_of_ne_zero hu1) (by linarith only [hrp])
        linarith only [h1, h2_pos]
  have hstrict : StrictMonoOn h (Set.Icc (0 : ℝ) (9 / 20)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Icc] at ht; exact hpos t ht)
  exact hstrict.monotoneOn ⟨ht1.le, ht12.trans ht2⟩ ⟨ht1.le.trans ht12, ht2⟩ ht12

lemma torusPolar_punctured_of_ray_strict {u : Euc2} (hu : ‖u‖ = 1) {t₁ t₂ : ℝ}
    (ht1 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ ≤ 9 / 20) :
    let g : Euc2 → ℝ := fun z => (‖z‖ - 1) ^ 2 + (2 - 2 * z 0 / ‖z‖)
    g (torusBaseE0 + t₁ • u) < g (torusBaseE0 + t₂ • u) := by
  intro g
  by_contra hle
  push Not at hle
  have hge := torusPolar_punctured_of_ray hu ht1 ht12.le ht2
  have hEq : g (torusBaseE0 + t₁ • u) = g (torusBaseE0 + t₂ • u) := le_antisymm hge hle
  -- Constant on `[t₁, t₂]`, so derivative vanishes at midpoint `t_m = (t₁ + t₂)/2`, contradicting `hderiv > 0`!
  let h : ℝ → ℝ := fun t => g (torusBaseE0 + t • u)
  let t_m : ℝ := (t₁ + t₂) / 2
  have hconst_tm : h =ᶠ[𝓝 t_m] fun _ => h t₁ := by
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (a := t₁) (b := t₂) (by dsimp only [t_m]; linarith only [ht12])
        (by dsimp only [t_m]; linarith only [ht12])) fun t ht => ?_
    have h1 := torusPolar_punctured_of_ray hu ht1 ht.1.le (ht.2.le.trans ht2)
    have h2 := torusPolar_punctured_of_ray hu (ht1.trans ht.1) ht.2.le ht2
    have h2' : h t ≤ h t₁ := by change g _ ≤ g _; rw [hEq]; exact h2
    exact le_antisymm h2' h1
  have hderiv0 : deriv h t_m = 0 := by rw [hconst_tm.deriv_eq, deriv_const t_m (h t₁)]
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu]; norm_num
  have htm_pos : 0 < t_m := by dsimp only [t_m]; linarith only [ht1, ht12]
  have htm_le : t_m ≤ 9 / 20 := by dsimp only [t_m]; linarith only [ht12, ht2]
  have hr_sq : ∀ t : ℝ, ‖torusBaseE0 + t • u‖ ^ 2 = 1 + 2 * t * u 0 + t ^ 2 := fun t => by
    rw [euc2_norm_sq_expand]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    nlinarith only [hu_sq]
  have hr_lo : 11 / 20 ≤ ‖torusBaseE0 + t_m • u‖ := by
    have htri : ‖torusBaseE0‖ - ‖t_m • u‖ ≤ ‖torusBaseE0 + t_m • u‖ := by
      have := norm_sub_norm_le torusBaseE0 (-(t_m • u))
      simpa [norm_neg, sub_neg_eq_add] using this
    have he0 : ‖torusBaseE0‖ = 1 := by
      have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
      nlinarith only [h1, norm_nonneg torusBaseE0]
    rw [he0, norm_smul, Real.norm_eq_abs, abs_of_pos htm_pos, hu, mul_one] at htri
    linarith only [htri, htm_le]
  have hr_hi : ‖torusBaseE0 + t_m • u‖ ≤ 29 / 20 := by
    have htri : ‖torusBaseE0 + t_m • u‖ ≤ ‖torusBaseE0‖ + ‖t_m • u‖ := norm_add_le _ _
    have he0 : ‖torusBaseE0‖ = 1 := by
      have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
      nlinarith only [h1, norm_nonneg torusBaseE0]
    rw [he0, norm_smul, Real.norm_eq_abs, abs_of_pos htm_pos, hu, mul_one] at htri
    linarith only [htri, htm_le]
  have hrp : 0 < ‖torusBaseE0 + t_m • u‖ := by linarith only [hr_lo]
  have hrad_pos : 0 < 1 + 2 * t_m * u 0 + t_m ^ 2 := by rw [← hr_sq t_m]; positivity
  let r : ℝ → ℝ := fun s => Real.sqrt (1 + 2 * s * u 0 + s ^ 2)
  have hr_val : r t_m = ‖torusBaseE0 + t_m • u‖ := by
    dsimp only [r]; rw [← hr_sq t_m, Real.sqrt_sq (norm_nonneg _)]
  have hr_d : HasDerivAt r ((u 0 + t_m) / r t_m) t_m := by
    have hp : HasDerivAt (fun s => 1 + 2 * s * u 0 + s ^ 2) (2 * u 0 + 2 * t_m) t_m := by
      have h1 : HasDerivAt (fun s => 1 + 2 * s * u 0 + s ^ 2)
          ((0 : ℝ) + 2 * (1 : ℝ) * u 0 + (2 : ℕ) * t_m ^ (2 - 1) * (1 : ℝ)) t_m :=
        ((hasDerivAt_const t_m (1 : ℝ)).add (((hasDerivAt_id t_m).const_mul (2 : ℝ)).mul_const (u 0))).add
          ((hasDerivAt_id t_m).pow 2)
      exact h1.congr_deriv (by norm_num)
    exact (hp.sqrt hrad_pos.ne').congr_deriv (by dsimp only [r]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne'])
  have h_eq : h = fun s => (r s - 1) ^ 2 + (2 - 2 * (1 + s * u 0) / r s) := by
    funext s; dsimp only [h, g, r]
    rw [← hr_sq s, Real.sqrt_sq (norm_nonneg _)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero]
  have hnum_d : HasDerivAt (fun s => 2 * (1 + s * u 0)) (2 * u 0) t_m :=
    (((hasDerivAt_const t_m (1 : ℝ)).add ((hasDerivAt_id t_m).mul_const (u 0))).const_mul (2 : ℝ)).congr_deriv (by ring)
  have h1 := ((hr_d.sub_const (1 : ℝ)).pow 2).add
    ((hasDerivAt_const t_m (2 : ℝ)).sub (hnum_d.div hr_d (by rw [hr_val]; exact hrp.ne')))
  have hhd : HasDerivAt h
      (2 * t_m / (‖torusBaseE0 + t_m • u‖ ^ 3 * (‖torusBaseE0 + t_m • u‖ + 1)) *
        ((u 0 + t_m) * (2 * u 0 + t_m) * ‖torusBaseE0 + t_m • u‖ ^ 2 +
          u 1 ^ 2 * (‖torusBaseE0 + t_m • u‖ + 1))) t_m := by
    rw [h_eq]; refine h1.congr_deriv ?_
    rw [hr_val]; norm_num
    field_simp [hrp.ne', (show ‖torusBaseE0 + t_m • u‖ + 1 ≠ 0 by linarith only [hrp])]
    have hfact : (‖torusBaseE0 + t_m • u‖ ^ 2 * (‖torusBaseE0 + t_m • u‖ - 1) * (u 0 + t_m) +
        -(‖torusBaseE0 + t_m • u‖ ^ 2 * u 0 - (u 0 + t_m) * (1 + u 0 * t_m))) *
        (‖torusBaseE0 + t_m • u‖ + 1) =
        (‖torusBaseE0 + t_m • u‖ ^ 2 - 1) * (u 0 + t_m) * ‖torusBaseE0 + t_m • u‖ ^ 2 +
        ((u 0 + t_m) * (1 + u 0 * t_m) - u 0 * ‖torusBaseE0 + t_m • u‖ ^ 2) *
          (‖torusBaseE0 + t_m • u‖ + 1) := by ring
    have hu1 : u 1 ^ 2 = 1 - u 0 ^ 2 := by linarith only [hu_sq]
    have hEq_goal : (‖torusBaseE0 + t_m • u‖ ^ 2 * (‖torusBaseE0 + t_m • u‖ - 1) * (u 0 + t_m) +
        -(‖torusBaseE0 + t_m • u‖ ^ 2 * u 0 - (u 0 + t_m) * (1 + u 0 * t_m))) *
        (‖torusBaseE0 + t_m • u‖ + 1) =
        t_m * (‖torusBaseE0 + t_m • u‖ ^ 2 * (u 0 + t_m) * (2 * u 0 + t_m) +
          (‖torusBaseE0 + t_m • u‖ + 1) * u 1 ^ 2) := by
      rw [hfact, hr_sq t_m, hu1]; ring
    linarith only [hEq_goal]
  have hd_pos : 0 < deriv h t_m := by
    rw [hhd.deriv]
    refine mul_pos (div_pos (by linarith only [htm_pos]) (by positivity)) ?_
    by_cases hneg_p : (u 0 + t_m) * (2 * u 0 + t_m) < 0
    · have hu0_lo : -t_m < u 0 := by nlinarith only [hneg_p, htm_pos]
      have hu0_hi : u 0 < 0 := by nlinarith only [hneg_p, htm_pos]
      have hu0_sq : u 0 ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith only [hu0_lo, hu0_hi, htm_le]
      have hu1_sq : 319 / 400 ≤ u 1 ^ 2 := by linarith only [hu_sq, hu0_sq]
      have hp_lo : -(1 / 20 : ℝ) ≤ (u 0 + t_m) * (2 * u 0 + t_m) := by
        have h1' : (u 0 + t_m) * (2 * u 0 + t_m) = 2 * (u 0 + 3 * t_m / 4) ^ 2 - t_m ^ 2 / 8 := by ring
        nlinarith only [h1', sq_nonneg (u 0 + 3 * t_m / 4), htm_pos, htm_le]
      have hr_sq_hi : ‖torusBaseE0 + t_m • u‖ ^ 2 ≤ 3 := by nlinarith only [hr_hi, hrp]
      nlinarith only [hp_lo, hr_sq_hi, hu1_sq, hr_lo, hrp]
    · push Not at hneg_p
      have h1' : 0 ≤ (u 0 + t_m) * (2 * u 0 + t_m) * ‖torusBaseE0 + t_m • u‖ ^ 2 := by positivity
      by_cases hu1 : u 1 = 0
      · have hu0_sq1 : u 0 ^ 2 = 1 := by rw [hu1] at hu_sq; linarith only [hu_sq]
        have hu0_lo : -1 ≤ u 0 := by nlinarith only [hu0_sq1]
        have hp_pos : 0 < (u 0 + t_m) * (2 * u 0 + t_m) := by
          have h1'' : (u 0 + t_m) * (2 * u 0 + t_m) = 2 + 3 * t_m * u 0 + t_m ^ 2 := by nlinarith only [hu0_sq1]
          nlinarith only [h1'', hu0_lo, htm_pos, htm_le]
        have h1_pos : 0 < (u 0 + t_m) * (2 * u 0 + t_m) * ‖torusBaseE0 + t_m • u‖ ^ 2 := by positivity
        have h2' : 0 ≤ u 1 ^ 2 * (‖torusBaseE0 + t_m • u‖ + 1) := by positivity
        linarith only [h1_pos, h2']
      · have h2_pos : 0 < u 1 ^ 2 * (‖torusBaseE0 + t_m • u‖ + 1) :=
          mul_pos (sq_pos_of_ne_zero hu1) (by linarith only [hrp])
        linarith only [h1', h2_pos]
  linarith only [hderiv0, hd_pos]

private lemma real_cos_eq_one_iff_exists_int {x : ℝ} (hx : Real.cos x = 1) :
    ∃ k : ℤ, x = (k : ℝ) * (2 * Real.pi) := by
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  let r : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hr_ge : 0 ≤ r := by
    have hfl : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
    have hmul := (le_div_iff₀ h2pi).mp hfl
    dsimp only [r]; linarith only [hmul]
  have hr_lt : r < 2 * Real.pi := by
    have hlt : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2pi).mp hlt
    dsimp only [r]; linarith only [hmul]
  have hcos_shift : ∀ n : ℤ, Real.cos (x - (n : ℝ) * (2 * Real.pi)) = Real.cos x := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [Int.cast_natCast] at ih
      push_cast
      rw [show x - ((m : ℝ) + 1) * (2 * Real.pi) = (x - (m : ℝ) * (2 * Real.pi)) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi, ih]
    | pred m ih =>
      rw [Int.cast_neg, Int.cast_natCast] at ih
      push_cast
      rw [show x - (-(m : ℝ) - 1) * (2 * Real.pi) = (x - (-(m : ℝ)) * (2 * Real.pi)) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, ih]
  have hcos_r : Real.cos r = 1 := (hcos_shift k).trans hx
  have hr0 : r = 0 := by
    by_contra hne
    have hr_pos : 0 < r := lt_of_le_of_ne hr_ge (Ne.symm hne)
    have hlt1 : Real.cos r < 1 := by
      rcases le_or_gt r Real.pi with hle | hgt
      · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hr_pos.le, hle⟩ hr_pos
        simpa only [Real.cos_zero] using this
      · have hsub : 2 * Real.pi - r ∈ Set.Icc 0 Real.pi := ⟨by linarith only [hr_lt], by linarith only [hgt]⟩
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub (by linarith only [hr_lt])
        rw [Real.cos_two_pi_sub, Real.cos_zero] at this; exact this
    linarith only [hcos_r, hlt1]
  exact ⟨k, by dsimp only [r] at hr0; linarith only [hr0]⟩

/-- Smoothness, explicit left-inverse, and bijective `fderiv` of `torusPolar4D` on
`U_pol := {1/2 < ‖z‖ < 3/2, ‖v‖ < 3/2}`. -/
lemma torusPolar4D_diffeo_data :
    let U_pol : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
    let torusPolarInv4D : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((1 + chordInv (torusThickInvPhi w)) • torusThickInvTheta w, torusThickInvV w)
    IsOpen U_pol ∧
    ContDiffOn ℝ ∞ torusPolar4D U_pol ∧
    (∀ z ∈ U_pol, torusPolarInv4D (torusPolar4D z) = z) ∧
    (∀ z ∈ U_pol, Function.Bijective (fderiv ℝ torusPolar4D z)) := by
  intro U_pol torusPolarInv4D
  have hUpol_open : IsOpen U_pol :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hUpol_cd : ContDiffOn ℝ ∞ torusPolar4D U_pol := by
    intro z hz
    have hy0 : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hz.1])
    have hn_at : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm ℝ hy0).comp z euc4FstCLM.contDiff.contDiffAt
    have hθ_at : ContDiffAt ℝ ∞ (fun w : Euc4 => (‖(euc4ToEuc2Prod w).1‖⁻¹) • (euc4ToEuc2Prod w).1) z :=
      (hn_at.inv (by linarith only [hz.1])).smul euc4FstCLM.contDiff.contDiffAt
    have hφ_at : ContDiffAt ℝ ∞ (fun w : Euc4 => chordS1 (‖(euc4ToEuc2Prod w).1‖ - 1)) z :=
      (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith only [hz.1], by linarith only [hz.2.1]⟩)).comp
        z (hn_at.sub contDiffAt_const)
    have hv0_at : ContDiffAt ℝ ∞ (fun w : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 0) z :=
      contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt)
    have hv1_at : ContDiffAt ℝ ∞ (fun w : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod w).2 1) z :=
      contDiffAt_const.add (contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ ((hv0_at.smul hθ_at).prodMk (hv1_at.smul hφ_at))).contDiffWithinAt
  have hpol_leftInv : ∀ z ∈ U_pol, torusPolarInv4D (torusPolar4D z) = z := fun z hz => by
    have hy_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1]
    have hθ1 : ‖(‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hφ1 : ‖chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1)‖ = 1 :=
      norm_chordS1 (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2.1]⟩)
    have hv0 : |(euc4ToEuc2Prod z).2 0| < 2 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)
      rw [Real.norm_eq_abs] at h; linarith only [h, hz.2.2]
    have hv1 : |(euc4ToEuc2Prod z).2 1| < 2 := by
      have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
      rw [Real.norm_eq_abs] at h; linarith only [h, hz.2.2]
    have hp0 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by linarith only [(abs_lt.mp hv0).1]
    have hp1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith only [(abs_lt.mp hv1).1]
    have hinv_t : torusThickInvTheta (torusPolar4D z) = (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
      unfold torusPolar4D torusThickMap torusThickInvTheta
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp0, hθ1, mul_one,
        smul_smul, inv_mul_cancel₀ hp0.ne', one_smul]
    have hinv_p : torusThickInvPhi (torusPolar4D z) = chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1) := by
      unfold torusPolar4D torusThickMap torusThickInvPhi
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ1, mul_one,
        smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
    have hinv_v : torusThickInvV (torusPolar4D z) = (euc4ToEuc2Prod z).2 := by
      unfold torusPolar4D torusThickMap torusThickInvV
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp0, abs_of_pos hp1,
        hθ1, hφ1, mul_one]
      ext i; fin_cases i <;> simp <;> ring
    dsimp only [torusPolarInv4D]
    rw [hinv_t, hinv_p, hinv_v, chordInv_chordS1 (abs_lt.mpr ⟨by linarith only [hz.1], by linarith only [hz.2.1]⟩),
      add_sub_cancel, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hpol_bij : ∀ z ∈ U_pol, Function.Bijective (fderiv ℝ torusPolar4D z) := fun z hz => by
    have hdom : torusPolar4D z ∈ torusThickOpenDom := by
      have hy_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith only [hz.1]
      have hθ1 : ‖(‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hφ1 : ‖chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1)‖ = 1 :=
        norm_chordS1 (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2.1]⟩)
      have hv0 : |(euc4ToEuc2Prod z).2 0| < 3 / 2 := by
        have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; exact lt_of_le_of_lt h hz.2.2
      have hv1 : |(euc4ToEuc2Prod z).2 1| < 3 / 2 := by
        have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
        rw [Real.norm_eq_abs] at h; exact lt_of_le_of_lt h hz.2.2
      unfold torusPolar4D torusThickMap torusThickOpenDom
      simp only [mem_setOf_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ1, hφ1, mul_one]
      rw [abs_of_pos (by linarith only [(abs_lt.mp hv0).1]), abs_of_pos (by linarith only [(abs_lt.mp hv1).1])]
      exact ⟨by linarith only [(abs_lt.mp hv0).1], by linarith only [(abs_lt.mp hv0).2],
        by linarith only [(abs_lt.mp hv1).1], by linarith only [(abs_lt.mp hv1).2]⟩
    have hphi_gt : -1 < torusThickInvPhi (torusPolar4D z) 0 := by
      have hv1 : |(euc4ToEuc2Prod z).2 1| < 3 / 2 := by
        have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)
        rw [Real.norm_eq_abs] at h; exact lt_of_le_of_lt h hz.2.2
      have hp1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith only [(abs_lt.mp hv1).1]
      have hφ1 : ‖chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1)‖ = 1 :=
        norm_chordS1 (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2.1]⟩)
      have hinv_p : torusThickInvPhi (torusPolar4D z) = chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1) := by
        unfold torusPolar4D torusThickMap torusThickInvPhi
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hp1, hφ1, mul_one,
          smul_smul, inv_mul_cancel₀ hp1.ne', one_smul]
      rw [hinv_p]; simp only [chordS1, Matrix.cons_val_zero]
      have hsq : (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 < 1 / 4 := by nlinarith only [hz.1, hz.2.1]
      linarith only [hsq]
    have hinv_cd_at : ContDiffAt ℝ ∞ torusPolarInv4D (torusPolar4D z) := by
      have ht : ContDiffAt ℝ ∞ torusThickInvTheta (torusPolar4D z) :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hp : ContDiffAt ℝ ∞ torusThickInvPhi (torusPolar4D z) :=
        (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn contDiffOn_torusThickInv)).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hv : ContDiffAt ℝ ∞ torusThickInvV (torusPolar4D z) :=
        (contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn contDiffOn_torusThickInv)).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hopen0 : IsOpen {θ : Euc2 | -1 < θ 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hci := (contDiffOn_chordInv.contDiffAt (hopen0.mem_nhds hphi_gt)).comp _ hp
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (((contDiffAt_const.add hci).smul ht).prodMk hv)
    have hcomp_ev : (torusPolarInv4D ∘ torusPolar4D) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hUpol_open.mem_nhds hz) hpol_leftInv
    have hfd : (fderiv ℝ torusPolarInv4D (torusPolar4D z)).comp (fderiv ℝ torusPolar4D z) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hinv_cd_at.differentiableAt (by simp))
        ((hUpol_cd.contDiffAt (hUpol_open.mem_nhds hz)).differentiableAt (by simp)),
        hcomp_ev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ torusPolar4D z) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
      calc a = fderiv ℝ torusPolarInv4D (torusPolar4D z) (fderiv ℝ torusPolar4D z a) := by simpa using ha.symm
        _ = fderiv ℝ torusPolarInv4D (torusPolar4D z) (fderiv ℝ torusPolar4D z b) := by rw [hab]
        _ = b := by simpa using hb
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨hUpol_open, hUpol_cd, hpol_leftInv, hpol_bij⟩

private lemma exists_torus_wfix_lift_4d :
    let w_fix : ℝ → Euc2 := fun ψ => chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]) - torusBaseE0
    let σ_wfix : ℝ → Euc2 := fun ψ => (‖w_fix ψ‖⁻¹) • w_fix ψ
    ContDiff ℝ ∞ w_fix ∧
    (∀ ψ : ℝ, 1 / 5 < ‖w_fix ψ‖ ∧ ‖w_fix ψ‖ < 3 / 10) ∧
    (∀ ψ : ℝ, ‖σ_wfix ψ‖ = 1) ∧
    ∃ α_w : ℝ → ℝ, ContDiff ℝ ∞ α_w ∧
      (∀ ψ : ℝ, deriv α_w ψ < 0) ∧
      (∀ ψ : ℝ, Real.cos (α_w ψ) = σ_wfix ψ 0 ∧ Real.sin (α_w ψ) = σ_wfix ψ 1) ∧
      (∀ ψ : ℝ, α_w (ψ + 2 * Real.pi) = α_w ψ - 2 * Real.pi) := by
  intro w_fix σ_wfix
  have hunit_norm : ∀ t : ℝ, ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)‖ = 1 := fun t => by
    have h1 : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.cos_sq_add_sin_sq t
    nlinarith only [h1, norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)]
  have hwfix_norm_bounds : ∀ ψ : ℝ, 1 / 5 < ‖w_fix ψ‖ ∧ ‖w_fix ψ‖ < 3 / 10 := fun ψ => by
    apply norm_chordToZ_sub_e0_bounds
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hunit_norm ψ, mul_one]
  have hwfix_cd : ContDiff ℝ ∞ w_fix := by
    unfold w_fix chordToZ
    have hq0 : ContDiff ℝ ∞ (fun ψ : ℝ => (1 / 4 : ℝ) * Real.cos ψ) := contDiff_const.mul Real.contDiff_cos
    have hq1 : ContDiff ℝ ∞ (fun ψ : ℝ => (1 / 4 : ℝ) * Real.sin ψ) := contDiff_const.mul Real.contDiff_sin
    have hcs : ContDiff ℝ ∞ (fun ψ : ℝ => chordS1 ((1 / 4 : ℝ) * Real.cos ψ)) :=
      contDiff_iff_contDiffAt.mpr fun ψ =>
        (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds (by
          have h := Real.abs_cos_le_one ψ
          exact ⟨by linarith only [(abs_le.mp h).1], by linarith only [(abs_le.mp h).2]⟩))).comp ψ hq0.contDiffAt
    exact ((contDiff_const.add hq1).smul hcs).sub contDiff_const
  have hσwfix_cd : ContDiff ℝ ∞ σ_wfix := by
    unfold σ_wfix
    have hnorm_cd : ContDiff ℝ ∞ (fun ψ => ‖w_fix ψ‖) :=
      contDiff_iff_contDiffAt.mpr fun ψ =>
        (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith only [(hwfix_norm_bounds ψ).1]))).comp ψ hwfix_cd.contDiffAt
    exact (hnorm_cd.inv fun ψ => by linarith only [(hwfix_norm_bounds ψ).1]).smul hwfix_cd
  have hσwfix_per : ∀ ψ : ℝ, σ_wfix (ψ + 2 * Real.pi) = σ_wfix ψ := fun ψ => by
    have h1 : w_fix (ψ + 2 * Real.pi) = w_fix ψ := by
      dsimp only [w_fix]; simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
    dsimp only [σ_wfix]; rw [h1]
  have hσwfix_unit : ∀ ψ : ℝ, ‖σ_wfix ψ‖ = 1 := fun ψ => by
    dsimp only [σ_wfix]
    have hp : 0 < ‖w_fix ψ‖ := by linarith only [(hwfix_norm_bounds ψ).1]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  have hwfix_cross : ∀ ψ : ℝ,
      w_fix ψ 0 * deriv (fun s => w_fix s 1) ψ - w_fix ψ 1 * deriv (fun s => w_fix s 0) ψ < 0 := fun ψ => by
    let c := Real.cos ψ; let s := Real.sin ψ
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
    have hc_le : |c| ≤ 1 := Real.abs_cos_le_one ψ
    have hs_le : |s| ≤ 1 := Real.abs_sin_le_one ψ
    let q0 := c / 4; let q1 := s / 4
    have hrad_pos : 0 < 1 - q0 ^ 2 / 4 := by
      have : c ^ 2 ≤ 1 := by nlinarith only [hcs, sq_nonneg s]
      dsimp only [q0]; linarith only [this]
    let R := Real.sqrt (1 - q0 ^ 2 / 4)
    have hR_sq : R ^ 2 = 1 - q0 ^ 2 / 4 := Real.sq_sqrt hrad_pos.le
    have hR_lo : 7 / 8 < R := by
      have hcsq : c ^ 2 ≤ 1 := by nlinarith only [hcs, sq_nonneg s]
      have hq0sq : q0 ^ 2 ≤ 1 / 16 := by dsimp only [q0]; linarith only [hcsq]
      nlinarith only [hR_sq, Real.sqrt_nonneg (1 - q0 ^ 2 / 4), hq0sq]
    have hw0_fn : (fun t => w_fix t 0) = fun t => (1 + Real.sin t / 4) * (1 - (Real.cos t / 4) ^ 2 / 2) - 1 := by
      funext t; simp only [w_fix, chordToZ, chordS1, torusBaseE0, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hw1_fn : (fun t => w_fix t 1) = fun t => (1 + Real.sin t / 4) * (Real.cos t / 4) * Real.sqrt (1 - (Real.cos t / 4) ^ 2 / 4) := by
      funext t; simp only [w_fix, chordToZ, chordS1, torusBaseE0, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]; ring
    have hd0 : HasDerivAt (fun t => w_fix t 0)
        (q0 * (1 - q0 ^ 2 / 2) + (1 + q1) * (q0 * q1)) ψ := by
      rw [hw0_fn]
      have h1 : HasDerivAt (fun t => (1 + Real.sin t / 4) * (1 - (Real.cos t / 4) ^ 2 / 2) - 1)
          ((0 + Real.cos ψ / 4) * (1 - (Real.cos ψ / 4) ^ 2 / 2) +
            (1 + Real.sin ψ / 4) * (0 - ((2 : ℕ) * (Real.cos ψ / 4) ^ (2 - 1) * (-Real.sin ψ / 4)) / 2)) ψ :=
        (((hasDerivAt_const ψ (1 : ℝ)).add ((Real.hasDerivAt_sin ψ).div_const 4)).mul
          ((hasDerivAt_const ψ (1 : ℝ)).sub ((((Real.hasDerivAt_cos ψ).div_const 4).pow 2).div_const 2))).sub_const 1
      exact h1.congr_deriv (by dsimp only [q0, q1, c, s]; norm_num; ring)
    have hd1 : HasDerivAt (fun t => w_fix t 1)
        ((q0 ^ 2 - (1 + q1) * q1) * R + (1 + q1) * q0 ^ 2 * q1 / (4 * R)) ψ := by
      rw [hw1_fn]
      have ha : HasDerivAt (fun t => (1 + Real.sin t / 4) * (Real.cos t / 4))
          ((0 + Real.cos ψ / 4) * (Real.cos ψ / 4) + (1 + Real.sin ψ / 4) * (-Real.sin ψ / 4)) ψ :=
        ((hasDerivAt_const ψ (1 : ℝ)).add ((Real.hasDerivAt_sin ψ).div_const 4)).mul
          ((Real.hasDerivAt_cos ψ).div_const 4)
      have hb_in : HasDerivAt (fun t => 1 - (Real.cos t / 4) ^ 2 / 4) (q0 * q1 / 2) ψ := by
        have h1 : HasDerivAt (fun t => 1 - (Real.cos t / 4) ^ 2 / 4)
            (0 - ((2 : ℕ) * (Real.cos ψ / 4) ^ (2 - 1) * (-Real.sin ψ / 4)) / 4) ψ :=
          (hasDerivAt_const ψ (1 : ℝ)).sub ((((Real.hasDerivAt_cos ψ).div_const 4).pow 2).div_const 4)
        exact h1.congr_deriv (by dsimp only [q0, q1, c, s]; norm_num; ring)
      have hb := hb_in.sqrt hrad_pos.ne'
      exact (ha.mul hb).congr_deriv (by dsimp only [R, q0, q1, c, s]; field_simp [(Real.sqrt_pos.mpr hrad_pos).ne']; ring)
    rw [hd0.deriv, hd1.deriv]
    have hw0_val : w_fix ψ 0 = q1 - (1 + q1) * q0 ^ 2 / 2 := by
      have := congrFun hw0_fn ψ; dsimp only [q0, q1, c, s] at this ⊢; linarith only [this]
    have hw1_val : w_fix ψ 1 = (1 + q1) * q0 * R := by
      have := congrFun hw1_fn ψ; dsimp only [R, q0, q1, c, s] at this ⊢; exact this
    rw [hw0_val, hw1_val]
    have h4R_pos : 0 < 4 * R := by linarith only [hR_lo]
    have hmul_neg : (4 * R) * ((q1 - (1 + q1) * q0 ^ 2 / 2) *
        ((q0 ^ 2 - (1 + q1) * q1) * R + (1 + q1) * q0 ^ 2 * q1 / (4 * R)) -
        (1 + q1) * q0 * R * (q0 * (1 - q0 ^ 2 / 2) + (1 + q1) * (q0 * q1))) < 0 := by
      have hclear : (4 * R) * ((q1 - (1 + q1) * q0 ^ 2 / 2) *
          ((q0 ^ 2 - (1 + q1) * q1) * R + (1 + q1) * q0 ^ 2 * q1 / (4 * R)) -
          (1 + q1) * q0 * R * (q0 * (1 - q0 ^ 2 / 2) + (1 + q1) * (q0 * q1))) =
          4 * R ^ 2 * ((q1 - (1 + q1) * q0 ^ 2 / 2) * (q0 ^ 2 - (1 + q1) * q1) -
            (1 + q1) * q0 ^ 2 * (1 - q0 ^ 2 / 2 + (1 + q1) * q1)) +
          (q1 - (1 + q1) * q0 ^ 2 / 2) * ((1 + q1) * q0 ^ 2 * q1) := by
        field_simp [h4R_pos.ne']; ring
      rw [hclear, hR_sq]
      have hq_sq : q0 ^ 2 + q1 ^ 2 = 1 / 16 := by dsimp only [q0, q1, c, s]; nlinarith only [hcs]
      have hq0_sq : q0 ^ 2 ≤ 1 / 16 := by nlinarith only [hq_sq, sq_nonneg q1]
      have hq1_lo : -(1 / 4 : ℝ) ≤ q1 := by dsimp only [q1, s]; linarith only [(abs_le.mp hs_le).1]
      have hq1_hi : q1 ≤ 1 / 4 := by dsimp only [q1, s]; linarith only [(abs_le.mp hs_le).2]
      have hdecomp : 4 * (1 - q0 ^ 2 / 4) * ((q1 - (1 + q1) * q0 ^ 2 / 2) * (q0 ^ 2 - (1 + q1) * q1) -
            (1 + q1) * q0 ^ 2 * (1 - q0 ^ 2 / 2 + (1 + q1) * q1)) +
          (q1 - (1 + q1) * q0 ^ 2 / 2) * ((1 + q1) * q0 ^ 2 * q1) =
          -((4 - q0 ^ 2) * (1 + q1) * (q0 ^ 2 + q1 ^ 2)) +
          (4 - q0 ^ 2) * q0 ^ 2 * q1 * (1 - (1 + q1) ^ 2 / 2) +
          (1 + q1) * q0 ^ 2 * q1 ^ 2 -
          (1 + q1) ^ 2 * q0 ^ 4 * q1 / 2 := by ring
      rw [hdecomp, hq_sq]
      have h1p : 3 / 4 ≤ 1 + q1 ∧ 1 + q1 ≤ 5 / 4 := ⟨by linarith only [hq1_lo], by linarith only [hq1_hi]⟩
      have h4m : 63 / 16 ≤ 4 - q0 ^ 2 ∧ 4 - q0 ^ 2 ≤ 4 := ⟨by linarith only [hq0_sq], by linarith only [sq_nonneg q0]⟩
      have ht1 : -((4 - q0 ^ 2) * (1 + q1) * (1 / 16 : ℝ)) ≤ -(189 / 1024 : ℝ) := by
        nlinarith only [h1p.1, h4m.1]
      have hfac2_abs : |1 - (1 + q1) ^ 2 / 2| ≤ 1 := by
        rw [abs_le]
        have hsq1 : (1 + q1) ^ 2 ≤ 25 / 16 := by nlinarith only [h1p.1, h1p.2]
        exact ⟨by linarith only [hsq1], by nlinarith only [sq_nonneg (1 + q1)]⟩
      have ht2 : (4 - q0 ^ 2) * q0 ^ 2 * q1 * (1 - (1 + q1) ^ 2 / 2) ≤ 1 / 16 := by
        have hq1_abs : |q1| ≤ 1 / 4 := abs_le.mpr ⟨hq1_lo, hq1_hi⟩
        have hmul1 : |q1 * (1 - (1 + q1) ^ 2 / 2)| ≤ 1 / 4 := by
          rw [abs_mul]; nlinarith only [hq1_abs, hfac2_abs, abs_nonneg q1, abs_nonneg (1 - (1 + q1) ^ 2 / 2)]
        have hmul2 : |(4 - q0 ^ 2) * q0 ^ 2| ≤ 1 / 4 := by
          rw [abs_of_nonneg (by nlinarith only [h4m.1, sq_nonneg q0])]
          nlinarith only [h4m.2, hq0_sq, sq_nonneg q0]
        have hprod : |(4 - q0 ^ 2) * q0 ^ 2 * (q1 * (1 - (1 + q1) ^ 2 / 2))| ≤ 1 / 16 := by
          rw [abs_mul]; nlinarith only [hmul1, hmul2, abs_nonneg ((4 - q0 ^ 2) * q0 ^ 2),
            abs_nonneg (q1 * (1 - (1 + q1) ^ 2 / 2))]
        have hle := (abs_le.mp hprod).2
        linarith only [hle]
      have ht3 : (1 + q1) * q0 ^ 2 * q1 ^ 2 ≤ 1 / 128 := by
        have hq1sq : q1 ^ 2 ≤ 1 / 16 := by nlinarith only [hq_sq, sq_nonneg q0]
        have h1 : q0 ^ 2 * q1 ^ 2 ≤ 1 / 256 := by nlinarith only [hq0_sq, hq1sq, sq_nonneg q0, sq_nonneg q1]
        have hnn : 0 ≤ q0 ^ 2 * q1 ^ 2 := by positivity
        nlinarith only [h1p.2, h1, hnn]
      have ht4 : -((1 + q1) ^ 2 * q0 ^ 4 * q1 / 2) ≤ 1 / 128 := by
        have hsq1 : (1 + q1) ^ 2 ≤ 25 / 16 := by nlinarith only [h1p.1, h1p.2]
        have hq04 : q0 ^ 4 ≤ 1 / 256 := by nlinarith only [hq0_sq, sq_nonneg q0]
        have h1 : (1 + q1) ^ 2 * q0 ^ 4 ≤ 25 / 4096 := by nlinarith only [hsq1, hq04, sq_nonneg q0, sq_nonneg (1 + q1)]
        have hnn : 0 ≤ (1 + q1) ^ 2 * q0 ^ 4 := by positivity
        nlinarith only [h1, hq1_lo, hnn]
      linarith only [ht1, ht2, ht3, ht4]
    nlinarith only [hmul_neg, h4R_pos]
  let ω_w : ℝ → ℝ := fun ψ =>
    (w_fix ψ 0 * deriv (fun s => w_fix s 1) ψ - w_fix ψ 1 * deriv (fun s => w_fix s 0) ψ) / ‖w_fix ψ‖ ^ 2
  have hωw_cd : ContDiff ℝ ∞ ω_w := by
    have hw0_cd : ContDiff ℝ ∞ (fun s => w_fix s 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hwfix_cd
    have hw1_cd : ContDiff ℝ ∞ (fun s => w_fix s 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hwfix_cd
    have hnsq_cd : ContDiff ℝ ∞ (fun s => ‖w_fix s‖ ^ 2) := by
      have hEq : (fun s => ‖w_fix s‖ ^ 2) = fun s => w_fix s 0 ^ 2 + w_fix s 1 ^ 2 :=
        funext fun s => euc2_norm_sq_expand (w_fix s)
      rw [hEq]; exact (hw0_cd.pow 2).add (hw1_cd.pow 2)
    exact ((hw0_cd.mul (contDiffOn_univ.mp (hw1_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp)))).sub
      (hw1_cd.mul (contDiffOn_univ.mp (hw0_cd.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))))).div hnsq_cd fun ψ =>
        (sq_pos_of_pos (by linarith only [(hwfix_norm_bounds ψ).1])).ne'
  have hωw_neg : ∀ ψ : ℝ, ω_w ψ < 0 := fun ψ =>
    div_neg_of_neg_of_pos (hwfix_cross ψ) (sq_pos_of_pos (by linarith only [(hwfix_norm_bounds ψ).1]))
  have hωw_eq : ∀ ψ : ℝ, ω_w ψ =
      σ_wfix ψ 0 * deriv (fun s => σ_wfix s 1) ψ - σ_wfix ψ 1 * deriv (fun s => σ_wfix s 0) ψ := fun ψ => by
    let n : ℝ → ℝ := fun s => ‖w_fix s‖
    have hn_pos : 0 < n ψ := by linarith only [(hwfix_norm_bounds ψ).1]
    have hn_d : DifferentiableAt ℝ n ψ :=
      ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp hn_pos.ne')).comp ψ hwfix_cd.contDiffAt).differentiableAt (by simp)
    have hw0_d : DifferentiableAt ℝ (fun s => w_fix s 0) ψ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hwfix_cd).differentiable (by simp) ψ
    have hw1_d : DifferentiableAt ℝ (fun s => w_fix s 1) ψ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hwfix_cd).differentiable (by simp) ψ
    have h0_eq : (fun s => σ_wfix s 0) = fun s => (n s)⁻¹ * w_fix s 0 := rfl
    have h1_eq : (fun s => σ_wfix s 1) = fun s => (n s)⁻¹ * w_fix s 1 := rfl
    have hd0 : HasDerivAt (fun s => σ_wfix s 0)
        (-(deriv n ψ / n ψ ^ 2) * w_fix ψ 0 + (n ψ)⁻¹ * deriv (fun s => w_fix s 0) ψ) ψ := by
      rw [h0_eq]
      exact ((hn_d.hasDerivAt.inv hn_pos.ne').mul hw0_d.hasDerivAt).congr_deriv (by simp only [Pi.inv_apply]; ring)
    have hd1 : HasDerivAt (fun s => σ_wfix s 1)
        (-(deriv n ψ / n ψ ^ 2) * w_fix ψ 1 + (n ψ)⁻¹ * deriv (fun s => w_fix s 1) ψ) ψ := by
      rw [h1_eq]
      exact ((hn_d.hasDerivAt.inv hn_pos.ne').mul hw1_d.hasDerivAt).congr_deriv (by simp only [Pi.inv_apply]; ring)
    rw [hd0.deriv, hd1.deriv]
    change (w_fix ψ 0 * deriv (fun s => w_fix s 1) ψ - w_fix ψ 1 * deriv (fun s => w_fix s 0) ψ) / n ψ ^ 2 =
      ((n ψ)⁻¹ * w_fix ψ 0) * (-(deriv n ψ / n ψ ^ 2) * w_fix ψ 1 + (n ψ)⁻¹ * deriv (fun s => w_fix s 1) ψ) -
      ((n ψ)⁻¹ * w_fix ψ 1) * (-(deriv n ψ / n ψ ^ 2) * w_fix ψ 0 + (n ψ)⁻¹ * deriv (fun s => w_fix s 0) ψ)
    field_simp [hn_pos.ne']; ring
  let zw0 : ℂ := ⟨σ_wfix 0 0, σ_wfix 0 1⟩
  have hzw0_norm : ‖zw0‖ = 1 := by
    have h1 : ‖zw0‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h0 := euc2_norm_sq_expand (σ_wfix 0); rw [hσwfix_unit 0] at h0
      dsimp only [zw0]; nlinarith only [h0]
    nlinarith only [h1, norm_nonneg zw0]
  let θ_w0 : ℝ := Complex.arg zw0
  let α_w : ℝ → ℝ := fun ψ => θ_w0 + ∫ s in (0 : ℝ)..ψ, ω_w s
  have hαw_deriv : ∀ ψ : ℝ, HasDerivAt α_w (ω_w ψ) ψ := fun ψ => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hωw_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 ψ)
      (hωw_cd.continuous.stronglyMeasurableAtFilter _ _)
      hωw_cd.continuous.continuousAt
    have h2 : HasDerivAt (fun s => θ_w0 + ∫ u in (0 : ℝ)..s, ω_w u) (0 + ω_w ψ) ψ :=
      (hasDerivAt_const ψ θ_w0).add h1
    exact h2.congr_deriv (zero_add _)
  have hαw_cd : ContDiff ℝ ∞ α_w := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun ψ => (hαw_deriv ψ).continuousAt
    | succ k =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun ψ => (hαw_deriv ψ).differentiableAt, by simp, ?_⟩
      rw [show deriv α_w = ω_w from funext fun ψ => (hαw_deriv ψ).deriv]
      exact hωw_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hαw_cs : ∀ ψ : ℝ, Real.cos (α_w ψ) = σ_wfix ψ 0 ∧ Real.sin (α_w ψ) = σ_wfix ψ 1 := by
    have hsq_s : ∀ ψ, σ_wfix ψ 0 ^ 2 + σ_wfix ψ 1 ^ 2 = 1 := fun ψ => by
      have := euc2_norm_sq_expand (σ_wfix ψ); rw [hσwfix_unit ψ] at this; linarith only [this]
    have hs0_cd : ContDiff ℝ ∞ (fun ψ => σ_wfix ψ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hσwfix_cd
    have hs1_cd : ContDiff ℝ ∞ (fun ψ => σ_wfix ψ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hσwfix_cd
    have horth : ∀ ψ, σ_wfix ψ 0 * deriv (fun s => σ_wfix s 0) ψ +
        σ_wfix ψ 1 * deriv (fun s => σ_wfix s 1) ψ = 0 := fun ψ => by
      have h1 : HasDerivAt (fun s => σ_wfix s 0 ^ 2 + σ_wfix s 1 ^ 2)
          (2 * σ_wfix ψ 0 * deriv (fun s => σ_wfix s 0) ψ +
            2 * σ_wfix ψ 1 * deriv (fun s => σ_wfix s 1) ψ) ψ := by
        have ha := ((hs0_cd.differentiable (by simp) ψ).hasDerivAt.pow 2)
        have hb := ((hs1_cd.differentiable (by simp) ψ).hasDerivAt.pow 2)
        exact (ha.add hb).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s => σ_wfix s 0 ^ 2 + σ_wfix s 1 ^ 2) 0 ψ := by
        rw [show (fun s => σ_wfix s 0 ^ 2 + σ_wfix s 1 ^ 2) = fun _ => (1 : ℝ) from funext hsq_s]
        exact hasDerivAt_const ψ (1 : ℝ)
      linarith only [h1.unique h2]
    let hdot : ℝ → ℝ := fun ψ => Real.cos (α_w ψ) * σ_wfix ψ 0 + Real.sin (α_w ψ) * σ_wfix ψ 1
    have hhdot_d : ∀ ψ, HasDerivAt hdot 0 ψ := fun ψ => by
      have h1 : HasDerivAt (fun s => Real.cos (α_w s) * σ_wfix s 0)
          (-(Real.sin (α_w ψ)) * ω_w ψ * σ_wfix ψ 0 + Real.cos (α_w ψ) * deriv (fun s => σ_wfix s 0) ψ) ψ :=
        ((Real.hasDerivAt_cos (α_w ψ)).comp ψ (hαw_deriv ψ)).mul (hs0_cd.differentiable (by simp) ψ).hasDerivAt
      have h2 : HasDerivAt (fun s => Real.sin (α_w s) * σ_wfix s 1)
          (Real.cos (α_w ψ) * ω_w ψ * σ_wfix ψ 1 + Real.sin (α_w ψ) * deriv (fun s => σ_wfix s 1) ψ) ψ :=
        ((Real.hasDerivAt_sin (α_w ψ)).comp ψ (hαw_deriv ψ)).mul (hs1_cd.differentiable (by simp) ψ).hasDerivAt
      have hA := horth ψ; have hB := hsq_s ψ; have hC := hωw_eq ψ
      have hd0 : deriv (fun s => σ_wfix s 0) ψ = -(ω_w ψ * σ_wfix ψ 1) := by
        have hI : deriv (fun s => σ_wfix s 0) ψ =
            deriv (fun s => σ_wfix s 0) ψ * (σ_wfix ψ 0 ^ 2 + σ_wfix ψ 1 ^ 2) -
            σ_wfix ψ 0 * (σ_wfix ψ 0 * deriv (fun s => σ_wfix s 0) ψ + σ_wfix ψ 1 * deriv (fun s => σ_wfix s 1) ψ) := by
          rw [hA, hB]; ring
        rw [hI, hC]; ring
      have hd1 : deriv (fun s => σ_wfix s 1) ψ = ω_w ψ * σ_wfix ψ 0 := by
        have hI : deriv (fun s => σ_wfix s 1) ψ =
            deriv (fun s => σ_wfix s 1) ψ * (σ_wfix ψ 0 ^ 2 + σ_wfix ψ 1 ^ 2) -
            σ_wfix ψ 1 * (σ_wfix ψ 0 * deriv (fun s => σ_wfix s 0) ψ + σ_wfix ψ 1 * deriv (fun s => σ_wfix s 1) ψ) := by
          rw [hA, hB]; ring
        rw [hI, hC]; ring
      exact (h1.add h2).congr_deriv (by rw [hd0, hd1]; ring)
    have hh0 : hdot 0 = 1 := by
      have hne : zw0 ≠ 0 := fun h => by rw [h, norm_zero] at hzw0_norm; norm_num at hzw0_norm
      have hc0 : Real.cos θ_w0 = σ_wfix 0 0 := by simpa [θ_w0, hzw0_norm, zw0] using Complex.cos_arg hne
      have hs0 : Real.sin θ_w0 = σ_wfix 0 1 := by simpa [θ_w0, hzw0_norm, zw0] using Complex.sin_arg zw0
      dsimp only [hdot, α_w]; rw [intervalIntegral.integral_same, add_zero, hc0, hs0]
      have h0 := hsq_s 0; nlinarith only [h0]
    intro ψ
    have hconst : hdot ψ = 1 :=
      (is_const_of_deriv_eq_zero (fun x => (hhdot_d x).differentiableAt) (fun x => (hhdot_d x).deriv) ψ 0).trans hh0
    have hdiff : (Real.cos (α_w ψ) - σ_wfix ψ 0) ^ 2 + (Real.sin (α_w ψ) - σ_wfix ψ 1) ^ 2 = 0 := by
      nlinarith only [hconst, Real.cos_sq_add_sin_sq (α_w ψ), hsq_s ψ]
    exact ⟨by nlinarith only [hdiff, sq_nonneg (Real.cos (α_w ψ) - σ_wfix ψ 0), sq_nonneg (Real.sin (α_w ψ) - σ_wfix ψ 1)],
      by nlinarith only [hdiff, sq_nonneg (Real.cos (α_w ψ) - σ_wfix ψ 0), sq_nonneg (Real.sin (α_w ψ) - σ_wfix ψ 1)]⟩
  have hαw_per : ∀ ψ : ℝ, α_w (ψ + 2 * Real.pi) = α_w ψ - 2 * Real.pi := by
    have hω_per : ∀ ψ, ω_w (ψ + 2 * Real.pi) = ω_w ψ := fun ψ => by
      have hw0p : ∀ s, w_fix (s + 2 * Real.pi) 0 = w_fix s 0 := fun s => by
        simp only [w_fix, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hw1p : ∀ s, w_fix (s + 2 * Real.pi) 1 = w_fix s 1 := fun s => by
        simp only [w_fix, Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hwp : w_fix (ψ + 2 * Real.pi) = w_fix ψ := by
        ext i; fin_cases i
        · exact hw0p ψ
        · exact hw1p ψ
      have hd0 : deriv (fun s => w_fix s 0) (ψ + 2 * Real.pi) = deriv (fun s => w_fix s 0) ψ := by
        have h1 : HasDerivAt (fun s => w_fix (s + 2 * Real.pi) 0) (deriv (fun s => w_fix s 0) (ψ + 2 * Real.pi)) ψ := by
          have hadd : HasDerivAt (fun s => s + 2 * Real.pi) (1 : ℝ) ψ := (hasDerivAt_id ψ).add_const (2 * Real.pi)
          exact ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hwfix_cd).differentiable
            (by simp) (ψ + 2 * Real.pi)).hasDerivAt.comp ψ hadd).congr_deriv (mul_one _)
        have h2 : HasDerivAt (fun s => w_fix (s + 2 * Real.pi) 0) (deriv (fun s => w_fix s 0) ψ) ψ := by
          rw [show (fun s => w_fix (s + 2 * Real.pi) 0) = fun s => w_fix s 0 from funext hw0p]
          exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hwfix_cd).differentiable (by simp) ψ).hasDerivAt
        exact h1.unique h2
      have hd1 : deriv (fun s => w_fix s 1) (ψ + 2 * Real.pi) = deriv (fun s => w_fix s 1) ψ := by
        have h1 : HasDerivAt (fun s => w_fix (s + 2 * Real.pi) 1) (deriv (fun s => w_fix s 1) (ψ + 2 * Real.pi)) ψ := by
          have hadd : HasDerivAt (fun s => s + 2 * Real.pi) (1 : ℝ) ψ := (hasDerivAt_id ψ).add_const (2 * Real.pi)
          exact ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hwfix_cd).differentiable
            (by simp) (ψ + 2 * Real.pi)).hasDerivAt.comp ψ hadd).congr_deriv (mul_one _)
        have h2 : HasDerivAt (fun s => w_fix (s + 2 * Real.pi) 1) (deriv (fun s => w_fix s 1) ψ) ψ := by
          rw [show (fun s => w_fix (s + 2 * Real.pi) 1) = fun s => w_fix s 1 from funext hw1p]
          exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hwfix_cd).differentiable (by simp) ψ).hasDerivAt
        exact h1.unique h2
      dsimp only [ω_w]; rw [hwp, hd0, hd1]
    have hshift : ∀ ψ, α_w (ψ + 2 * Real.pi) - α_w ψ = α_w (2 * Real.pi) - α_w 0 := fun ψ => by
      have hd : ∀ x, HasDerivAt (fun s => α_w (s + 2 * Real.pi) - α_w s) 0 x := fun x => by
        have h1 : HasDerivAt (fun s => α_w (s + 2 * Real.pi)) (ω_w (x + 2 * Real.pi)) x := by
          have hadd : HasDerivAt (fun s => s + 2 * Real.pi) (1 : ℝ) x := (hasDerivAt_id x).add_const (2 * Real.pi)
          exact ((hαw_deriv (x + 2 * Real.pi)).comp x hadd).congr_deriv (mul_one _)
        have h2 := h1.sub (hαw_deriv x); rw [hω_per x, sub_self] at h2; exact h2
      have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) ψ 0
      simpa only [zero_add] using this
    have hstrict : StrictAnti α_w := strictAnti_of_deriv_neg fun ψ => by rw [(hαw_deriv ψ).deriv]; exact hωw_neg ψ
    have huniq_e0 : ∀ ψ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), σ_wfix ψ = torusBaseE0 → ψ = Real.pi / 2 := fun ψ hψ hEq => by
      have h1 : w_fix ψ 1 = 0 := by
        have := congrArg (fun v : Euc2 => v 1) hEq
        simp only [σ_wfix, torusBaseE0, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one] at this
        rcases mul_eq_zero.mp this with hinv | hw1
        · exfalso; exact (inv_ne_zero (by linarith only [(hwfix_norm_bounds ψ).1])) hinv
        · exact hw1
      have h0 : 0 < w_fix ψ 0 := by
        have := congrArg (fun v : Euc2 => v 0) hEq
        simp only [σ_wfix, torusBaseE0, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this
        have hp : 0 < ‖w_fix ψ‖ := by linarith only [(hwfix_norm_bounds ψ).1]
        have hmul : ‖w_fix ψ‖ * ((‖w_fix ψ‖)⁻¹ * w_fix ψ 0) = ‖w_fix ψ‖ * 1 := congrArg (‖w_fix ψ‖ * ·) this
        rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul, mul_one] at hmul; linarith only [hmul, hp]
      have hcos0 : Real.cos ψ = 0 := by
        have hw1_eq : w_fix ψ 1 = (1 + Real.sin ψ / 4) * (Real.cos ψ / 4) * Real.sqrt (1 - (Real.cos ψ / 4) ^ 2 / 4) := by
          simp only [w_fix, chordToZ, chordS1, torusBaseE0, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]; ring
        rw [hw1_eq] at h1
        have hp1 : 0 < 1 + Real.sin ψ / 4 := by linarith only [(abs_le.mp (Real.abs_sin_le_one ψ)).1]
        have hp2 : 0 < Real.sqrt (1 - (Real.cos ψ / 4) ^ 2 / 4) := Real.sqrt_pos.mpr (by
          have : Real.cos ψ ^ 2 ≤ 1 := by nlinarith only [Real.cos_sq_add_sin_sq ψ, sq_nonneg (Real.sin ψ)]
          linarith only [this])
        rcases mul_eq_zero.mp h1 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1' | h2'
          · linarith only [hp1, h1']
          · linarith only [h2']
        · linarith only [hp2, h3]
      have hsin_pos : 0 < Real.sin ψ := by
        have hw0_eq : w_fix ψ 0 = (1 + Real.sin ψ / 4) * (1 - (Real.cos ψ / 4) ^ 2 / 2) - 1 := by
          simp only [w_fix, chordToZ, chordS1, torusBaseE0, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [hw0_eq, hcos0] at h0; linarith only [h0]
      have hsin1 : Real.sin ψ = 1 := by
        have hsq := Real.cos_sq_add_sin_sq ψ; rw [hcos0] at hsq
        nlinarith only [hsq, hsin_pos]
      rcases lt_trichotomy ψ (Real.pi / 2) with hlt | rfl | hgt
      · exfalso
        have := Real.strictMonoOn_sin ⟨by linarith only [Real.pi_pos, hψ.1], by linarith only [hlt]⟩
          ⟨by linarith only [Real.pi_pos], le_rfl⟩ hlt
        rw [Real.sin_pi_div_two] at this; linarith only [this, hsin1]
      · rfl
      · exfalso
        rcases le_or_gt ψ (3 * Real.pi / 2) with hle | hgt2
        · have hcos_lt : Real.cos (ψ - Real.pi / 2) < 1 := by
            have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
              (show ψ - Real.pi / 2 ∈ Set.Icc 0 Real.pi from ⟨by linarith only [hgt], by linarith only [hle]⟩)
              (by linarith only [hgt])
            simpa only [Real.cos_zero] using this
          rw [Real.cos_sub_pi_div_two] at hcos_lt; linarith only [hcos_lt, hsin1]
        · have hneg_s : Real.sin ψ < 0 := by
            have := Real.sin_neg_of_neg_of_neg_pi_lt (x := ψ - 2 * Real.pi)
              (by linarith only [hψ.2]) (by linarith only [hgt2, Real.pi_pos])
            rwa [Real.sin_sub_two_pi] at this
          linarith only [hsin_pos, hneg_s]
    have hdiff_2pi : α_w (2 * Real.pi) - α_w 0 = -(2 * Real.pi) := by
      have hlt : α_w (2 * Real.pi) < α_w 0 := hstrict (by positivity)
      have hcos_eq : Real.cos (α_w (2 * Real.pi)) = Real.cos (α_w 0) := by
        rw [(hαw_cs (2 * Real.pi)).1, (hαw_cs 0).1, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hσwfix_per 0]
      have hsin_eq : Real.sin (α_w (2 * Real.pi)) = Real.sin (α_w 0) := by
        rw [(hαw_cs (2 * Real.pi)).2, (hαw_cs 0).2, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hσwfix_per 0]
      have hcos_sub : Real.cos (α_w 0 - α_w (2 * Real.pi)) = 1 := by
        rw [Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq (α_w 0)
      obtain ⟨k, hk⟩ := real_cos_eq_one_iff_exists_int hcos_sub
      have hk_pos : (0 : ℤ) < k := by
        have hpos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith only [hk, hlt]
        have hk_r : (0 : ℝ) < (k : ℝ) := pos_of_mul_pos_left hpos (by positivity)
        exact_mod_cast hk_r
      have hk_le1 : k ≤ 1 := by
        by_contra hgt1; push Not at hgt1
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt1
        have hdrop : 4 * Real.pi ≤ α_w 0 - α_w (2 * Real.pi) := by nlinarith only [hk, hk2, Real.pi_pos]
        have hpi2 : σ_wfix (Real.pi / 2) = torusBaseE0 := by
          have hw1 : w_fix (Real.pi / 2) 1 = 0 := by
            simp only [w_fix, chordToZ, chordS1, torusBaseE0, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two]; ring
          have hw0 : w_fix (Real.pi / 2) 0 = 1 / 4 := by
            simp only [w_fix, chordToZ, chordS1, torusBaseE0, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          have hnw : ‖w_fix (Real.pi / 2)‖ = 1 / 4 := by
            have h1 : ‖w_fix (Real.pi / 2)‖ ^ 2 = 1 / 16 := by rw [euc2_norm_sq_expand, hw0, hw1]; norm_num
            nlinarith only [h1, norm_nonneg (w_fix (Real.pi / 2))]
          ext i; fin_cases i
          · simp [σ_wfix, torusBaseE0, hw0, hnw]
          · simp [σ_wfix, torusBaseE0, hw1]
        have hgap : α_w (Real.pi / 2) - 2 * Real.pi > α_w (2 * Real.pi) ∨ α_w (Real.pi / 2) + 2 * Real.pi < α_w 0 := by
          by_contra hnot; push Not at hnot
          have heq0 : α_w 0 = α_w (Real.pi / 2) + 2 * Real.pi := by linarith only [hnot.1, hnot.2, hdrop]
          have hσ0 : σ_wfix 0 = torusBaseE0 := by
            ext i; fin_cases i
            · change σ_wfix 0 0 = torusBaseE0 0
              rw [← (hαw_cs 0).1, heq0, Real.cos_add_two_pi, (hαw_cs (Real.pi / 2)).1, hpi2]
            · change σ_wfix 0 1 = torusBaseE0 1
              rw [← (hαw_cs 0).2, heq0, Real.sin_add_two_pi, (hαw_cs (Real.pi / 2)).2, hpi2]
          have := huniq_e0 0 ⟨le_rfl, by positivity⟩ hσ0
          linarith only [this, Real.pi_pos]
        rcases hgap with hdown | hup
        · have hmem_iv : α_w (Real.pi / 2) - 2 * Real.pi ∈ Set.Ioo (α_w (2 * Real.pi)) (α_w (Real.pi / 2)) :=
            ⟨hdown, by linarith only [Real.pi_pos]⟩
          obtain ⟨ψ, hψ_mem, hαψ⟩ := intermediate_value_Ioo' (by linarith only [Real.pi_pos] : Real.pi / 2 ≤ 2 * Real.pi)
            hαw_cd.continuous.continuousOn hmem_iv
          have hσψ : σ_wfix ψ = torusBaseE0 := by
            ext i; fin_cases i
            · change σ_wfix ψ 0 = torusBaseE0 0; rw [← (hαw_cs ψ).1, hαψ, Real.cos_sub_two_pi, (hαw_cs (Real.pi / 2)).1, hpi2]
            · change σ_wfix ψ 1 = torusBaseE0 1; rw [← (hαw_cs ψ).2, hαψ, Real.sin_sub_two_pi, (hαw_cs (Real.pi / 2)).2, hpi2]
          have := huniq_e0 ψ ⟨by linarith only [hψ_mem.1, Real.pi_pos], hψ_mem.2⟩ hσψ
          linarith only [hψ_mem.1, this]
        · have hmem_iv : α_w (Real.pi / 2) + 2 * Real.pi ∈ Set.Ioo (α_w (Real.pi / 2)) (α_w 0) :=
            ⟨by linarith only [Real.pi_pos], hup⟩
          obtain ⟨ψ, hψ_mem, hαψ⟩ := intermediate_value_Ioo' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
            hαw_cd.continuous.continuousOn hmem_iv
          have hσψ : σ_wfix ψ = torusBaseE0 := by
            ext i; fin_cases i
            · change σ_wfix ψ 0 = torusBaseE0 0; rw [← (hαw_cs ψ).1, hαψ, Real.cos_add_two_pi, (hαw_cs (Real.pi / 2)).1, hpi2]
            · change σ_wfix ψ 1 = torusBaseE0 1; rw [← (hαw_cs ψ).2, hαψ, Real.sin_add_two_pi, (hαw_cs (Real.pi / 2)).2, hpi2]
          have := huniq_e0 ψ ⟨hψ_mem.1.le, by linarith only [hψ_mem.2, Real.pi_pos]⟩ hσψ
          linarith only [hψ_mem.2, this]
      have hk1 : k = 1 := le_antisymm hk_le1 hk_pos
      subst hk1; simp only [Int.cast_one, one_mul] at hk; linarith only [hk]
    intro ψ; have := hshift ψ; linarith only [this, hdiff_2pi]
  exact ⟨hwfix_cd, hwfix_norm_bounds, hσwfix_unit, α_w, hαw_cd,
    fun ψ => by rw [(hαw_deriv ψ).deriv]; exact hωw_neg ψ, hαw_cs, hαw_per⟩

/-- Sign-flip conjugation `(u₀, ε u₁)` on `Euc2` for `ε ∈ {+1, -1}`. -/
def conjEps2D (ε : ℝ) (u : Euc2) : Euc2 :=
  WithLp.toLp 2 ![u 0, ε * u 1]

lemma norm_conjEps2D {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) : ‖conjEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖conjEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp only [conjEps2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hε with rfl | rfl <;> ring
  nlinarith only [hsq, norm_nonneg (conjEps2D ε u), norm_nonneg u]

set_option maxHeartbeats 800000 in
private lemma exists_torus_polar_collar_2d
    (α_q : ℝ → ℝ) (ε_q : ℝ) (hεq : ε_q = 1 ∨ ε_q = -1)
    (hαq_cd : ContDiff ℝ ∞ α_q)
    (hαq_per : ∀ t : ℝ, α_q (t + 2 * Real.pi) = α_q t + 2 * Real.pi * ε_q)
    (hαq_pos : ∀ t : ℝ, 0 < ε_q * deriv α_q t) :
    let U_u : Set Euc2 := {u : Euc2 | 1 / 2 < ‖u‖ ∧ ‖u‖ < 11 / 10}
    ∃ Z_cart : Euc2 → Euc2,
      ContDiffOn ℝ ∞ Z_cart U_u ∧
      (∀ u ∈ U_u, Function.Bijective (fderiv ℝ Z_cart u)) ∧
      Set.InjOn Z_cart {u : Euc2 | 5 / 9 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∧
      (∀ u ∈ U_u, ‖Z_cart u - torusBaseE0‖ < 1 / 2 ∧ 1 / 2 < ‖Z_cart u‖ ∧ ‖Z_cart u‖ < 3 / 2) ∧
      (∀ u : Euc2, ‖u‖ = 1 →
        Z_cart u = chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos (α_q (Complex.arg ⟨u 0, u 1⟩)),
          Real.sin (α_q (Complex.arg ⟨u 0, u 1⟩))])) ∧
      (∀ u : Euc2, ‖u‖ = 5 / 9 → Z_cart u = -(mobiusPants2D (conjEps2D ε_q u))) ∧
      (∀ u : Euc2, 5 / 9 ≤ ‖u‖ → ‖u‖ ≤ 1 →
        1 / 16 ≤ (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖) ∧
        (‖u‖ < 1 → 1 / 16 < (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖)) ∧
        ‖Z_cart u - torusBaseE0‖ ≤ 9 / 20 ∧
        (5 / 9 < ‖u‖ → ‖Z_cart u - torusBaseE0‖ < 9 / 20)) := by
  intro U_u
  have hunit_norm : ∀ t : ℝ, ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)‖ = 1 := fun t => by
    have h1 : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.cos_sq_add_sin_sq t
    nlinarith only [h1, norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)]
  let w_fix : ℝ → Euc2 := fun ψ => chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos ψ, Real.sin ψ]) - torusBaseE0
  let σ_wfix : ℝ → Euc2 := fun ψ => (‖w_fix ψ‖⁻¹) • w_fix ψ
  obtain ⟨hwfix_cd, hwfix_norm_bounds, hσwfix_unit, α_w, hαw_cd, hαw_neg, hαw_cs, hαw_per⟩ :=
    exists_torus_wfix_lift_4d
  let α_tot : ℝ → ℝ := fun t => α_w (α_q t)
  have hαtot_cd : ContDiff ℝ ∞ α_tot := hαw_cd.comp hαq_cd
  have hαtot_per : ∀ t : ℝ, α_tot (t + 2 * Real.pi) = α_tot t - 2 * Real.pi * ε_q := fun t => by
    dsimp only [α_tot]; rw [hαq_per t]
    rcases hεq with h1 | h1
    · rw [h1, mul_one, hαw_per]
    · rw [h1, mul_neg_one]
      have h := hαw_per (α_q t + -(2 * Real.pi))
      rw [neg_add_cancel_right] at h; linarith only [h]
  have hαtot_sign : ∀ t : ℝ, 0 < (-ε_q) * deriv α_tot t := fun t => by
    have hd : HasDerivAt α_tot (deriv α_w (α_q t) * deriv α_q t) t :=
      (hαw_cd.differentiable (by simp) (α_q t)).hasDerivAt.comp t
        (hαq_cd.differentiable (by simp) t).hasDerivAt
    rw [hd.deriv]
    have h1 : 0 < -(deriv α_w (α_q t)) := neg_pos.mpr (hαw_neg (α_q t))
    have h2 : 0 < ε_q * deriv α_q t := hαq_pos t
    have hprod : (-ε_q) * (deriv α_w (α_q t) * deriv α_q t) =
        (-(deriv α_w (α_q t))) * (ε_q * deriv α_q t) := by ring
    rw [hprod]; exact mul_pos h1 h2
  let R_bdry : ℝ → ℝ := fun t => ‖w_fix (α_q t)‖
  have hRbdry_cd : ContDiff ℝ ∞ R_bdry :=
    contDiff_iff_contDiffAt.mpr fun t =>
      (contDiffAt_norm ℝ (norm_ne_zero_iff.mp (by linarith only [(hwfix_norm_bounds (α_q t)).1]))).comp t
        (hwfix_cd.comp hαq_cd).contDiffAt
  have hRbdry_per : ∀ t : ℝ, R_bdry (t + 2 * Real.pi) = R_bdry t := fun t => by
    dsimp only [R_bdry]; rw [hαq_per t]
    rcases hεq with h1 | h1
    · rw [h1, mul_one]; simp only [w_fix, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · rw [h1, mul_neg_one, ← sub_eq_add_neg]; simp only [w_fix, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hRbdry_bounds : ∀ t : ℝ, 1 / 5 < R_bdry t ∧ R_bdry t < 3 / 10 := fun t => hwfix_norm_bounds (α_q t)
  let χ_ang : ℝ → ℝ := fun r => Real.smoothTransition ((r - 5 / 9) / (2 / 9))
  let μ_rad : ℝ → ℝ := fun r => Real.smoothTransition ((r - 7 / 9) / (2 / 9))
  have hχ_cd : ContDiff ℝ ∞ χ_ang :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (2 / 9))
  have hμ_cd : ContDiff ℝ ∞ μ_rad :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (2 / 9))
  have hμ_deriv_nn : ∀ r : ℝ, 0 ≤ deriv μ_rad r := fun r => by
    have h1 : HasDerivAt μ_rad (deriv Real.smoothTransition ((r - 7 / 9) / (2 / 9)) * (9 / 2)) r := by
      have ha : HasDerivAt (fun s : ℝ => (s - 7 / 9) / (2 / 9)) (9 / 2) r :=
        (((hasDerivAt_id r).sub_const (7 / 9 : ℝ)).div_const (2 / 9 : ℝ)).congr_deriv (by norm_num)
      exact ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero _).hasDerivAt.comp r ha
    rw [h1.deriv]
    exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by norm_num)
  let α_int : ℝ → ℝ → ℝ := fun r t => (1 - χ_ang r) * (Real.pi - ε_q * t) + χ_ang r * α_tot t
  let R_int : ℝ → ℝ → ℝ := fun r t =>
    9 / 20 - 9 / 40 * (r - 5 / 9) - μ_rad r * (7 / 20 - R_bdry t)
  let Z_polar : ℝ → ℝ → Euc2 := fun r t =>
    torusBaseE0 + R_int r t • WithLp.toLp 2 ![Real.cos (α_int r t), Real.sin (α_int r t)]
  have hZ_per : ∀ r t : ℝ, Z_polar r (t + 2 * Real.pi) = Z_polar r t := fun r t => by
    have hR : R_int r (t + 2 * Real.pi) = R_int r t := by dsimp only [R_int]; rw [hRbdry_per t]
    have hA : α_int r (t + 2 * Real.pi) = α_int r t - 2 * Real.pi * ε_q := by
      dsimp only [α_int]; rw [hαtot_per t]; ring
    dsimp only [Z_polar]; rw [hR, hA]
    rcases hεq with h1 | h1
    · rw [h1, mul_one, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    · rw [h1, mul_neg_one, sub_neg_eq_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  let argU : Euc2 → ℝ := fun u => Complex.arg ⟨u 0, u 1⟩
  let Z_cart : Euc2 → Euc2 := fun u => Z_polar ‖u‖ (argU u)
  have hZ_cart_eq_polar : ∀ r t : ℝ, 0 < r →
      Z_cart (r • WithLp.toLp 2 ![Real.cos t, Real.sin t]) = Z_polar r t := fun r t hr => by
    let u : Euc2 := r • WithLp.toLp 2 ![Real.cos t, Real.sin t]
    have hnu : ‖u‖ = r := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hunit_norm t, mul_one]
    have hu_ne : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := by
      intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
      simp only [u, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.zero_re,
        Complex.zero_im] at h0 h1
      have hsq : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = 0 := by rw [h0, h1]; norm_num
      have : r ^ 2 = 0 := by nlinarith only [hsq, Real.cos_sq_add_sin_sq t]
      nlinarith only [this, hr]
    have hnc : ‖(⟨u 0, u 1⟩ : ℂ)‖ = r := by
      have h1 : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h0 := euc2_norm_sq_expand u; rw [hnu] at h0; nlinarith only [h0]
      nlinarith only [h1, norm_nonneg (⟨u 0, u 1⟩ : ℂ), hr]
    have hcos_arg : Real.cos (argU u) = Real.cos t := by
      have hc := Complex.cos_arg hu_ne; rw [hnc] at hc
      have hre : (⟨u 0, u 1⟩ : ℂ).re = r * Real.cos t := by simp [u]
      rw [hre] at hc; field_simp [hr.ne'] at hc; linarith only [hc]
    have hsin_arg : Real.sin (argU u) = Real.sin t := by
      have hs := Complex.sin_arg (⟨u 0, u 1⟩ : ℂ); rw [hnc] at hs
      have him : (⟨u 0, u 1⟩ : ℂ).im = r * Real.sin t := by simp [u]
      rw [him] at hs; field_simp [hr.ne'] at hs; linarith only [hs]
    have hcos_diff : Real.cos (argU u - t) = 1 := by
      rw [Real.cos_sub, hcos_arg, hsin_arg, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq t
    obtain ⟨k, hk⟩ := real_cos_eq_one_iff_exists_int hcos_diff
    have harg_eq : argU u = t + (k : ℝ) * (2 * Real.pi) := by linarith only [hk]
    have hZ_zper : ∀ n : ℤ, Z_polar r (t + (n : ℝ) * (2 * Real.pi)) = Z_polar r t := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [Int.cast_natCast] at ih
        push_cast; rw [show t + ((m : ℝ) + 1) * (2 * Real.pi) = (t + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi by ring]
        rw [hZ_per, ih]
      | pred m ih =>
        rw [Int.cast_neg, Int.cast_natCast] at ih
        push_cast
        have h := hZ_per r (t + (-(m : ℝ) - 1) * (2 * Real.pi))
        rw [show t + (-(m : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + (-(m : ℝ)) * (2 * Real.pi) by ring] at h
        rw [← h, ih]
    dsimp only [Z_cart]; rw [hnu, harg_eq, hZ_zper k]
  have hZ_bounds : ∀ r t : ℝ, 1 / 2 < r → r < 11 / 10 →
      1 / 6 < R_int r t ∧ R_int r t < 1 / 2 := fun r t hr1 hr2 => by
    have hμ01 : 0 ≤ μ_rad r ∧ μ_rad r ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hRb := hRbdry_bounds t
    dsimp only [R_int]
    have h1 : 0 ≤ μ_rad r * (7 / 20 - R_bdry t) := mul_nonneg hμ01.1 (by linarith only [hRb.2])
    have h2 : μ_rad r * (7 / 20 - R_bdry t) ≤ 7 / 20 - R_bdry t :=
      mul_le_of_le_one_left (by linarith only [hRb.2]) hμ01.2
    exact ⟨by linarith only [hr2, h2, hRb.1], by linarith only [hr1, h1]⟩
  have hZ_cart_cd_bij : ContDiffOn ℝ ∞ Z_cart U_u ∧
      ∀ u ∈ U_u, Function.Bijective (fderiv ℝ Z_cart u) := by
    have hloc : ∀ u₀ ∈ U_u, ContDiffAt ℝ ∞ Z_cart u₀ ∧ Function.Bijective (fderiv ℝ Z_cart u₀) := fun u₀ hu₀ => by
      let r₀ := ‖u₀‖
      let t₀ := argU u₀
      have hr₀_pos : 0 < r₀ := by linarith only [hu₀.1]
      have hu₀_eq : r₀ • WithLp.toLp 2 ![Real.cos t₀, Real.sin t₀] = u₀ := by
        have hne : (⟨u₀ 0, u₀ 1⟩ : ℂ) ≠ 0 := by
          intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
          have hsq : ‖u₀‖ ^ 2 = 0 := by rw [euc2_norm_sq_expand]; simp only [Complex.zero_re, Complex.zero_im] at h0 h1; rw [h0, h1]; norm_num
          nlinarith only [hsq, hr₀_pos]
        have hnc : ‖(⟨u₀ 0, u₀ 1⟩ : ℂ)‖ = r₀ := by
          have h1 : ‖(⟨u₀ 0, u₀ 1⟩ : ℂ)‖ ^ 2 = r₀ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h0 := euc2_norm_sq_expand u₀; nlinarith only [h0]
          nlinarith only [h1, norm_nonneg (⟨u₀ 0, u₀ 1⟩ : ℂ), hr₀_pos]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          have hc := Complex.cos_arg hne; rw [hnc] at hc; field_simp [hr₀_pos.ne'] at hc; linarith only [hc]
        · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hs := Complex.sin_arg (⟨u₀ 0, u₀ 1⟩ : ℂ); rw [hnc] at hs; field_simp [hr₀_pos.ne'] at hs; linarith only [hs]
      let pol : ℝ × ℝ → Euc2 := fun p => p.1 • WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2]
      have hpol_cd : ContDiff ℝ ∞ pol := by
        unfold pol
        refine contDiff_fst.smul ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_))
        fin_cases i
        · exact Real.contDiff_cos.comp contDiff_snd
        · exact Real.contDiff_sin.comp contDiff_snd
      let Lpol : (ℝ × ℝ) →L[ℝ] Euc2 :=
        ContinuousLinearMap.coprod
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![Real.cos t₀, Real.sin t₀]))
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (r₀ • WithLp.toLp 2 ![-Real.sin t₀, Real.cos t₀]))
      have hpol_fd : HasFDerivAt pol Lpol (r₀, t₀) := by
        have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, t₀) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
        have h2 : HasFDerivAt (fun p : ℝ × ℝ => (WithLp.toLp 2 ![Real.cos p.2, Real.sin p.2] : Euc2))
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![-Real.sin t₀, Real.cos t₀])).comp
              (ContinuousLinearMap.snd ℝ ℝ ℝ)) (r₀, t₀) := by
          have hd : HasDerivAt (fun t : ℝ => (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2))
              (WithLp.toLp 2 ![-Real.sin t₀, Real.cos t₀]) t₀ := by
            have hpi : HasDerivAt (fun t => fun i : Fin 2 => ![Real.cos t, Real.sin t] i)
                (fun i : Fin 2 => ![-Real.sin t₀, Real.cos t₀] i) t₀ := by
              refine hasDerivAt_pi.mpr fun i => ?_
              fin_cases i
              · exact Real.hasDerivAt_cos t₀
              · exact Real.hasDerivAt_sin t₀
            exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t₀ hpi
          exact hd.hasFDerivAt.comp (r₀, t₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
        have hsm := h1.smul h2
        have hLeq : r₀ • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![-Real.sin t₀, Real.cos t₀])).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ) +
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (WithLp.toLp 2 ![Real.cos t₀, Real.sin t₀]) = Lpol := by
          apply ContinuousLinearMap.ext; rintro ⟨a, b⟩; ext i; fin_cases i <;>
            (simp [Lpol, ContinuousLinearMap.coprod_apply]; ring)
        rw [hLeq] at hsm; exact hsm
      have hLpol_inj : Function.Injective Lpol := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨a, b⟩ hab
        have h0 := congrArg (fun v : Euc2 => v 0) hab
        have h1 := congrArg (fun v : Euc2 => v 1) hab
        simp only [Lpol, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
        have hcs := Real.cos_sq_add_sin_sq t₀
        have ha : a = 0 := by
          have hlin : a * (Real.cos t₀ ^ 2 + Real.sin t₀ ^ 2) =
              Real.cos t₀ * (a * Real.cos t₀ + b * (r₀ * -Real.sin t₀)) +
              Real.sin t₀ * (a * Real.sin t₀ + b * (r₀ * Real.cos t₀)) := by ring
          rw [h0, h1, hcs] at hlin; linarith only [hlin]
        have hb : b = 0 := by
          have hlin : r₀ * b * (Real.cos t₀ ^ 2 + Real.sin t₀ ^ 2) =
              -Real.sin t₀ * (a * Real.cos t₀ + b * (r₀ * -Real.sin t₀)) +
              Real.cos t₀ * (a * Real.sin t₀ + b * (r₀ * Real.cos t₀)) := by ring
          rw [h0, h1, hcs] at hlin
          have hrb : r₀ * b = 0 := by linarith only [hlin]
          exact (mul_eq_zero.mp hrb).resolve_left hr₀_pos.ne'
        exact Prod.ext ha hb
      have hLpol_bij : Function.Bijective Lpol :=
        ⟨hLpol_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          simp [Module.finrank_prod])).mp hLpol_inj⟩
      let eL : (ℝ × ℝ) ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective Lpol
        (LinearMap.ker_eq_bot.mpr hLpol_bij.1) (LinearMap.range_eq_top.mpr hLpol_bij.2)
      have hpol_fd_eL : HasFDerivAt pol (eL : (ℝ × ℝ) →L[ℝ] Euc2) (r₀, t₀) := hpol_fd
      let locH := hpol_cd.contDiffAt.toOpenPartialHomeomorph pol hpol_fd_eL (by simp)
      have hpol_mem : (r₀, t₀) ∈ locH.source := hpol_cd.contDiffAt.mem_toOpenPartialHomeomorph_source hpol_fd_eL (by simp)
      have hu₀_tgt : u₀ ∈ locH.target := by rw [← hu₀_eq]; exact locH.map_source hpol_mem
      have hsymm_cd : ContDiffAt ℝ ∞ locH.symm u₀ := by
        have h1 : ContDiffAt ℝ ∞ locH.symm (pol (r₀, t₀)) := hpol_cd.contDiffAt.to_localInverse hpol_fd_eL (by simp)
        rw [show pol (r₀, t₀) = u₀ from hu₀_eq] at h1
        exact h1
      have hZp_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Z_polar p.1 p.2) := by
        have hαi_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => α_int p.1 p.2) :=
          ((contDiff_const.sub (hχ_cd.comp contDiff_fst)).mul
            (contDiff_const.sub (contDiff_const.mul contDiff_snd))).add
            ((hχ_cd.comp contDiff_fst).mul (hαtot_cd.comp contDiff_snd))
        have hRi_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => R_int p.1 p.2) :=
          (contDiff_const.sub (contDiff_const.mul (contDiff_fst.sub contDiff_const))).sub
            ((hμ_cd.comp contDiff_fst).mul (contDiff_const.sub (hRbdry_cd.comp contDiff_snd)))
        refine contDiff_const.add (hRi_cd.smul ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)))
        fin_cases i
        · exact Real.contDiff_cos.comp hαi_cd
        · exact Real.contDiff_sin.comp hαi_cd
      have hev_Z : Z_cart =ᶠ[𝓝 u₀] (fun p : ℝ × ℝ => Z_polar p.1 p.2) ∘ locH.symm := by
        have hV_open : IsOpen (locH.target ∩ locH.symm ⁻¹' {p : ℝ × ℝ | 0 < p.1}) :=
          locH.continuousOn_symm.isOpen_inter_preimage locH.open_target (isOpen_lt continuous_const continuous_fst)
        have hu₀_V : u₀ ∈ locH.target ∩ locH.symm ⁻¹' {p : ℝ × ℝ | 0 < p.1} := by
          refine ⟨hu₀_tgt, ?_⟩
          have : locH.symm u₀ = (r₀, t₀) := by rw [← hu₀_eq]; exact locH.left_inv hpol_mem
          change 0 < (locH.symm u₀).1; rw [this]; exact hr₀_pos
        exact Filter.eventually_of_mem (hV_open.mem_nhds hu₀_V) fun u hu => by
          have hpol_eq : pol (locH.symm u) = u := locH.right_inv hu.1
          change Z_cart u = Z_polar (locH.symm u).1 (locH.symm u).2
          conv_lhs => rw [← hpol_eq]
          exact hZ_cart_eq_polar (locH.symm u).1 (locH.symm u).2 hu.2
      have hcd_u₀ : ContDiffAt ℝ ∞ Z_cart u₀ :=
        (hZp_cd.contDiffAt.comp u₀ hsymm_cd).congr_of_eventuallyEq hev_Z
      have hsymm_eq : locH.symm u₀ = (r₀, t₀) := by rw [← hu₀_eq]; exact locH.left_inv hpol_mem
      have hsymm_bij : Function.Bijective (fderiv ℝ locH.symm u₀) := by
        have hcomp_ev : (pol ∘ locH.symm) =ᶠ[𝓝 u₀] id :=
          Filter.eventually_of_mem (locH.open_target.mem_nhds hu₀_tgt) fun u hu => locH.right_inv hu
        have hfd : (fderiv ℝ pol (r₀, t₀)).comp (fderiv ℝ locH.symm u₀) = ContinuousLinearMap.id ℝ Euc2 := by
          rw [← hsymm_eq, ← fderiv_comp u₀ (hpol_cd.differentiable (by simp) _) (hsymm_cd.differentiableAt (by simp)),
            hcomp_ev.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ locH.symm u₀) := fun a b hab => by
          have ha := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T a) hfd
          have hb := congrArg (fun T : Euc2 →L[ℝ] Euc2 => T b) hfd
          calc a = fderiv ℝ pol (r₀, t₀) (fderiv ℝ locH.symm u₀ a) := by simpa using ha.symm
            _ = fderiv ℝ pol (r₀, t₀) (fderiv ℝ locH.symm u₀ b) := by rw [hab]
            _ = b := by simpa using hb
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          simp [Module.finrank_prod])).mp hinj⟩
      have hZp_inj : Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => Z_polar p.1 p.2) (r₀, t₀)) := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨a, b⟩ hab
        let Rr : ℝ := -(9 / 40 : ℝ) - deriv μ_rad r₀ * (7 / 20 - R_bdry t₀)
        let Rt : ℝ := μ_rad r₀ * deriv R_bdry t₀
        let αr : ℝ := deriv χ_ang r₀ * (α_tot t₀ - (Real.pi - ε_q * t₀))
        let αt : ℝ := (1 - χ_ang r₀) * (-ε_q) + χ_ang r₀ * deriv α_tot t₀
        let eR : Euc2 := WithLp.toLp 2 ![Real.cos (α_int r₀ t₀), Real.sin (α_int r₀ t₀)]
        let eT : Euc2 := WithLp.toLp 2 ![-Real.sin (α_int r₀ t₀), Real.cos (α_int r₀ t₀)]
        have hR_fd : HasFDerivAt (fun p : ℝ × ℝ => R_int p.1 p.2)
            (Rr • ContinuousLinearMap.fst ℝ ℝ ℝ + Rt • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, t₀) := by
          have h1 : HasFDerivAt (fun p : ℝ × ℝ => 9 / 20 - 9 / 40 * (p.1 - 5 / 9))
              ((-(9 / 40 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r₀, t₀) := by
            have hd : HasDerivAt (fun r : ℝ => 9 / 20 - 9 / 40 * (r - 5 / 9)) (-(9 / 40 : ℝ)) r₀ :=
              ((hasDerivAt_const r₀ (9 / 20 : ℝ)).sub
                (((hasDerivAt_id r₀).sub_const (5 / 9 : ℝ)).const_mul (9 / 40 : ℝ))).congr_deriv (by ring)
            have hcomp := hd.hasFDerivAt.comp (r₀, t₀) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
            have hcomp' : HasFDerivAt (fun p : ℝ × ℝ => 9 / 20 - 9 / 40 * (p.1 - 5 / 9)) _ (r₀, t₀) := hcomp
            convert hcomp' using 1
            apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
          have h2 : HasFDerivAt (fun p : ℝ × ℝ => μ_rad p.1 * (7 / 20 - R_bdry p.2))
              ((deriv μ_rad r₀ * (7 / 20 - R_bdry t₀)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
                (-(μ_rad r₀ * deriv R_bdry t₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, t₀) := by
            have ha := (hμ_cd.differentiable (by simp) r₀).hasDerivAt.hasFDerivAt.comp (r₀, t₀)
              (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
            have hb_d : HasDerivAt (fun t => 7 / 20 - R_bdry t) (-(deriv R_bdry t₀)) t₀ :=
              ((hasDerivAt_const t₀ (7 / 20 : ℝ)).sub
                (hRbdry_cd.differentiable (by simp) t₀).hasDerivAt).congr_deriv (zero_sub _)
            have hb := hb_d.hasFDerivAt.comp (r₀, t₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
            have hm := ha.mul hb
            have hm' : HasFDerivAt (fun p : ℝ × ℝ => μ_rad p.1 * (7 / 20 - R_bdry p.2)) _ (r₀, t₀) := hm
            convert hm' using 1
            apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp; ring
          have hsub := h1.sub h2
          have hsub' : HasFDerivAt (fun p : ℝ × ℝ => R_int p.1 p.2) _ (r₀, t₀) := hsub
          convert hsub' using 1
          apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [Rr, Rt]; ring
        have hα_fd : HasFDerivAt (fun p : ℝ × ℝ => α_int p.1 p.2)
            (αr • ContinuousLinearMap.fst ℝ ℝ ℝ + αt • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, t₀) := by
          have ha_d : HasDerivAt (fun r => 1 - χ_ang r) (-(deriv χ_ang r₀)) r₀ :=
            ((hasDerivAt_const r₀ (1 : ℝ)).sub (hχ_cd.differentiable (by simp) r₀).hasDerivAt).congr_deriv (zero_sub _)
          have hb_d : HasDerivAt (fun t => Real.pi - ε_q * t) (-ε_q) t₀ :=
            ((hasDerivAt_const t₀ Real.pi).sub ((hasDerivAt_id t₀).const_mul ε_q)).congr_deriv (by ring)
          have h1 := (ha_d.hasFDerivAt.comp (r₀, t₀) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
            (hb_d.hasFDerivAt.comp (r₀, t₀) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
          have h2 := ((hχ_cd.differentiable (by simp) r₀).hasDerivAt.hasFDerivAt.comp (r₀, t₀)
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).mul
            ((hαtot_cd.differentiable (by simp) t₀).hasDerivAt.hasFDerivAt.comp (r₀, t₀)
              (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
          have hadd := h1.add h2
          have hadd' : HasFDerivAt (fun p : ℝ × ℝ => α_int p.1 p.2) _ (r₀, t₀) := hadd
          convert hadd' using 1
          apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; simp [αr, αt]; ring
        have he_fd : HasFDerivAt (fun p : ℝ × ℝ => (WithLp.toLp 2 ![Real.cos (α_int p.1 p.2), Real.sin (α_int p.1 p.2)] : Euc2))
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) eT).comp
              (αr • ContinuousLinearMap.fst ℝ ℝ ℝ + αt • ContinuousLinearMap.snd ℝ ℝ ℝ)) (r₀, t₀) := by
          have hd : HasDerivAt (fun s : ℝ => (WithLp.toLp 2 ![Real.cos s, Real.sin s] : Euc2)) eT (α_int r₀ t₀) := by
            have hpi : HasDerivAt (fun s => fun i : Fin 2 => ![Real.cos s, Real.sin s] i)
                (fun i : Fin 2 => ![-Real.sin (α_int r₀ t₀), Real.cos (α_int r₀ t₀)] i) (α_int r₀ t₀) := by
              refine hasDerivAt_pi.mpr fun i => ?_
              fin_cases i
              · exact Real.hasDerivAt_cos _
              · exact Real.hasDerivAt_sin _
            exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt _ hpi
          exact hd.hasFDerivAt.comp (r₀, t₀) hα_fd
        have hZ_fd : HasFDerivAt (fun p : ℝ × ℝ => Z_polar p.1 p.2)
            (0 + (R_int r₀ t₀ • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) eT).comp
              (αr • ContinuousLinearMap.fst ℝ ℝ ℝ + αt • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
              (Rr • ContinuousLinearMap.fst ℝ ℝ ℝ + Rt • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight eR)) (r₀, t₀) :=
          (hasFDerivAt_const torusBaseE0 (r₀, t₀)).add (hR_fd.smul he_fd)
        rw [hZ_fd.fderiv] at hab
        have hcomb : (Rr * a + Rt * b) • eR + (R_int r₀ t₀ * (αr * a + αt * b)) • eT = 0 := by
          have hEq : (Rr * a + Rt * b) • eR + (R_int r₀ t₀ * (αr * a + αt * b)) • eT =
              (0 + (R_int r₀ t₀ • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) eT).comp
                (αr • ContinuousLinearMap.fst ℝ ℝ ℝ + αt • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
                (Rr • ContinuousLinearMap.fst ℝ ℝ ℝ + Rt • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight eR)) (a, b) := by
            ext i; fin_cases i <;> (simp [eR, eT]; ring)
          rw [hEq]; exact hab
        have h0 := congrArg (fun v : Euc2 => v 0) hcomb
        have h1 := congrArg (fun v : Euc2 => v 1) hcomb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eR, eT, Matrix.cons_val_zero,
          Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
        have hcs := Real.cos_sq_add_sin_sq (α_int r₀ t₀)
        have hEqR : Rr * a + Rt * b = 0 := by
          have hlin : (Rr * a + Rt * b) * (Real.cos (α_int r₀ t₀) ^ 2 + Real.sin (α_int r₀ t₀) ^ 2) =
              Real.cos (α_int r₀ t₀) * ((Rr * a + Rt * b) * Real.cos (α_int r₀ t₀) +
                R_int r₀ t₀ * (αr * a + αt * b) * -Real.sin (α_int r₀ t₀)) +
              Real.sin (α_int r₀ t₀) * ((Rr * a + Rt * b) * Real.sin (α_int r₀ t₀) +
                R_int r₀ t₀ * (αr * a + αt * b) * Real.cos (α_int r₀ t₀)) := by ring
          rw [h0, h1, hcs] at hlin; linarith only [hlin]
        have hEqT' : R_int r₀ t₀ * (αr * a + αt * b) = 0 := by
          have hlin : R_int r₀ t₀ * (αr * a + αt * b) * (Real.cos (α_int r₀ t₀) ^ 2 + Real.sin (α_int r₀ t₀) ^ 2) =
              -Real.sin (α_int r₀ t₀) * ((Rr * a + Rt * b) * Real.cos (α_int r₀ t₀) +
                R_int r₀ t₀ * (αr * a + αt * b) * -Real.sin (α_int r₀ t₀)) +
              Real.cos (α_int r₀ t₀) * ((Rr * a + Rt * b) * Real.sin (α_int r₀ t₀) +
                R_int r₀ t₀ * (αr * a + αt * b) * Real.cos (α_int r₀ t₀)) := by ring
          rw [h0, h1, hcs] at hlin; linarith only [hlin]
        have hR_pos : 0 < R_int r₀ t₀ := by linarith only [(hZ_bounds r₀ t₀ hu₀.1 hu₀.2).1]
        have hEqT : αr * a + αt * b = 0 := (mul_eq_zero.mp hEqT').resolve_left hR_pos.ne'
        have hRr_neg : Rr < 0 := by
          have h1 := hμ_deriv_nn r₀; have h2 := (hRbdry_bounds t₀).2
          dsimp only [Rr]; nlinarith only [h1, h2]
        have hαt_ne : αt ≠ 0 := by
          have hχ01 : 0 ≤ χ_ang r₀ ∧ χ_ang r₀ ≤ 1 :=
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
          have hpos_tot := hαtot_sign t₀
          have hmul : (-ε_q) * αt = (1 - χ_ang r₀) * (ε_q ^ 2) + χ_ang r₀ * ((-ε_q) * deriv α_tot t₀) := by
            dsimp only [αt]; ring
          have hεsq : ε_q ^ 2 = 1 := by rcases hεq with h | h <;> rw [h] <;> norm_num
          rw [hεsq, mul_one] at hmul
          have hpos_prod : 0 < (-ε_q) * αt := by
            rw [hmul]
            by_cases hχ1 : χ_ang r₀ = 1
            · rw [hχ1]; linarith only [hpos_tot]
            · have : 0 < 1 - χ_ang r₀ := by
                have hle := hχ01.2; exact lt_of_le_of_ne (by linarith only [hle]) (fun h => hχ1 (by linarith only [h]))
              have h2 : 0 ≤ χ_ang r₀ * ((-ε_q) * deriv α_tot t₀) := mul_nonneg hχ01.1 hpos_tot.le
              linarith only [this, h2]
          intro h0; rw [h0, mul_zero] at hpos_prod; linarith only [hpos_prod]
        rcases le_or_gt r₀ (7 / 9) with hle | hgt
        · have hμ0 : μ_rad r₀ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hle])
          have hRt0 : Rt = 0 := by dsimp only [Rt]; rw [hμ0, zero_mul]
          rw [hRt0, zero_mul, add_zero] at hEqR
          have ha0 : a = 0 := (mul_eq_zero.mp hEqR).resolve_left hRr_neg.ne
          rw [ha0, mul_zero, zero_add] at hEqT
          have hb0 : b = 0 := (mul_eq_zero.mp hEqT).resolve_left hαt_ne
          exact Prod.ext ha0 hb0
        · have hχ_ev : χ_ang =ᶠ[𝓝 r₀] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_id).mem_nhds hgt) fun s hs =>
              Real.smoothTransition.one_of_one_le (by change (7 / 9 : ℝ) < s at hs; linarith only [hs])
          have hdχ0 : deriv χ_ang r₀ = 0 := by rw [hχ_ev.deriv_eq, deriv_const r₀ (1 : ℝ)]
          have hαr0 : αr = 0 := by dsimp only [αr]; rw [hdχ0, zero_mul]
          rw [hαr0, zero_mul, zero_add] at hEqT
          have hb0 : b = 0 := (mul_eq_zero.mp hEqT).resolve_left hαt_ne
          rw [hb0, mul_zero, add_zero] at hEqR
          have ha0 : a = 0 := (mul_eq_zero.mp hEqR).resolve_left hRr_neg.ne
          exact Prod.ext ha0 hb0
      have hZp_bij : Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ => Z_polar p.1 p.2) (r₀, t₀)) :=
        ⟨hZp_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          simp [Module.finrank_prod])).mp hZp_inj⟩
      refine ⟨hcd_u₀, ?_⟩
      rw [hev_Z.fderiv_eq, fderiv_comp u₀ (hZp_cd.differentiable (by simp) _) (hsymm_cd.differentiableAt (by simp)), hsymm_eq]
      exact hZp_bij.comp hsymm_bij
    exact ⟨fun u hu => (hloc u hu).1.contDiffWithinAt, fun u hu => (hloc u hu).2⟩
  have hZcart_norm : ∀ u ∈ U_u, ‖Z_cart u - torusBaseE0‖ < 1 / 2 ∧
      1 / 2 < ‖Z_cart u‖ ∧ ‖Z_cart u‖ < 3 / 2 := fun u hu => by
    have hR := hZ_bounds ‖u‖ (argU u) hu.1 hu.2
    have hdiff : ‖Z_cart u - torusBaseE0‖ = R_int ‖u‖ (argU u) := by
      dsimp only [Z_cart, Z_polar]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hR.1]),
        hunit_norm, mul_one]
    have he0 : ‖torusBaseE0‖ = 1 := by
      have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusBaseE0]
      nlinarith only [h1, norm_nonneg torusBaseE0]
    have hlo : ‖torusBaseE0‖ - ‖Z_cart u - torusBaseE0‖ ≤ ‖Z_cart u‖ := by
      have := norm_sub_norm_le torusBaseE0 (torusBaseE0 - Z_cart u)
      rw [sub_sub_cancel, norm_sub_rev] at this; exact this
    have hhi : ‖Z_cart u‖ ≤ ‖torusBaseE0‖ + ‖Z_cart u - torusBaseE0‖ := by
      have := norm_add_le torusBaseE0 (Z_cart u - torusBaseE0); rwa [add_sub_cancel] at this
    exact ⟨by linarith only [hdiff, hR.2], by linarith only [hlo, he0, hdiff, hR.2],
      by linarith only [hhi, he0, hdiff, hR.2]⟩
  have hZcart_inj : Set.InjOn Z_cart {u : Euc2 | 5 / 9 ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hr1_pos : 0 < ‖u₁‖ := by linarith only [hu₁.1]
    have hr2_pos : 0 < ‖u₂‖ := by linarith only [hu₂.1]
    have hR1 := hZ_bounds ‖u₁‖ (argU u₁) (by linarith only [hu₁.1]) (by linarith only [hu₁.2])
    have hR2 := hZ_bounds ‖u₂‖ (argU u₂) (by linarith only [hu₂.1]) (by linarith only [hu₂.2])
    have hnorm_eq : R_int ‖u₁‖ (argU u₁) = R_int ‖u₂‖ (argU u₂) := by
      have h1 : ‖Z_cart u₁ - torusBaseE0‖ = ‖Z_cart u₂ - torusBaseE0‖ := by rw [hEq]
      dsimp only [Z_cart, Z_polar] at h1
      rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith only [hR1.1]), abs_of_pos (by linarith only [hR2.1]), hunit_norm, hunit_norm,
        mul_one, mul_one] at h1
      exact h1
    have hdir_eq : (WithLp.toLp 2 ![Real.cos (α_int ‖u₁‖ (argU u₁)), Real.sin (α_int ‖u₁‖ (argU u₁))] : Euc2) =
        WithLp.toLp 2 ![Real.cos (α_int ‖u₂‖ (argU u₂)), Real.sin (α_int ‖u₂‖ (argU u₂))] := by
      have h1 : Z_cart u₁ - torusBaseE0 = Z_cart u₂ - torusBaseE0 := by rw [hEq]
      dsimp only [Z_cart, Z_polar] at h1
      rw [add_sub_cancel_left, add_sub_cancel_left, hnorm_eq] at h1
      exact smul_right_injective Euc2 (by linarith only [hR2.1]) h1
    have hR_le_iff : ∀ r t : ℝ, 5 / 9 ≤ r → r ≤ 1 → (2 / 5 ≤ R_int r t ↔ r ≤ 7 / 9) := fun r t hr1 _ => by
      dsimp only [R_int]
      have hRb := hRbdry_bounds t
      have hμ01 : 0 ≤ μ_rad r ∧ μ_rad r ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      constructor
      · intro hge; by_contra hgt; push Not at hgt
        have h1 : 0 ≤ μ_rad r * (7 / 20 - R_bdry t) := mul_nonneg hμ01.1 (by linarith only [hRb.2])
        linarith only [hge, hgt, h1]
      · intro hle
        have hμ0 : μ_rad r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hle])
        rw [hμ0, zero_mul, sub_zero]; linarith only [hle, hr1]
    have hcos_eq : Real.cos (α_int ‖u₁‖ (argU u₁)) = Real.cos (α_int ‖u₂‖ (argU u₂)) :=
      congrArg (fun v : Euc2 => v 0) hdir_eq
    have hsin_eq : Real.sin (α_int ‖u₁‖ (argU u₁)) = Real.sin (α_int ‖u₂‖ (argU u₂)) :=
      congrArg (fun v : Euc2 => v 1) hdir_eq
    have hunit_of_arg_eq : ∀ {v₁ v₂ : Euc2}, 0 < ‖v₁‖ → 0 < ‖v₂‖ → ‖v₁‖ = ‖v₂‖ →
        argU v₁ = argU v₂ → v₁ = v₂ := fun {v₁ v₂} hv1 hv2 hnr harg => by
      have hre : ∀ v : Euc2, 0 < ‖v‖ → v = ‖v‖ • WithLp.toLp 2 ![Real.cos (argU v), Real.sin (argU v)] := fun v hv => by
        have hne : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
          intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
          have hsq : ‖v‖ ^ 2 = 0 := by rw [euc2_norm_sq_expand]; simp only [Complex.zero_re, Complex.zero_im] at h0 h1; rw [h0, h1]; norm_num
          nlinarith only [hsq, hv]
        have hnc : ‖(⟨v 0, v 1⟩ : ℂ)‖ = ‖v‖ := by
          have h1 : ‖(⟨v 0, v 1⟩ : ℂ)‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h0 := euc2_norm_sq_expand v; nlinarith only [h0]
          nlinarith only [h1, norm_nonneg (⟨v 0, v 1⟩ : ℂ), hv]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          have hc := Complex.cos_arg hne; rw [hnc] at hc; field_simp [hv.ne'] at hc; linarith only [hc]
        · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hs := Complex.sin_arg (⟨v 0, v 1⟩ : ℂ); rw [hnc] at hs; field_simp [hv.ne'] at hs; linarith only [hs]
      rw [hre v₁ hv1, hre v₂ hv2, hnr, harg]
    have hα_inj_arg : ∀ r : ℝ, ∀ t₁ t₂ : ℝ, -Real.pi < t₁ → t₁ ≤ Real.pi → -Real.pi < t₂ → t₂ ≤ Real.pi →
        Real.cos (α_int r t₁) = Real.cos (α_int r t₂) → Real.sin (α_int r t₁) = Real.sin (α_int r t₂) →
        t₁ = t₂ := fun r t₁ t₂ h1l h1r h2l h2r hc hs => by
      have hper : ∀ t, α_int r (t + 2 * Real.pi) = α_int r t - 2 * Real.pi * ε_q := fun t => by
        dsimp only [α_int]; rw [hαtot_per t]; ring
      have hderiv_sign : ∀ t, 0 < (-ε_q) * deriv (α_int r) t := fun t => by
        have hd : HasDerivAt (α_int r) ((1 - χ_ang r) * (-ε_q) + χ_ang r * deriv α_tot t) t := by
          have ha : HasDerivAt (fun s => Real.pi - ε_q * s) (-ε_q) t :=
            ((hasDerivAt_const t Real.pi).sub ((hasDerivAt_id t).const_mul ε_q)).congr_deriv (by ring)
          exact (ha.const_mul (1 - χ_ang r)).add
            ((hαtot_cd.differentiable (by simp) t).hasDerivAt.const_mul (χ_ang r))
        rw [hd.deriv]
        have hχ01 : 0 ≤ χ_ang r ∧ χ_ang r ≤ 1 :=
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        have hpos_tot := hαtot_sign t
        have hεsq : ε_q ^ 2 = 1 := by rcases hεq with h | h <;> rw [h] <;> norm_num
        have hmul : (-ε_q) * ((1 - χ_ang r) * (-ε_q) + χ_ang r * deriv α_tot t) =
            (1 - χ_ang r) * (ε_q ^ 2) + χ_ang r * ((-ε_q) * deriv α_tot t) := by ring
        rw [hmul, hεsq, mul_one]
        by_cases hχ1 : χ_ang r = 1
        · rw [hχ1]; linarith only [hpos_tot]
        · have : 0 < 1 - χ_ang r := lt_of_le_of_ne (by linarith only [hχ01.2]) (fun h => hχ1 (by linarith only [h]))
          have h2 : 0 ≤ χ_ang r * ((-ε_q) * deriv α_tot t) := mul_nonneg hχ01.1 hpos_tot.le
          linarith only [this, h2]
      have hcos_sub : Real.cos (α_int r t₁ - α_int r t₂) = 1 := by
        rw [Real.cos_sub, hc, hs, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
      by_contra hne
      have habs_lt_2pi : |α_int r t₁ - α_int r t₂| < 2 * Real.pi := by
        rcases hεq with hε1 | hε1
        · have hanti : StrictAnti (α_int r) := strictAnti_of_deriv_neg fun t => by
            have := hderiv_sign t; rw [hε1] at this; linarith only [this]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : α_int r t₂ < α_int r t₁ := hanti hlt
            have h2 : α_int r t₁ < α_int r (t₂ - 2 * Real.pi) := hanti (by linarith only [h1l, h2r])
            have h3 := hper (t₂ - 2 * Real.pi); rw [sub_add_cancel, hε1, mul_one] at h3
            rw [abs_of_pos (by linarith only [h1])]; linarith only [h2, h3]
          · have h1 : α_int r t₁ < α_int r t₂ := hanti hgt
            have h2 : α_int r t₂ < α_int r (t₁ - 2 * Real.pi) := hanti (by linarith only [h2l, h1r])
            have h3 := hper (t₁ - 2 * Real.pi); rw [sub_add_cancel, hε1, mul_one] at h3
            rw [abs_of_neg (by linarith only [h1])]; linarith only [h2, h3]
        · have hmono : StrictMono (α_int r) := strictMono_of_deriv_pos fun t => by
            have := hderiv_sign t; rw [hε1] at this; linarith only [this]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : α_int r t₁ < α_int r t₂ := hmono hlt
            have h2 : α_int r t₂ < α_int r (t₁ + 2 * Real.pi) := hmono (by linarith only [h1l, h2r])
            have h3 := hper t₁; rw [hε1, mul_neg_one, sub_neg_eq_add] at h3
            rw [abs_of_neg (by linarith only [h1])]; linarith only [h2, h3]
          · have h1 : α_int r t₂ < α_int r t₁ := hmono hgt
            have h2 : α_int r t₁ < α_int r (t₂ + 2 * Real.pi) := hmono (by linarith only [h2l, h1r])
            have h3 := hper t₂; rw [hε1, mul_neg_one, sub_neg_eq_add] at h3
            rw [abs_of_pos (by linarith only [h1])]; linarith only [h2, h3]
      have habs_pos : 0 < |α_int r t₁ - α_int r t₂| := by
        rcases hεq with hε1 | hε1
        · have hanti : StrictAnti (α_int r) := strictAnti_of_deriv_neg fun t => by
            have := hderiv_sign t; rw [hε1] at this; linarith only [this]
          exact abs_pos.mpr (sub_ne_zero.mpr (hanti.injective.ne hne))
        · have hmono : StrictMono (α_int r) := strictMono_of_deriv_pos fun t => by
            have := hderiv_sign t; rw [hε1] at this; linarith only [this]
          exact abs_pos.mpr (sub_ne_zero.mpr (hmono.injective.ne hne))
      have hcos_abs : Real.cos |α_int r t₁ - α_int r t₂| = 1 := by
        rcases le_total 0 (α_int r t₁ - α_int r t₂) with h | h
        · rw [abs_of_nonneg h]; exact hcos_sub
        · rw [abs_of_nonpos h, Real.cos_neg]; exact hcos_sub
      have hlt1 : Real.cos |α_int r t₁ - α_int r t₂| < 1 := by
        rcases le_or_gt |α_int r t₁ - α_int r t₂| Real.pi with hle | hgt
        · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨habs_pos.le, hle⟩ habs_pos
          simpa only [Real.cos_zero] using this
        · have hsub : 2 * Real.pi - |α_int r t₁ - α_int r t₂| ∈ Set.Icc 0 Real.pi :=
            ⟨by linarith only [habs_lt_2pi], by linarith only [hgt]⟩
          have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub (by linarith only [habs_lt_2pi])
          rw [Real.cos_two_pi_sub, Real.cos_zero] at this; exact this
      linarith only [hcos_abs, hlt1]
    by_cases hle1 : ‖u₁‖ ≤ 7 / 9
    · have hge1 : 2 / 5 ≤ R_int ‖u₁‖ (argU u₁) := (hR_le_iff ‖u₁‖ (argU u₁) hu₁.1 hu₁.2).mpr hle1
      have hle2 : ‖u₂‖ ≤ 7 / 9 := (hR_le_iff ‖u₂‖ (argU u₂) hu₂.1 hu₂.2).mp (hnorm_eq ▸ hge1)
      have hμ1 : μ_rad ‖u₁‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hle1])
      have hμ2 : μ_rad ‖u₂‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hle2])
      have hnr : ‖u₁‖ = ‖u₂‖ := by dsimp only [R_int] at hnorm_eq; rw [hμ1, hμ2] at hnorm_eq; linarith only [hnorm_eq]
      rw [hnr] at hcos_eq hsin_eq
      have harg := hα_inj_arg ‖u₂‖ (argU u₁) (argU u₂)
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        hcos_eq hsin_eq
      exact hunit_of_arg_eq hr1_pos hr2_pos hnr harg
    · push Not at hle1
      have hlt1 : R_int ‖u₁‖ (argU u₁) < 2 / 5 := lt_of_not_ge (mt (hR_le_iff ‖u₁‖ (argU u₁) hu₁.1 hu₁.2).mp (not_le.mpr hle1))
      have hgt2 : 7 / 9 < ‖u₂‖ := lt_of_not_ge (mt (hR_le_iff ‖u₂‖ (argU u₂) hu₂.1 hu₂.2).mpr (not_le.mpr (hnorm_eq ▸ hlt1)))
      have hχ1 : χ_ang ‖u₁‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hle1])
      have hχ2 : χ_ang ‖u₂‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hgt2])
      have hχ_one : χ_ang 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      have hα1 : α_int ‖u₁‖ (argU u₁) = α_int 1 (argU u₁) := by dsimp only [α_int]; rw [hχ1, hχ_one]
      have hα2 : α_int ‖u₂‖ (argU u₂) = α_int 1 (argU u₂) := by dsimp only [α_int]; rw [hχ2, hχ_one]
      rw [hα1, hα2] at hcos_eq hsin_eq
      have harg := hα_inj_arg 1 (argU u₁) (argU u₂)
        (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        hcos_eq hsin_eq
      have hstrictR : StrictAnti (fun r => R_int r (argU u₁)) := strictAnti_of_deriv_neg fun r => by
        have hd : HasDerivAt (fun s => R_int s (argU u₁))
            (-(9 / 40 : ℝ) - deriv μ_rad r * (7 / 20 - R_bdry (argU u₁))) r := by
          have h1 : HasDerivAt (fun s : ℝ => 9 / 20 - 9 / 40 * (s - 5 / 9)) (-(9 / 40 : ℝ)) r :=
            ((hasDerivAt_const r (9 / 20 : ℝ)).sub
              (((hasDerivAt_id r).sub_const (5 / 9 : ℝ)).const_mul (9 / 40 : ℝ))).congr_deriv (by ring)
          exact h1.sub ((hμ_cd.differentiable (by simp) r).hasDerivAt.mul_const _)
        rw [hd.deriv]; nlinarith only [hμ_deriv_nn r, (hRbdry_bounds (argU u₁)).2]
      rw [← harg] at hnorm_eq
      exact hunit_of_arg_eq hr1_pos hr2_pos (hstrictR.injective hnorm_eq) harg
  have hZcart_punct : ∀ u : Euc2, 5 / 9 ≤ ‖u‖ → ‖u‖ ≤ 1 →
      1 / 16 ≤ (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖) ∧
      (‖u‖ < 1 → 1 / 16 < (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖)) ∧
      ‖Z_cart u - torusBaseE0‖ ≤ 9 / 20 ∧
      (5 / 9 < ‖u‖ → ‖Z_cart u - torusBaseE0‖ < 9 / 20) := fun u hu1 hu2 => by
    have hR := hZ_bounds ‖u‖ (argU u) (by linarith only [hu1]) (by linarith only [hu2])
    have hRb := hRbdry_bounds (argU u)
    have hμ01 : 0 ≤ μ_rad ‖u‖ ∧ μ_rad ‖u‖ ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hdiff : ‖Z_cart u - torusBaseE0‖ = R_int ‖u‖ (argU u) := by
      dsimp only [Z_cart, Z_polar]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hR.1]),
        hunit_norm, mul_one]
    have hR_le : R_int ‖u‖ (argU u) ≤ 9 / 20 := by
      dsimp only [R_int]
      have h1 : 0 ≤ μ_rad ‖u‖ * (7 / 20 - R_bdry (argU u)) := mul_nonneg hμ01.1 (by linarith only [hRb.2])
      linarith only [hu1, h1]
    have hR_lt : 5 / 9 < ‖u‖ → R_int ‖u‖ (argU u) < 9 / 20 := fun hgt => by
      dsimp only [R_int]
      have h1 : 0 ≤ μ_rad ‖u‖ * (7 / 20 - R_bdry (argU u)) := mul_nonneg hμ01.1 (by linarith only [hRb.2])
      linarith only [hgt, h1]
    have hg_ge : 1 / 16 ≤ (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖) ∧
        (‖u‖ < 1 → 1 / 16 < (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖)) := by
      by_cases hle : ‖u‖ ≤ 7 / 9
      · have hμ0 : μ_rad ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [hle])
        have hR_ge : 2 / 5 ≤ ‖Z_cart u - torusBaseE0‖ := by
          rw [hdiff]; dsimp only [R_int]; rw [hμ0, zero_mul, sub_zero]; linarith only [hle]
        have hZn := (hZcart_norm u ⟨by linarith only [hu1], by linarith only [hu2]⟩).2
        have hg_id : (‖Z_cart u‖ - 1) ^ 2 + ‖Z_cart u‖ * (2 - 2 * Z_cart u 0 / ‖Z_cart u‖) =
            ‖Z_cart u - torusBaseE0‖ ^ 2 := by
          rw [euc2_norm_sq_expand]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          have hsq := euc2_norm_sq_expand (Z_cart u)
          field_simp [(by linarith only [hZn.1] : ‖Z_cart u‖ ≠ 0)]
          nlinarith only [hsq]
        have hpos_t2 : 0 ≤ 2 - 2 * Z_cart u 0 / ‖Z_cart u‖ := by
          have hz0 : Z_cart u 0 ≤ ‖Z_cart u‖ := by
            have h := PiLp.norm_apply_le (Z_cart u) (0 : Fin 2)
            rw [Real.norm_eq_abs] at h; exact (le_abs_self _).trans h
          have hdiv : Z_cart u 0 / ‖Z_cart u‖ ≤ 1 := (div_le_one (by linarith only [hZn.1])).mpr hz0
          rw [mul_div_assoc]; linarith only [hdiv]
        have hg_gt : 1 / 16 < (‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖) := by
          have h1 : 4 / 25 ≤ ‖Z_cart u - torusBaseE0‖ ^ 2 := by nlinarith only [hR_ge]
          have hbound : ‖Z_cart u - torusBaseE0‖ ^ 2 ≤
              (3 / 2 : ℝ) * ((‖Z_cart u‖ - 1) ^ 2 + (2 - 2 * Z_cart u 0 / ‖Z_cart u‖)) := by
            rw [← hg_id]; nlinarith only [hZn.2, hpos_t2, sq_nonneg (‖Z_cart u‖ - 1)]
          linarith only [h1, hbound]
        exact ⟨hg_gt.le, fun _ => hg_gt⟩
      · push Not at hle
        have hχ1 : χ_ang ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by linarith only [hle])
        have hdir : (WithLp.toLp 2 ![Real.cos (α_int ‖u‖ (argU u)), Real.sin (α_int ‖u‖ (argU u))] : Euc2) =
            σ_wfix (α_q (argU u)) := by
          dsimp only [α_int]; rw [hχ1, sub_self, zero_mul, zero_add, one_mul]
          ext i; fin_cases i
          · exact (hαw_cs (α_q (argU u))).1
          · exact (hαw_cs (α_q (argU u))).2
        have hZ_ray : Z_cart u = torusBaseE0 + R_int ‖u‖ (argU u) • σ_wfix (α_q (argU u)) := by
          dsimp only [Z_cart, Z_polar]; rw [hdir]
        have hRb_le : R_bdry (argU u) ≤ R_int ‖u‖ (argU u) := by
          dsimp only [R_int]
          have h1 : μ_rad ‖u‖ * (7 / 20 - R_bdry (argU u)) ≤ 7 / 20 - R_bdry (argU u) :=
            mul_le_of_le_one_left (by linarith only [hRb.2]) hμ01.2
          linarith only [hu2, h1]
        have hRb_val : torusBaseE0 + R_bdry (argU u) • σ_wfix (α_q (argU u)) =
            chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos (α_q (argU u)), Real.sin (α_q (argU u))]) := by
          dsimp only [R_bdry, σ_wfix]
          rw [smul_smul, mul_inv_cancel₀ (by linarith only [hRb.1]), one_smul, add_sub_cancel]
        have hg_base : (‖chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos (α_q (argU u)), Real.sin (α_q (argU u))])‖ - 1) ^ 2 +
            (2 - 2 * chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos (α_q (argU u)), Real.sin (α_q (argU u))]) 0 /
              ‖chordToZ ((1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos (α_q (argU u)), Real.sin (α_q (argU u))])‖) = 1 / 16 := by
          let q : Euc2 := (1 / 4 : ℝ) • WithLp.toLp 2 ![Real.cos (α_q (argU u)), Real.sin (α_q (argU u))]
          have hq0 : |q 0| ≤ 1 / 4 := by
            dsimp only [q]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            linarith only [Real.abs_cos_le_one (α_q (argU u))]
          have hq1 : |q 1| ≤ 1 / 4 := by
            dsimp only [q]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            linarith only [Real.abs_sin_le_one (α_q (argU u))]
          have hnq : ‖chordToZ q‖ = 1 + q 1 := norm_chordToZ (by linarith only [hq0]) (by linarith only [(abs_le.mp hq1).1])
          rw [hnq]
          have h1p : (1 : ℝ) + q 1 ≠ 0 := by linarith only [(abs_le.mp hq1).1]
          have hc0 : chordToZ q 0 = (1 + q 1) * (1 - q 0 ^ 2 / 2) := by
            simp only [chordToZ, chordS1, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          rw [hc0]
          have hqsq : q 0 ^ 2 + q 1 ^ 2 = 1 / 16 := by
            dsimp only [q]; simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
            nlinarith only [Real.cos_sq_add_sin_sq (α_q (argU u))]
          field_simp [h1p]; linarith only [hqsq]
        have hmono := torusPolar_punctured_of_ray (hσwfix_unit (α_q (argU u)))
          (by linarith only [hRb.1]) hRb_le hR_le
        dsimp only at hmono
        rw [hRb_val, hg_base, ← hZ_ray] at hmono
        refine ⟨hmono, fun hlt1 => ?_⟩
        have hRb_lt : R_bdry (argU u) < R_int ‖u‖ (argU u) := by
          dsimp only [R_int]
          have h1 : μ_rad ‖u‖ * (7 / 20 - R_bdry (argU u)) ≤ 7 / 20 - R_bdry (argU u) :=
            mul_le_of_le_one_left (by linarith only [hRb.2]) hμ01.2
          linarith only [hlt1, h1]
        have hstrict := torusPolar_punctured_of_ray_strict (hσwfix_unit (α_q (argU u)))
          (by linarith only [hRb.1]) hRb_lt hR_le
        dsimp only at hstrict
        rwa [hRb_val, hg_base, ← hZ_ray] at hstrict
    exact ⟨hg_ge.1, hg_ge.2, by linarith only [hdiff, hR_le], fun h => by linarith only [hdiff, hR_lt h]⟩
  refine ⟨Z_cart, hZ_cart_cd_bij.1, hZ_cart_cd_bij.2, hZcart_inj, hZcart_norm,
    fun u hu1 => by
      have hχ1 : χ_ang ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by rw [hu1]; norm_num)
      have hμ1 : μ_rad ‖u‖ = 1 := Real.smoothTransition.one_of_one_le (by rw [hu1]; norm_num)
      have hR_eq : R_int ‖u‖ (argU u) = R_bdry (argU u) := by dsimp only [R_int]; rw [hμ1, hu1]; ring
      have hdir : (WithLp.toLp 2 ![Real.cos (α_int ‖u‖ (argU u)), Real.sin (α_int ‖u‖ (argU u))] : Euc2) =
          σ_wfix (α_q (argU u)) := by
        dsimp only [α_int]; rw [hχ1, sub_self, zero_mul, zero_add, one_mul]
        ext i; fin_cases i
        · exact (hαw_cs (α_q (argU u))).1
        · exact (hαw_cs (α_q (argU u))).2
      dsimp only [Z_cart, Z_polar]; rw [hR_eq, hdir]
      dsimp only [R_bdry, σ_wfix]
      rw [smul_smul, mul_inv_cancel₀ (by linarith only [(hRbdry_bounds (argU u)).1]), one_smul, add_sub_cancel],
    fun u hu59 => by
      have hχ0 : χ_ang ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by rw [hu59]; norm_num)
      have hμ0 : μ_rad ‖u‖ = 0 := Real.smoothTransition.zero_of_nonpos (by rw [hu59]; norm_num)
      have hR_eq : R_int ‖u‖ (argU u) = 9 / 20 := by dsimp only [R_int]; rw [hμ0, hu59]; ring
      have hα_eq : α_int ‖u‖ (argU u) = Real.pi - ε_q * argU u := by dsimp only [α_int]; rw [hχ0]; ring
      have hu_eq : u = (5 / 9 : ℝ) • WithLp.toLp 2 ![Real.cos (argU u), Real.sin (argU u)] := by
        have hne : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := by
          intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
          have hsq : ‖u‖ ^ 2 = 0 := by rw [euc2_norm_sq_expand]; simp only [Complex.zero_re, Complex.zero_im] at h0 h1; rw [h0, h1]; norm_num
          rw [hu59] at hsq; norm_num at hsq
        have hnc : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 5 / 9 := by
          have h1 : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = 25 / 81 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h0 := euc2_norm_sq_expand u; rw [hu59] at h0; nlinarith only [h0]
          nlinarith only [h1, norm_nonneg (⟨u 0, u 1⟩ : ℂ)]
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          have hc := Complex.cos_arg hne; rw [hnc] at hc; field_simp at hc; linarith only [hc]
        · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hs := Complex.sin_arg (⟨u 0, u 1⟩ : ℂ); rw [hnc] at hs; field_simp at hs; linarith only [hs]
      dsimp only [Z_cart, Z_polar]; rw [hR_eq, hα_eq, Real.cos_pi_sub, Real.sin_pi_sub]
      have hnorm_ce : ‖conjEps2D ε_q u‖ = 5 / 9 := by rw [norm_conjEps2D hεq, hu59]
      have hsq_ce : conjEps2D ε_q u 0 ^ 2 + conjEps2D ε_q u 1 ^ 2 = 25 / 81 := by
        rw [← euc2_norm_sq_expand, hnorm_ce]; norm_num
      have hce_cos : conjEps2D ε_q u 0 = 5 / 9 * Real.cos (ε_q * argU u) := by
        have hu0 := congrArg (fun v : Euc2 => v 0) hu_eq
        simp only [conjEps2D, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] at hu0 ⊢
        rcases hεq with h | h <;> rw [h] <;> simp [hu0]
      have hce_sin : conjEps2D ε_q u 1 = 5 / 9 * Real.sin (ε_q * argU u) := by
        have hu1 := congrArg (fun v : Euc2 => v 1) hu_eq
        simp only [conjEps2D, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul] at hu1 ⊢
        rcases hεq with h | h <;> rw [h] <;> simp [hu1]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, torusBaseE0, mobiusPants2D, Matrix.cons_val_zero]
        rw [hsq_ce, hce_cos]; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
          smul_eq_mul, torusBaseE0, mobiusPants2D, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hsq_ce, hce_sin]; ring,
    hZcart_punct⟩

/-- **Torus Seam-Collar Smoothing Theorem (`exists_torus_seam_collar_4d`)**:
For ANY `SmoothModelSurfaceStage4D b` and ANY handle index `j : Fin S.toThickened.genus`, constructs
a sign `ε ∈ {+1, -1}` and a smooth `C^∞` embedded collar map `F_col : U_col → Euc4` defined on an
open neighborhood `U_col` of `{5/9 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` landing inside `modelPuncturedTorus4D`
(injective on `{5/9 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` with bijective `fderiv` on `U_col`) such that:
1. On the outer seam `{‖u‖ = 1, ‖v‖ ≤ 1}`:
   `S.torusMap j (F_col (u, v)) = S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (u, v))`!
2. On the inner seam `{‖u‖ = 5/9, ‖v‖ ≤ 1}`:
   `F_col (u, v) = torusPolar4D (-(mobiusPants2D (conjEps2D ε u)), v)`!
3. The interior `{5/9 ≤ ‖u‖ < 1, ‖v‖ ≤ 1}` maps into `modelPuncturedTorus4D \ torusPuncturedBdry4D`,
   with `‖(torusThickInvTheta z) - e₀‖² + ‖(torusThickInvPhi z) - e₀‖² ∈ (1/16, 1/2)`. -/
theorem exists_torus_seam_collar_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    ∃ (ε : ℝ) (U_col : Set Euc4) (F_col : Euc4 → Euc4),
      (ε = 1 ∨ ε = -1) ∧
      IsOpen U_col ∧
      {z : Euc4 | 5 / 9 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_col ∧
      ContDiffOn ℝ ∞ F_col U_col ∧
      (∀ z ∈ U_col, Function.Bijective (fderiv ℝ F_col z)) ∧
      Set.InjOn F_col {z : Euc4 | 5 / 9 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      (∀ z : Euc4, 5 / 9 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_col z ∈ modelPuncturedTorus4D) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        S.torusMap j (F_col z) =
          S.baseMap (affDisc4D (punctureCenter S.toThickened.genus j)
            (punctureRadius S.toThickened.genus) z)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 5 / 9 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_col z = torusPolar4D (euc2ProdToEuc4
          (-(mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2))) ∧
      (∀ z : Euc4, 5 / 9 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_col z ∈ torusThickOpenDom ∧
          1 / 16 < ‖torusThickInvTheta (F_col z) - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi (F_col z) - torusBaseE0‖ ^ 2) ∧
      (∀ z : Euc4, 5 / 9 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_col z ∈ torusThickOpenDom ∧
          ‖(1 + (1 / 4 : ℝ) * (torusThickInvV (F_col z)) 0)⁻¹ • (euc4ToEuc2Prod (F_col z)).1 - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi (F_col z) - torusBaseE0‖ ^ 2 < 1 / 2) ∧
      (∀ z : Euc4, 5 / 9 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        ∃ y_z : Euc2, ‖y_z - torusBaseE0‖ ≤ 9 / 20 ∧
          (5 / 9 < ‖(euc4ToEuc2Prod z).1‖ → ‖y_z - torusBaseE0‖ < 9 / 20) ∧
          F_col z = torusPolar4D (euc2ProdToEuc4 (y_z, (euc4ToEuc2Prod z).2))) := by
  classical
  -- Step 1: Extract the `C^∞` local inverse `invT` of `S.torusMap j` around compact `modelPuncturedTorus4D`.
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hcl.isCompact.prod isCompact_univ).image (by
      have hc : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
        unfold torusThickMap
        have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
          continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
          continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
          continuous_subtype_val.comp continuous_snd
        exact euc2ProdToEuc4CLM.continuous.comp
          (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
            ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
      exact hc)
  obtain ⟨W_tor, invT, hWtor_open, htor_sub_W, hW_sub_dom, htor_injW, hVtor_open,
      hinvT_cd, hinvT_left, hinvT_right⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  -- Step 2: Define the smooth seam curve `σ_seam : ℝ → Euc2` on `S¹` representing `S.seamParam j`
  -- in unit-normalized chord coordinates `4 • (chordInv θ, chordInv φ)`!
  let c_j : Euc2 := punctureCenter S.toThickened.genus j
  let r_j : ℝ := punctureRadius S.toThickened.genus
  have hrj_pos : 0 < r_j := punctureRadius_pos S.genus_pos
  let H_seam : Euc4 → Euc4 := fun z => invT (S.baseMap (affDisc4D c_j r_j z))
  let h_unit : ℝ → Euc4 := fun t =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![Real.cos t, Real.sin t], 0)
  have hunit_norm : ∀ t : ℝ, ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)‖ = 1 := fun t => by
    have h1 : ‖(WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)‖ ^ 2 = 1 := by
      rw [euc2_norm_sq_expand]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.cos_sq_add_sin_sq t
    nlinarith only [h1, norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t] : Euc2)]
  have hH_val : ∀ t : ℝ,
      let u_t : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (hunit_norm t)⟩
      H_seam (h_unit t) = torusThickMap (S.seamParam j u_t).1.1.1 (S.seamParam j u_t).1.2.1 0 := fun t => by
    intro u_t
    let p_t : attachingRegion := ⟨(⟨u_t.1, mem_closedBall_zero_iff.mpr (hunit_norm t).le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), u_t.2⟩
    have hp_aff : affDisc4D c_j r_j (h_unit t) =
        handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p_t) := by
      simp only [affDisc4D, h_unit, handleToEuc4, punctureSeamMap, p_t, c_j, r_j,
        euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hmem_tor : torusThickMap (S.seamParam j u_t).1.1.1 (S.seamParam j u_t).1.2.1 0 ∈
        modelPuncturedTorus4D := by
      refine ⟨(((S.seamParam j u_t).1.1, (S.seamParam j u_t).1.2), ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨?_, mem_univ _⟩, rfl⟩
      have hb : ‖((S.seamParam j u_t).1.1 : Euc2) - torusBaseE0‖ ^ 2 +
          ‖((S.seamParam j u_t).1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := (S.seamParam j u_t).2
      change (1 / 16 : ℝ) ≤ _; linarith only [hb]
    dsimp only [H_seam]
    rw [hp_aff, S.seam_glue j p_t]
    exact hinvT_left _ (htor_sub_W hmem_tor)
  -- Express `S.seamParam j u` in `q`-space (`‖q‖ = 1/4`) and project radially to `w₀(q)/‖w₀(q)‖ ∈ S¹`!
  let qOfH : Euc4 → Euc2 := fun z =>
    WithLp.toLp 2 ![chordInv (torusThickInvTheta z), chordInv (torusThickInvPhi z)]
  let σ_w : ℝ → Euc2 := fun t =>
    let w := chordToZ (qOfH (H_seam (h_unit t))) - torusBaseE0
    (‖w‖⁻¹) • w
  -- Verify `qOfH (H_seam (h_unit t))` has norm `1/4`, is `C^∞`, and `σ_w` satisfies `exists_smooth_circle_diffeo_lift`!
  have hq_seam : ∀ t : ℝ,
      let u_t : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (hunit_norm t)⟩
      ‖qOfH (H_seam (h_unit t))‖ = 1 / 4 ∧
      chordS1 (qOfH (H_seam (h_unit t)) 0) = (S.seamParam j u_t).1.1.1 ∧
      chordS1 (qOfH (H_seam (h_unit t)) 1) = (S.seamParam j u_t).1.2.1 := fun t => by
    intro u_t
    have hH := hH_val t
    let θ := (S.seamParam j u_t).1.1
    let φ := (S.seamParam j u_t).1.2
    have hbd : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := (S.seamParam j u_t).2
    have hθ1 : ‖(θ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ1 : ‖(φ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hθ_sq : ‖(θ : Euc2) - torusBaseE0‖ ^ 2 = 2 * (1 - (θ : Euc2) 0) := by
      have hs := euc2_norm_sq_expand (θ : Euc2); rw [hθ1] at hs
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]; linarith only [hs]
    have hφ_sq : ‖(φ : Euc2) - torusBaseE0‖ ^ 2 = 2 * (1 - (φ : Euc2) 0) := by
      have hs := euc2_norm_sq_expand (φ : Euc2); rw [hφ1] at hs
      rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]; linarith only [hs]
    have hθ0_gt : -1 < (θ : Euc2) 0 := by
      have : 2 * (1 - (θ : Euc2) 0) ≤ 1 / 16 := by nlinarith only [hbd, hθ_sq, sq_nonneg ‖(φ : Euc2) - torusBaseE0‖]
      linarith only [this]
    have hφ0_gt : -1 < (φ : Euc2) 0 := by
      have : 2 * (1 - (φ : Euc2) 0) ≤ 1 / 16 := by nlinarith only [hbd, hφ_sq, sq_nonneg ‖(θ : Euc2) - torusBaseE0‖]
      linarith only [this]
    have hinv_t : torusThickInvTheta (H_seam (h_unit t)) = θ.1 := by
      rw [hH]; exact (torusThickInv_leftInverse hθ1 hφ1 (by simp)).1
    have hinv_p : torusThickInvPhi (H_seam (h_unit t)) = φ.1 := by
      rw [hH]; exact (torusThickInv_leftInverse hθ1 hφ1 (by simp)).2.1
    have hc1 : chordS1 (qOfH (H_seam (h_unit t)) 0) = θ.1 := by
      simp only [qOfH, Matrix.cons_val_zero, hinv_t]; exact chordS1_chordInv hθ1 hθ0_gt
    have hc2 : chordS1 (qOfH (H_seam (h_unit t)) 1) = φ.1 := by
      simp only [qOfH, Matrix.cons_val_one, Matrix.cons_val_zero, hinv_p]; exact chordS1_chordInv hφ1 hφ0_gt
    have hq_sq : ‖qOfH (H_seam (h_unit t))‖ ^ 2 = 1 / 16 := by
      rw [euc2_norm_sq_expand]
      have h0sq : qOfH (H_seam (h_unit t)) 0 ^ 2 = 2 * (1 - (θ : Euc2) 0) := by
        simp only [qOfH, Matrix.cons_val_zero, hinv_t, chordInv]
        have hs := euc2_norm_sq_expand (θ : Euc2); rw [hθ1] at hs
        have hpos : 0 < (1 + (θ : Euc2) 0) / 2 := by linarith only [hθ0_gt]
        rw [div_pow, Real.sq_sqrt hpos.le]
        have h1 : (θ : Euc2) 1 ^ 2 = (1 - (θ : Euc2) 0) * (1 + (θ : Euc2) 0) := by nlinarith only [hs]
        rw [h1]; field_simp [show (1 : ℝ) + (θ : Euc2) 0 ≠ 0 by linarith only [hθ0_gt]]
      have h1sq : qOfH (H_seam (h_unit t)) 1 ^ 2 = 2 * (1 - (φ : Euc2) 0) := by
        simp only [qOfH, Matrix.cons_val_one, Matrix.cons_val_zero, hinv_p, chordInv]
        have hs := euc2_norm_sq_expand (φ : Euc2); rw [hφ1] at hs
        have hpos : 0 < (1 + (φ : Euc2) 0) / 2 := by linarith only [hφ0_gt]
        rw [div_pow, Real.sq_sqrt hpos.le]
        have h1 : (φ : Euc2) 1 ^ 2 = (1 - (φ : Euc2) 0) * (1 + (φ : Euc2) 0) := by nlinarith only [hs]
        rw [h1]; field_simp [show (1 : ℝ) + (φ : Euc2) 0 ≠ 0 by linarith only [hφ0_gt]]
      linarith only [h0sq, h1sq, hθ_sq, hφ_sq, hbd]
    exact ⟨by nlinarith only [hq_sq, norm_nonneg (qOfH (H_seam (h_unit t)))], hc1, hc2⟩
  -- Helper: every `punctureSeamMap` point lies in `puncturedDiscBase`!
  have hpunct_mem : ∀ (p : attachingRegion),
      punctureSeamMap S.toThickened.genus S.genus_pos j p ∈
        puncturedDiscBase S.toThickened.genus S.genus_pos := fun p l => by
    by_cases hlj : l = j
    · subst hlj
      change punctureRadius S.toThickened.genus ≤ ‖(c_j + r_j • p.1.1.1) - c_j‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    · have hg_pos : (0 : ℝ) < (S.toThickened.genus : ℝ) := Nat.cast_pos.mpr (by omega)
      have hneN : j.1 ≠ l.1 := fun h => hlj (Fin.ext h).symm
      have hdist_centers : 1 / (4 * (S.toThickened.genus : ℝ)) ≤
          ‖punctureCenter S.toThickened.genus j - punctureCenter S.toThickened.genus l‖ := by
        have h0 : |(punctureCenter S.toThickened.genus j - punctureCenter S.toThickened.genus l) 0| ≤
            ‖punctureCenter S.toThickened.genus j - punctureCenter S.toThickened.genus l‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ (0 : Fin 2)
        have hdiff0 : (punctureCenter S.toThickened.genus j - punctureCenter S.toThickened.genus l) 0 =
            ((j.1 : ℝ) - (l.1 : ℝ)) / (4 * (S.toThickened.genus : ℝ)) := by
          simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; ring
        rw [hdiff0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (S.toThickened.genus : ℝ) by positivity)] at h0
        have hge1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (l.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hneN with hlt | hgt
          · have : (j.1 : ℝ) + 1 ≤ (l.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith only [this])]; linarith only [this]
          · have : (l.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith only [this])]; linarith only [this]
        have hdiv : 1 / (4 * (S.toThickened.genus : ℝ)) ≤ |(j.1 : ℝ) - (l.1 : ℝ)| / (4 * (S.toThickened.genus : ℝ)) :=
          div_le_div_of_nonneg_right hge1 (by positivity)
        linarith only [h0, hdiv]
      have htri : ‖punctureCenter S.toThickened.genus j - punctureCenter S.toThickened.genus l‖ ≤
          ‖(c_j + r_j • p.1.1.1) - punctureCenter S.toThickened.genus l‖ + ‖r_j • p.1.1.1‖ := by
        have hEq : punctureCenter S.toThickened.genus j - punctureCenter S.toThickened.genus l =
            ((c_j + r_j • p.1.1.1) - punctureCenter S.toThickened.genus l) - r_j • p.1.1.1 := by
          dsimp only [c_j]; abel
        rw [hEq]; exact norm_sub_le _ _
      have hrp : ‖r_j • p.1.1.1‖ = r_j := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrj_pos, mem_sphere_zero_iff_norm.mp p.2, mul_one]
      have h4r : 4 * r_j = 1 / (4 * (S.toThickened.genus : ℝ)) := by
        dsimp only [r_j, punctureRadius]; field_simp [hg_pos.ne']; ring
      change r_j ≤ ‖(c_j + r_j • p.1.1.1) - punctureCenter S.toThickened.genus l‖
      linarith only [hdist_centers, htri, hrp, h4r, hrj_pos]
  -- Smoothness, unit norm, periodicity, non-vanishing derivative, injectivity, surjectivity of `σ_q`!
  have hq_cd_at : ∀ t : ℝ, ContDiffAt ℝ ∞ (fun s => qOfH (H_seam (h_unit s))) t := fun t => by
    let u_t : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (hunit_norm t)⟩
    let p_t : attachingRegion := ⟨(⟨u_t.1, mem_closedBall_zero_iff.mpr (hunit_norm t).le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), u_t.2⟩
    have haff_mem : affDisc4D c_j r_j (h_unit t) ∈ S.baseOpenDom := by
      apply S.base_subset_dom
      refine ⟨punctureSeamMap S.toThickened.genus S.genus_pos j p_t, hpunct_mem p_t, ?_⟩
      simp only [affDisc4D, h_unit, handleToEuc4, punctureSeamMap, p_t, c_j, r_j,
        euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hbase_mem_V : S.baseMap (affDisc4D c_j r_j (h_unit t)) ∈ S.torusMap j '' W_tor := by
      have hp_aff : affDisc4D c_j r_j (h_unit t) =
          handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p_t) := by
        simp only [affDisc4D, h_unit, handleToEuc4, punctureSeamMap, p_t, c_j, r_j,
          euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hp_aff, S.seam_glue j p_t]
      refine ⟨torusThickMap (S.seamParam j u_t).1.1.1 (S.seamParam j u_t).1.2.1 0, htor_sub_W ?_, rfl⟩
      refine ⟨(((S.seamParam j u_t).1.1, (S.seamParam j u_t).1.2), ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨?_, mem_univ _⟩, rfl⟩
      have hb : ‖((S.seamParam j u_t).1.1 : Euc2) - torusBaseE0‖ ^ 2 +
          ‖((S.seamParam j u_t).1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := (S.seamParam j u_t).2
      change (1 / 16 : ℝ) ≤ _; linarith only [hb]
    have hH_at : ContDiffAt ℝ ∞ H_seam (h_unit t) :=
      contMDiffAt_iff_contDiffAt.mp
        ((hinvT_cd.contMDiffAt (hVtor_open.mem_nhds hbase_mem_V)).comp (h_unit t)
          (((S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds haff_mem)).comp (h_unit t)
            (contDiff_affDisc4D c_j r_j).contMDiff.contMDiffAt)))
    have hunit_cd : ContDiff ℝ ∞ h_unit := by
      unfold h_unit
      refine euc2ProdToEuc4CLM.contDiff.comp (ContDiff.prodMk ?_ contDiff_const)
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin
    have hH_t_dom : H_seam (h_unit t) ∈ torusThickOpenDom := by
      rw [hH_val t]
      exact torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp (S.seamParam j u_t).1.1.2)
        (mem_sphere_zero_iff_norm.mp (S.seamParam j u_t).1.2.2) (by simp)
    have hθ_gt : -1 < torusThickInvTheta (H_seam (h_unit t)) 0 := by
      have h1 := (hq_seam t).2.1
      have h2 := (hq_seam t).1
      have hq0 : |qOfH (H_seam (h_unit t)) 0| ≤ 1 / 4 := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ (0 : Fin 2)).trans h2.le
      have hinv_t : torusThickInvTheta (H_seam (h_unit t)) = (S.seamParam j u_t).1.1.1 := by
        rw [hH_val t]
        exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp (S.seamParam j u_t).1.1.2)
          (mem_sphere_zero_iff_norm.mp (S.seamParam j u_t).1.2.2) (by simp)).1
      rw [hinv_t, ← h1]
      simp only [chordS1, Matrix.cons_val_zero]
      have hsq : qOfH (H_seam (h_unit t)) 0 ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]; nlinarith only [hq0, abs_nonneg (qOfH (H_seam (h_unit t)) 0)]
      linarith only [hsq]
    have hφ_gt : -1 < torusThickInvPhi (H_seam (h_unit t)) 0 := by
      have h1 := (hq_seam t).2.2
      have h2 := (hq_seam t).1
      have hq1 : |qOfH (H_seam (h_unit t)) 1| ≤ 1 / 4 := by
        rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ (1 : Fin 2)).trans h2.le
      have hinv_p : torusThickInvPhi (H_seam (h_unit t)) = (S.seamParam j u_t).1.2.1 := by
        rw [hH_val t]
        exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp (S.seamParam j u_t).1.1.2)
          (mem_sphere_zero_iff_norm.mp (S.seamParam j u_t).1.2.2) (by simp)).2.1
      rw [hinv_p, ← h1]
      simp only [chordS1, Matrix.cons_val_zero]
      have hsq : qOfH (H_seam (h_unit t)) 1 ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs]; nlinarith only [hq1, abs_nonneg (qOfH (H_seam (h_unit t)) 1)]
      linarith only [hsq]
    have hqOfH_at : ContDiffAt ℝ ∞ qOfH (H_seam (h_unit t)) := by
      unfold qOfH
      have ht_at : ContDiffAt ℝ ∞ torusThickInvTheta (H_seam (h_unit t)) :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hH_t_dom)
      have hp_at : ContDiffAt ℝ ∞ torusThickInvPhi (H_seam (h_unit t)) :=
        (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn contDiffOn_torusThickInv)).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hH_t_dom)
      have hopen0 : IsOpen {θ : Euc2 | -1 < θ 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiffOn_chordInv.contDiffAt (hopen0.mem_nhds hθ_gt)).comp _ ht_at
      · exact (contDiffOn_chordInv.contDiffAt (hopen0.mem_nhds hφ_gt)).comp _ hp_at
    exact (hqOfH_at.comp (h_unit t) hH_at).comp t hunit_cd.contDiffAt
  -- Use `q_fn t := qOfH (H_seam (h_unit t))` (`‖q_fn t‖ = 1/4`, `σ_q t := 4 • q_fn t` on `S¹`)!
  -- WAIT: Lifting `σ_q t = 4 • q_fn t` FIRST gives `α_q(t)` with `q_fn t = (1/4) • (cos α_q t, sin α_q t)`!
  -- And then `ψ ↦ (chordToZ ((1/4) • (cos ψ, sin ψ)) - e₀) / ‖...‖` is ONE FIXED concrete `S¹`-diffeomorphism
  -- independent of `S` — whose lift we apply directly!
  let σ_q : ℝ → Euc2 := fun t => (4 : ℝ) • qOfH (H_seam (h_unit t))
  have hσq_cd : ContDiff ℝ ∞ σ_q := contDiff_iff_contDiffAt.mpr fun t =>
    (contDiffAt_const (c := (4 : ℝ))).smul (hq_cd_at t)
  have hσq_unit : ∀ t : ℝ, ‖σ_q t‖ = 1 := fun t => by
    dsimp only [σ_q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4), (hq_seam t).1]
    norm_num
  have hσq_per : ∀ t : ℝ, σ_q (t + 2 * Real.pi) = σ_q t := fun t => by
    have hu : h_unit (t + 2 * Real.pi) = h_unit t := by
      dsimp only [h_unit]; congr 1; apply Prod.ext
      · ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
      · rfl
    dsimp only [σ_q]; rw [hu]
  -- Non-vanishing derivative of `σ_q`: `H_seam` has bijective `fderiv` at `h_unit t` and
  -- `H_seam (h_unit s) = torusChordMap (euc2ProdToEuc4 ((1/4) • σ_q s, 0))`!
  have hσq_imm : ∀ t : ℝ, deriv σ_q t ≠ 0 := fun t h0 => by
    have hH_eq : ∀ s : ℝ, H_seam (h_unit s) = torusChordMap (euc2ProdToEuc4 ((1 / 4 : ℝ) • σ_q s, 0)) := fun s => by
      have h1 := (hq_seam s).2.1
      have h2 := (hq_seam s).2.2
      rw [hH_val s]
      unfold torusChordMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, σ_q, smul_smul]
      norm_num
      rw [h1, h2]
    have htc_at : ContDiffAt ℝ ∞ (fun q : Euc2 => torusChordMap (euc2ProdToEuc4 (q, 0))) ((1 / 4 : ℝ) • σ_q t) := by
      have hq_norm : ‖(1 / 4 : ℝ) • σ_q t‖ = 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hσq_unit t, mul_one]
      have hq0 : |((1 / 4 : ℝ) • σ_q t) 0| < 2 := by
        have h := PiLp.norm_apply_le ((1 / 4 : ℝ) • σ_q t) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; linarith only [h, hq_norm]
      have hq1 : |((1 / 4 : ℝ) • σ_q t) 1| < 2 := by
        have h := PiLp.norm_apply_le ((1 / 4 : ℝ) • σ_q t) (1 : Fin 2)
        rw [Real.norm_eq_abs] at h; linarith only [h, hq_norm]
      unfold torusChordMap torusThickMap
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, mul_zero, add_zero, one_smul]
      have hc0 : ContDiffAt ℝ ∞ (fun q : Euc2 => chordS1 (q 0)) ((1 / 4 : ℝ) • σ_q t) :=
        ContDiffAt.comp ((1 / 4 : ℝ) • σ_q t) (g := chordS1) (f := fun q : Euc2 => q 0)
          (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hq0)))
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
      have hc1 : ContDiffAt ℝ ∞ (fun q : Euc2 => chordS1 (q 1)) ((1 / 4 : ℝ) • σ_q t) :=
        ContDiffAt.comp ((1 / 4 : ℝ) • σ_q t) (g := chordS1) (f := fun q : Euc2 => q 1)
          (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hq1)))
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _ (hc0.prodMk hc1)
    have hd_zero : HasDerivAt (fun s => H_seam (h_unit s)) 0 t := by
      rw [show (fun s => H_seam (h_unit s)) =
          (fun q : Euc2 => torusChordMap (euc2ProdToEuc4 (q, 0))) ∘ (fun s => (1 / 4 : ℝ) • σ_q s) from funext hH_eq]
      have hinner : HasDerivAt (fun s => (1 / 4 : ℝ) • σ_q s) 0 t := by
        have := ((hσq_cd.differentiable (by simp) t).hasDerivAt).const_smul (1 / 4 : ℝ)
        rw [h0, smul_zero] at this; exact this
      have := (htc_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hinner
      simpa only [map_zero] using this
    -- Meanwhile, `fderiv H_seam (h_unit t)` is BIJECTIVE and `deriv h_unit t ≠ 0`!
    let u_t : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (hunit_norm t)⟩
    let p_t : attachingRegion := ⟨(⟨u_t.1, mem_closedBall_zero_iff.mpr (hunit_norm t).le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), u_t.2⟩
    have hp_aff : affDisc4D c_j r_j (h_unit t) =
        handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p_t) := by
      simp only [affDisc4D, h_unit, handleToEuc4, punctureSeamMap, p_t, c_j, r_j,
        euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have haff_mem : affDisc4D c_j r_j (h_unit t) ∈ S.baseOpenDom :=
      S.base_subset_dom ⟨punctureSeamMap S.toThickened.genus S.genus_pos j p_t, hpunct_mem p_t, hp_aff.symm⟩
    have hbase_mem_V : S.baseMap (affDisc4D c_j r_j (h_unit t)) ∈ S.torusMap j '' W_tor := by
      rw [hp_aff, S.seam_glue j p_t]
      refine ⟨torusThickMap (S.seamParam j u_t).1.1.1 (S.seamParam j u_t).1.2.1 0, htor_sub_W ?_, rfl⟩
      refine ⟨(((S.seamParam j u_t).1.1, (S.seamParam j u_t).1.2), ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨?_, mem_univ _⟩, rfl⟩
      have hb : ‖((S.seamParam j u_t).1.1 : Euc2) - torusBaseE0‖ ^ 2 +
          ‖((S.seamParam j u_t).1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := (S.seamParam j u_t).2
      change (1 / 16 : ℝ) ≤ _; linarith only [hb]
    have hH_at : ContDiffAt ℝ ∞ H_seam (h_unit t) :=
      contMDiffAt_iff_contDiffAt.mp
        ((hinvT_cd.contMDiffAt (hVtor_open.mem_nhds hbase_mem_V)).comp (h_unit t)
          (((S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds haff_mem)).comp (h_unit t)
            (contDiff_affDisc4D c_j r_j).contMDiff.contMDiffAt)))
    have hunit_d : HasDerivAt h_unit (euc2ProdToEuc4 (WithLp.toLp 2 ![-Real.sin t, Real.cos t], 0)) t := by
      have h1 : HasDerivAt (fun s => (WithLp.toLp 2 ![Real.cos s, Real.sin s] : Euc2))
          (WithLp.toLp 2 ![-Real.sin t, Real.cos t]) t := by
        have hpi : HasDerivAt (fun s => fun i : Fin 2 => ![Real.cos s, Real.sin s] i)
            (fun i : Fin 2 => ![-Real.sin t, Real.cos t] i) t := by
          refine hasDerivAt_pi.mpr fun i => ?_
          fin_cases i
          · exact Real.hasDerivAt_cos t
          · exact Real.hasDerivAt_sin t
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt t (h1.prodMk (hasDerivAt_const t (0 : Euc2)))
    have hd_chain := (hH_at.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hunit_d
    have hfd_eq0 : fderiv ℝ H_seam (h_unit t) (euc2ProdToEuc4 (WithLp.toLp 2 ![-Real.sin t, Real.cos t], 0)) = 0 :=
      hd_chain.unique hd_zero
    -- Since `S.torusMap j ∘ H_seam = S.baseMap ∘ affDisc4D` near `h_unit t`, `fderiv H_seam` is injective!
    let e := chartAt Euc4 (S.baseMap (affDisc4D c_j r_j (h_unit t)))
    have htor_eq_ev : (e ∘ S.torusMap j ∘ H_seam) =ᶠ[𝓝 (h_unit t)] (e ∘ S.baseMap ∘ affDisc4D c_j r_j) := by
      have hcont : ContinuousAt (fun z => S.baseMap (affDisc4D c_j r_j z)) (h_unit t) :=
        (S.contMDiffOn_baseMap.continuousOn.continuousAt (S.isOpen_baseOpenDom.mem_nhds haff_mem)).comp
          (contDiff_affDisc4D c_j r_j).continuous.continuousAt
      exact (hcont.eventually (hVtor_open.mem_nhds hbase_mem_V)).mono fun z hz => by
        change e (S.torusMap j (invT (S.baseMap (affDisc4D c_j r_j z)))) = _
        rw [hinvT_right _ hz]; rfl
    have htor_at : ContDiffAt ℝ ∞ (e ∘ S.torusMap j) (H_seam (h_unit t)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (by
            have hEq : S.torusMap j (H_seam (h_unit t)) = S.baseMap (affDisc4D c_j r_j (h_unit t)) :=
              hinvT_right _ hbase_mem_V
            rw [hEq]; exact mem_chart_source Euc4 _))).comp (H_seam (h_unit t))
          ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds
            (hW_sub_dom (by
              have hEq : S.torusMap j (H_seam (h_unit t)) = S.baseMap (affDisc4D c_j r_j (h_unit t)) :=
                hinvT_right _ hbase_mem_V
              rcases hbase_mem_V with ⟨w, hw, hwEq⟩
              have : H_seam (h_unit t) = w := by dsimp only [H_seam]; rw [← hwEq]; exact hinvT_left w hw
              rwa [this])))))
    have hba_at : ContDiffAt ℝ ∞ (e ∘ S.baseMap) (affDisc4D c_j r_j (h_unit t)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (affDisc4D c_j r_j (h_unit t))
          (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds haff_mem)))
    have hcomp_eq : fderiv ℝ (e ∘ S.torusMap j ∘ H_seam) (h_unit t) =
        fderiv ℝ (e ∘ S.baseMap ∘ affDisc4D c_j r_j) (h_unit t) := htor_eq_ev.fderiv_eq
    have hLHS : fderiv ℝ ((e ∘ S.torusMap j) ∘ H_seam) (h_unit t) =
        (fderiv ℝ (e ∘ S.torusMap j) (H_seam (h_unit t))).comp (fderiv ℝ H_seam (h_unit t)) :=
      fderiv_comp (h_unit t) (htor_at.differentiableAt (by simp)) (hH_at.differentiableAt (by simp))
    have hRHS : fderiv ℝ ((e ∘ S.baseMap) ∘ affDisc4D c_j r_j) (h_unit t) =
        (fderiv ℝ (e ∘ S.baseMap) (affDisc4D c_j r_j (h_unit t))).comp (fderiv ℝ (affDisc4D c_j r_j) (h_unit t)) :=
      fderiv_comp (h_unit t) (hba_at.differentiableAt (by simp))
        ((contDiff_affDisc4D c_j r_j).differentiable (by simp) (h_unit t))
    have hbij_rhs : Function.Bijective (fderiv ℝ (e ∘ S.baseMap ∘ affDisc4D c_j r_j) (h_unit t)) := by
      change Function.Bijective (fderiv ℝ ((e ∘ S.baseMap) ∘ affDisc4D c_j r_j) (h_unit t))
      rw [hRHS]
      exact (S.bij_fderiv_baseMap _ haff_mem).comp (affDisc4D_bijective_fderiv c_j hrj_pos.ne' (h_unit t))
    have hvec_zero : fderiv ℝ (e ∘ S.baseMap ∘ affDisc4D c_j r_j) (h_unit t)
        (euc2ProdToEuc4 (WithLp.toLp 2 ![-Real.sin t, Real.cos t], 0)) = 0 := by
      rw [← hcomp_eq]
      change (fderiv ℝ ((e ∘ S.torusMap j) ∘ H_seam) (h_unit t)) _ = 0
      rw [hLHS, ContinuousLinearMap.comp_apply, hfd_eq0, map_zero]
    have hv0 : euc2ProdToEuc4 (WithLp.toLp 2 ![-Real.sin t, Real.cos t], 0) = 0 :=
      hbij_rhs.1 (hvec_zero.trans (map_zero _).symm)
    have hsq1 : (-Real.sin t) ^ 2 + Real.cos t ^ 2 = 0 := by
      have hv0' := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hv0
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0'
      have h0 := congrArg (fun v : Euc2 => v 0) hv0'
      have h1 := congrArg (fun v : Euc2 => v 1) hv0'
      have hz0 : (euc4ToEuc2Prod (0 : Euc4)).1 0 = 0 := rfl
      have hz1 : (euc4ToEuc2Prod (0 : Euc4)).1 1 = 0 := rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hz0, hz1] at h0 h1
      rw [h0, h1]; norm_num
    linarith only [hsq1, Real.sin_sq_add_cos_sq t]
  have hσq_inj : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < 2 * Real.pi → 0 ≤ t₂ → t₂ < 2 * Real.pi →
      σ_q t₁ = σ_q t₂ → t₁ = t₂ := fun t₁ t₂ h10 h1p h20 h2p hEq => by
    have hqEq : qOfH (H_seam (h_unit t₁)) = qOfH (H_seam (h_unit t₂)) :=
      smul_right_injective Euc2 (by norm_num : (4 : ℝ) ≠ 0) hEq
    let u₁ : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos t₁, Real.sin t₁], mem_sphere_zero_iff_norm.mpr (hunit_norm t₁)⟩
    let u₂ : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos t₂, Real.sin t₂], mem_sphere_zero_iff_norm.mpr (hunit_norm t₂)⟩
    have hsp : S.seamParam j u₁ = S.seamParam j u₂ := by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; rw [← (hq_seam t₁).2.1, ← (hq_seam t₂).2.1, hqEq]
      · apply Subtype.ext; rw [← (hq_seam t₁).2.2, ← (hq_seam t₂).2.2, hqEq]
    have huEq : u₁ = u₂ := (S.seamParam j).injective hsp
    have hcos : Real.cos t₁ = Real.cos t₂ := congrArg (fun u : BoundaryS1 => (u : Euc2) 0) huEq
    have hsin : Real.sin t₁ = Real.sin t₂ := congrArg (fun u : BoundaryS1 => (u : Euc2) 1) huEq
    have hdiff : Real.cos (t₁ - t₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq t₂
    by_contra hne
    have habs_pos : 0 < |t₁ - t₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have habs_lt : |t₁ - t₂| < 2 * Real.pi := abs_lt.mpr ⟨by linarith only [h10, h2p], by linarith only [h1p, h20]⟩
    have hcos_abs : Real.cos |t₁ - t₂| = 1 := by
      rcases le_total 0 (t₁ - t₂) with h | h
      · rw [abs_of_nonneg h]; exact hdiff
      · rw [abs_of_nonpos h, Real.cos_neg]; exact hdiff
    have hlt1 : Real.cos |t₁ - t₂| < 1 := by
      rcases le_or_gt |t₁ - t₂| Real.pi with hle | hgt
      · have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨habs_pos.le, hle⟩ habs_pos
        simpa only [Real.cos_zero] using this
      · have hsub : 2 * Real.pi - |t₁ - t₂| ∈ Set.Icc 0 Real.pi := ⟨by linarith only [habs_lt], by linarith only [hgt]⟩
        have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) hsub (by linarith only [habs_lt])
        rw [Real.cos_two_pi_sub, Real.cos_zero] at this; exact this
    linarith only [hcos_abs, hlt1]
  have hσq_surj : ∀ u : Euc2, ‖u‖ = 1 → ∃ t : ℝ, 0 ≤ t ∧ t < 2 * Real.pi ∧ σ_q t = u := fun u hu => by
    let q : Euc2 := (1 / 4 : ℝ) • u
    have hq_norm : ‖q‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), hu, mul_one]
    have hq0 : |q 0| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_norm.le
    have hq1 : |q 1| ≤ 1 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_norm.le
    let pt : torusPuncturedBdry :=
      ⟨(⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by linarith only [hq0]))⟩,
        ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by linarith only [hq1]))⟩), by
        change ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2 = 1 / 16
        rw [norm_sq_chordS1_sub_e0 (by linarith only [hq0]), norm_sq_chordS1_sub_e0 (by linarith only [hq1]),
          ← euc2_norm_sq_expand, hq_norm]; norm_num⟩
    let v_u : BoundaryS1 := (S.seamParam j).symm pt
    let zc : ℂ := ⟨v_u.1 0, v_u.1 1⟩
    have hzc_norm : ‖zc‖ = 1 := by
      have h1 : ‖zc‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h0 := euc2_norm_sq_expand v_u.1; rw [mem_sphere_zero_iff_norm.mp v_u.2] at h0
        dsimp only [zc]; nlinarith only [h0]
      nlinarith only [h1, norm_nonneg zc]
    let t_raw : ℝ := Complex.arg zc
    let t : ℝ := if 0 ≤ t_raw then t_raw else t_raw + 2 * Real.pi
    have ht0 : 0 ≤ t := by
      dsimp only [t, t_raw]; split_ifs with h
      · exact h
      · linarith only [Complex.neg_pi_lt_arg zc, Real.pi_pos]
    have ht2pi : t < 2 * Real.pi := by
      dsimp only [t]; split_ifs with h
      · linarith only [Complex.arg_le_pi zc, Real.pi_pos]
      · linarith only [not_le.mp h]
    have hcos_t : Real.cos t = v_u.1 0 := by
      have hne : zc ≠ 0 := fun h => by rw [h, norm_zero] at hzc_norm; norm_num at hzc_norm
      have hc := Complex.cos_arg hne
      simp only [hzc_norm, div_one] at hc
      dsimp only [t]; split_ifs
      · exact hc
      · rw [Real.cos_add_two_pi]; exact hc
    have hsin_t : Real.sin t = v_u.1 1 := by
      have hs := Complex.sin_arg zc
      simp only [hzc_norm, div_one] at hs
      dsimp only [t]; split_ifs
      · exact hs
      · rw [Real.sin_add_two_pi]; exact hs
    refine ⟨t, ht0, ht2pi, ?_⟩
    have hu_eq : (⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (hunit_norm t)⟩ : BoundaryS1) = v_u := by
      apply Subtype.ext; ext i; fin_cases i
      · exact hcos_t
      · exact hsin_t
    have hsp : S.seamParam j ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], mem_sphere_zero_iff_norm.mpr (hunit_norm t)⟩ = pt := by
      rw [hu_eq]; exact (S.seamParam j).apply_symm_apply pt
    have hq_eq : qOfH (H_seam (h_unit t)) = q := by
      have h1 := (hq_seam t).2.1; have h2 := (hq_seam t).2.2
      rw [hsp] at h1 h2
      have hq_t_norm := (hq_seam t).1
      have hqt0 : |qOfH (H_seam (h_unit t)) 0| < 2 := by
        have h := PiLp.norm_apply_le (qOfH (H_seam (h_unit t))) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; linarith only [h, hq_t_norm]
      have hqt1 : |qOfH (H_seam (h_unit t)) 1| < 2 := by
        have h := PiLp.norm_apply_le (qOfH (H_seam (h_unit t))) (1 : Fin 2)
        rw [Real.norm_eq_abs] at h; linarith only [h, hq_t_norm]
      ext i; fin_cases i
      · have := congrArg chordInv h1
        rw [chordInv_chordS1 hqt0, chordInv_chordS1 (by linarith only [hq0])] at this; exact this
      · have := congrArg chordInv h2
        rw [chordInv_chordS1 hqt1, chordInv_chordS1 (by linarith only [hq1])] at this; exact this
    dsimp only [σ_q]; rw [hq_eq]; dsimp only [q]; rw [smul_smul]; norm_num
  -- Step 3: Lift `σ_q` via `exists_smooth_circle_diffeo_lift` to `α_q : ℝ → ℝ` with sign `ε_q = ±1`!
  obtain ⟨α_q, ε_q, hεq, hαq_cd, hαq_val, hαq_per, hαq_pos⟩ :=
    exists_smooth_circle_diffeo_lift hσq_cd hσq_per hσq_unit hσq_imm hσq_inj hσq_surj
  -- Step 4: Build the 2D polar collar `Z_cart` via `exists_torus_polar_collar_2d` and compose with `torusPolar4D`!
  let U_u : Set Euc2 := {u : Euc2 | 1 / 2 < ‖u‖ ∧ ‖u‖ < 11 / 10}
  have hUu_open : IsOpen U_u :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨Z_cart, hZ_cd, hZ_bij, hZ_inj, hZ_norm, hZ_outer, hZ_inner, hZ_punct⟩ :=
    exists_torus_polar_collar_2d α_q ε_q hεq hαq_cd hαq_per hαq_pos
  let U_pol : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
    ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let torusPolarInv4D : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((1 + chordInv (torusThickInvPhi w)) • torusThickInvTheta w, torusThickInvV w)
  obtain ⟨hUpol_open, hUpol_cd, hpol_leftInv, hpol_bij⟩ := torusPolar4D_diffeo_data
  let U_col : Set Euc4 := {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 11 / 10 ∧
    ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let liftZ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Z_cart (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F_col : Euc4 → Euc4 := fun z => torusPolar4D (liftZ z)
  have hUcol_open : IsOpen U_col :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hliftZ_cd : ContDiffOn ℝ ∞ liftZ U_col :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((hZ_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => ⟨(by exact hz.1), (by exact hz.2.1)⟩).prodMk
        euc4SndCLM.contDiff.contDiffOn)
  have hliftZ_mem_Upol : ∀ z ∈ U_col, liftZ z ∈ U_pol := fun z hz => by
    have hbn := hZ_norm (euc4ToEuc2Prod z).1 ⟨hz.1, hz.2.1⟩
    change 1 / 2 < ‖(euc4ToEuc2Prod (liftZ z)).1‖ ∧ ‖(euc4ToEuc2Prod (liftZ z)).1‖ < 3 / 2 ∧
      ‖(euc4ToEuc2Prod (liftZ z)).2‖ < 3 / 2
    simp only [liftZ, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hbn.2.1, hbn.2.2, hz.2.2⟩
  have hliftZ_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ liftZ z) := fun z hz => by
    have hcdZ := hZ_cd.contDiffAt (hUu_open.mem_nhds ⟨hz.1, hz.2.1⟩)
    have hfd : HasFDerivAt liftZ
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ Z_cart (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z
        (((hcdZ.differentiableAt (by simp)).hasFDerivAt.comp z euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
    rw [hfd.fderiv]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ Z_cart (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) := fun a b hab => by
      have h1 := congrArg euc4ToEuc2Prod hab
      change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ Z_cart (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod a).1,
          (euc4ToEuc2Prod a).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ Z_cart (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod b).1,
          (euc4ToEuc2Prod b).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hfst : (euc4ToEuc2Prod a).1 = (euc4ToEuc2Prod b).1 :=
        (hZ_bij _ ⟨hz.1, hz.2.1⟩).1 (Prod.mk.inj h1).1
      have hsnd : (euc4ToEuc2Prod a).2 = (euc4ToEuc2Prod b).2 := (Prod.mk.inj h1).2
      have := congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod, euc2ProdToEuc4_euc4ToEuc2Prod] at this
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨ε_q, U_col, F_col, hεq, hUcol_open,
    fun z hz => ⟨by linarith only [hz.1], by linarith only [hz.2.1], by linarith only [hz.2.2]⟩,
    hUpol_cd.comp hliftZ_cd hliftZ_mem_Upol,
    fun z hz => by
      change Function.Bijective (fderiv ℝ (torusPolar4D ∘ liftZ) z)
      rw [fderiv_comp z
        ((hUpol_cd.contDiffAt (hUpol_open.mem_nhds (hliftZ_mem_Upol z hz))).differentiableAt (by simp))
        ((hliftZ_cd.contDiffAt (hUcol_open.mem_nhds hz)).differentiableAt (by simp))]
      exact (hpol_bij (liftZ z) (hliftZ_mem_Upol z hz)).comp (hliftZ_bij z hz),
    fun z₁ hz₁ z₂ hz₂ hEq => by
      have hm1 := hliftZ_mem_Upol z₁ ⟨by linarith only [hz₁.1], by linarith only [hz₁.2.1], by linarith only [hz₁.2.2]⟩
      have hm2 := hliftZ_mem_Upol z₂ ⟨by linarith only [hz₂.1], by linarith only [hz₂.2.1], by linarith only [hz₂.2.2]⟩
      have h1 : liftZ z₁ = liftZ z₂ := by
        rw [← hpol_leftInv _ hm1, ← hpol_leftInv _ hm2]
        exact congrArg torusPolarInv4D hEq
      have hpr := congrArg euc4ToEuc2Prod h1
      simp only [liftZ, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
      have huEq := hZ_inj ⟨hz₁.1, hz₁.2.1⟩ ⟨hz₂.1, hz₂.2.1⟩ (Prod.mk.inj hpr).1
      have hvEq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := (Prod.mk.inj hpr).2
      have h2 := congrArg euc2ProdToEuc4 (Prod.ext huEq hvEq)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod, euc2ProdToEuc4_euc4ToEuc2Prod] at h2,
    fun z hz1 hz2 hv => by
      have hp := hZ_punct (euc4ToEuc2Prod z).1 hz1 hz2
      have hbn := hZ_norm (euc4ToEuc2Prod z).1 ⟨by linarith only [hz1], by linarith only [hz2]⟩
      let y := Z_cart (euc4ToEuc2Prod z).1
      have hy_pos : 0 < ‖y‖ := by linarith only [hbn.2.1]
      have hθ1 : ‖(‖y‖⁻¹) • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hφ1 : ‖chordS1 (‖y‖ - 1)‖ = 1 :=
        norm_chordS1 (abs_le.mpr ⟨by linarith only [hbn.2.1], by linarith only [hbn.2.2]⟩)
      have hFcol_val : F_col z = torusThickMap ((‖y‖⁻¹) • y) (chordS1 (‖y‖ - 1)) (euc4ToEuc2Prod z).2 := by
        dsimp only [F_col, liftZ, torusPolar4D, y]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨((⟨(‖y‖⁻¹) • y, mem_sphere_zero_iff_norm.mpr hθ1⟩,
        ⟨chordS1 (‖y‖ - 1), mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), ⟨?_, mem_univ _⟩, hFcol_val.symm⟩
      change (1 / 16 : ℝ) ≤ ‖(‖y‖⁻¹) • y - torusBaseE0‖ ^ 2 + ‖chordS1 (‖y‖ - 1) - torusBaseE0‖ ^ 2
      have hθ_sq : ‖(‖y‖⁻¹) • y - torusBaseE0‖ ^ 2 = 2 - 2 * y 0 / ‖y‖ := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand y
        field_simp [hy_pos.ne']; nlinarith only [hs]
      rw [hθ_sq, norm_sq_chordS1_sub_e0 (abs_le.mpr ⟨by linarith only [hbn.2.1], by linarith only [hbn.2.2]⟩)]
      linarith only [hp.1],
    fun z hz1 hv => by
      let u := (euc4ToEuc2Prod z).1
      let t_u : ℝ := Complex.arg ⟨u 0, u 1⟩
      have hZ_eq : Z_cart u = chordToZ (qOfH (H_seam (h_unit t_u))) := by
        rw [hZ_outer u hz1, hαq_val t_u]
        dsimp only [σ_q]; rw [smul_smul]; norm_num
      have hq_norm := (hq_seam t_u).1
      have hq0 : |qOfH (H_seam (h_unit t_u)) 0| ≤ 1 / 4 := by
        have h := PiLp.norm_apply_le (qOfH (H_seam (h_unit t_u))) (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; exact h.trans hq_norm.le
      have hq1 : |qOfH (H_seam (h_unit t_u)) 1| ≤ 1 / 4 := by
        have h := PiLp.norm_apply_le (qOfH (H_seam (h_unit t_u))) (1 : Fin 2)
        rw [Real.norm_eq_abs] at h; exact h.trans hq_norm.le
      have hFcol_eq : F_col z = torusChordMap (euc2ProdToEuc4 (qOfH (H_seam (h_unit t_u)), (euc4ToEuc2Prod z).2)) := by
        dsimp only [F_col, liftZ]; rw [hZ_eq]
        exact torusPolar4D_chordToZ (by linarith only [hq0]) (by linarith only [(abs_le.mp hq1).1])
      have hu_arg : WithLp.toLp 2 ![Real.cos t_u, Real.sin t_u] = u := by
        have hne : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := by
          intro h; have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
          have hsq : ‖u‖ ^ 2 = 0 := by rw [euc2_norm_sq_expand]; simp only [Complex.zero_re, Complex.zero_im] at h0 h1; rw [h0, h1]; norm_num
          rw [hz1] at hsq; norm_num at hsq
        have hnc : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
          have h1 : ‖(⟨u 0, u 1⟩ : ℂ)‖ ^ 2 = 1 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have h0 := euc2_norm_sq_expand u; rw [hz1] at h0; nlinarith only [h0]
          nlinarith only [h1, norm_nonneg (⟨u 0, u 1⟩ : ℂ)]
        ext i; fin_cases i
        · simpa [t_u, hnc] using Complex.cos_arg hne
        · simpa [t_u, hnc] using Complex.sin_arg (⟨u 0, u 1⟩ : ℂ)
      let p : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hz1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
      have hsp_eq : (⟨WithLp.toLp 2 ![Real.cos t_u, Real.sin t_u],
          mem_sphere_zero_iff_norm.mpr (hunit_norm t_u)⟩ : BoundaryS1) = ⟨u, p.2⟩ :=
        Subtype.ext hu_arg
      have htc_eq : torusChordMap (euc2ProdToEuc4 (qOfH (H_seam (h_unit t_u)), (euc4ToEuc2Prod z).2)) =
          torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1 (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1 := by
        unfold torusChordMap; simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [(hq_seam t_u).2.1, (hq_seam t_u).2.2, hsp_eq]
      rw [hFcol_eq, htc_eq, ← S.seam_glue j p]
      congr 1,
    fun z hz59 _ => by
      dsimp only [F_col, liftZ]; rw [hZ_inner _ hz59],
    fun z hz1 hz2 hv => by
      have hp := hZ_punct (euc4ToEuc2Prod z).1 hz1 hz2.le
      have hbn := hZ_norm (euc4ToEuc2Prod z).1 ⟨by linarith only [hz1], by linarith only [hz2]⟩
      let y := Z_cart (euc4ToEuc2Prod z).1
      have hy_pos : 0 < ‖y‖ := by linarith only [hbn.2.1]
      have hθ1 : ‖(‖y‖⁻¹) • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hφ1 : ‖chordS1 (‖y‖ - 1)‖ = 1 :=
        norm_chordS1 (abs_le.mpr ⟨by linarith only [hbn.2.1], by linarith only [hbn.2.2]⟩)
      have hFcol_val : F_col z = torusThickMap ((‖y‖⁻¹) • y) (chordS1 (‖y‖ - 1)) (euc4ToEuc2Prod z).2 := by
        dsimp only [F_col, liftZ, torusPolar4D, y]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hdom : F_col z ∈ torusThickOpenDom := hFcol_val ▸ torusThickMap_mem_openDom hθ1 hφ1 hv
      have hinv_t : torusThickInvTheta (F_col z) = (‖y‖⁻¹) • y :=
        hFcol_val ▸ (torusThickInv_leftInverse hθ1 hφ1 hv).1
      have hinv_p : torusThickInvPhi (F_col z) = chordS1 (‖y‖ - 1) :=
        hFcol_val ▸ (torusThickInv_leftInverse hθ1 hφ1 hv).2.1
      refine ⟨hdom, ?_⟩
      rw [hinv_t, hinv_p, norm_sq_chordS1_sub_e0 (abs_le.mpr ⟨by linarith only [hbn.2.1], by linarith only [hbn.2.2]⟩)]
      have hθ_sq : ‖(‖y‖⁻¹) • y - torusBaseE0‖ ^ 2 = 2 - 2 * y 0 / ‖y‖ := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand y
        field_simp [hy_pos.ne']; nlinarith only [hs]
      rw [hθ_sq]; linarith only [hp.2.1 hz2],
    fun z hz1 hz2 hv => by
      have hp := hZ_punct (euc4ToEuc2Prod z).1 hz1.le hz2
      have hbn := hZ_norm (euc4ToEuc2Prod z).1 ⟨by linarith only [hz1], by linarith only [hz2]⟩
      let y := Z_cart (euc4ToEuc2Prod z).1
      have hy_pos : 0 < ‖y‖ := by linarith only [hbn.2.1]
      have hθ1 : ‖(‖y‖⁻¹) • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hφ1 : ‖chordS1 (‖y‖ - 1)‖ = 1 :=
        norm_chordS1 (abs_le.mpr ⟨by linarith only [hbn.2.1], by linarith only [hbn.2.2]⟩)
      have hFcol_val : F_col z = torusThickMap ((‖y‖⁻¹) • y) (chordS1 (‖y‖ - 1)) (euc4ToEuc2Prod z).2 := by
        dsimp only [F_col, liftZ, torusPolar4D, y]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hdom : F_col z ∈ torusThickOpenDom := hFcol_val ▸ torusThickMap_mem_openDom hθ1 hφ1 hv
      have hinv_v : torusThickInvV (F_col z) = (euc4ToEuc2Prod z).2 :=
        hFcol_val ▸ (torusThickInv_leftInverse hθ1 hφ1 hv).2.2
      have hinv_p : torusThickInvPhi (F_col z) = chordS1 (‖y‖ - 1) :=
        hFcol_val ▸ (torusThickInv_leftInverse hθ1 hφ1 hv).2.1
      refine ⟨hdom, ?_⟩
      have hv0_le : |(euc4ToEuc2Prod z).2 0| ≤ 1 := by
        have h := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)
        rw [Real.norm_eq_abs] at h; exact h.trans hv
      have hp0_ne : 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 ≠ 0 := by linarith only [(abs_le.mp hv0_le).1]
      have hfst_eq : (1 + (1 / 4 : ℝ) * torusThickInvV (F_col z) 0)⁻¹ • (euc4ToEuc2Prod (F_col z)).1 = (‖y‖⁻¹) • y := by
        rw [hinv_v, hFcol_val]; unfold torusThickMap
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hp0_ne, one_smul]
      rw [hfst_eq, hinv_p, norm_sq_chordS1_sub_e0 (abs_le.mpr ⟨by linarith only [hbn.2.1], by linarith only [hbn.2.2]⟩)]
      have hθ_sq : ‖(‖y‖⁻¹) • y - torusBaseE0‖ ^ 2 = 2 - 2 * y 0 / ‖y‖ := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand y
        field_simp [hy_pos.ne']; nlinarith only [hs]
      rw [hθ_sq]
      have hg_id : (‖y‖ - 1) ^ 2 + ‖y‖ * (2 - 2 * y 0 / ‖y‖) = ‖y - torusBaseE0‖ ^ 2 := by
        rw [euc2_norm_sq_expand]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_zero]
        have hs := euc2_norm_sq_expand y; field_simp [hy_pos.ne']; nlinarith only [hs]
      have hy_lt : ‖y - torusBaseE0‖ < 9 / 20 := hp.2.2.2 hz1
      have hpos2 : 0 ≤ 2 - 2 * y 0 / ‖y‖ := by
        have hz0 : y 0 ≤ ‖y‖ := by
          have h := PiLp.norm_apply_le y (0 : Fin 2)
          rw [Real.norm_eq_abs] at h; exact (le_abs_self _).trans h
        have hdiv : y 0 / ‖y‖ ≤ 1 := (div_le_one hy_pos).mpr hz0
        rw [mul_div_assoc]; linarith only [hdiv]
      have hbound : (1 / 2 : ℝ) * ((‖y‖ - 1) ^ 2 + (2 - 2 * y 0 / ‖y‖)) ≤ ‖y - torusBaseE0‖ ^ 2 := by
        rw [← hg_id]; nlinarith only [hbn.2.1, hpos2, sq_nonneg (‖y‖ - 1)]
      nlinarith only [hbound, hy_lt, norm_nonneg (y - torusBaseE0)],
    fun z hz1 hz2 _ => by
      have hp := hZ_punct (euc4ToEuc2Prod z).1 hz1 hz2
      exact ⟨Z_cart (euc4ToEuc2Prod z).1, hp.2.2.1, hp.2.2.2, rfl⟩⟩

end TorusPolarAndSeamCollar

end Poincare4DModern.Core

end
