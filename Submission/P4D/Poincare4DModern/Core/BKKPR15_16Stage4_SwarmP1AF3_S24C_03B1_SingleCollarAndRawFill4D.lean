import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_02A_StageBCollarAndRawFill4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step B.1 — Single-Pair Smooth Collar Chart & Raw Lens Fill
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_03B1_SingleCollarAndRawFill4D`)

Public generic single-pair collar chart and raw continuous lens fill builder adapted from
the private helper `s31c_single_collar_and_raw_fill` in `S31C_02A_StageBCollarAndRawFill4D`.

Returns `ρ_hi` (`0 < ρ_hi < δ₀ / 2`) so callers (`S24C_03B2`) can set `ρ_c := ρ_hi / 2 < ρ_hi`
directly for `03D2D2.v6attack_single_step_finWhitney_4d`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff InnerProductSpace unitInterval

section SingleCollarHelpers

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def s24cStripAff (swap : Bool) (flip : Bool) (p : Euc 2) : Euc 2 :=
  if swap then
    WithLp.toLp 2 ![(p 1 + 1) / 2, if flip then -p 0 else p 0]
  else
    WithLp.toLp 2 ![(p 0 + 1) / 2, if flip then -p 1 else p 1]

private def s24cStripAffInv (swap : Bool) (flip : Bool) (q : Euc 2) : Euc 2 :=
  if swap then
    WithLp.toLp 2 ![if flip then -q 1 else q 1, 2 * q 0 - 1]
  else
    WithLp.toLp 2 ![2 * q 0 - 1, if flip then -q 1 else q 1]

private lemma s24cStripAff_contDiff (swap flip : Bool) :
    ContDiff ℝ ∞ (s24cStripAff swap flip) := by
  unfold s24cStripAff
  cases swap <;> cases flip <;>
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_) <;>
    fin_cases i
  all_goals
    first
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const).div_const 2
    | exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add contDiff_const).div_const 2
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.neg
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private lemma s24cStripAffInv_contDiff (swap flip : Bool) :
    ContDiff ℝ ∞ (s24cStripAffInv swap flip) := by
  unfold s24cStripAffInv
  cases swap <;> cases flip <;>
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_) <;>
    fin_cases i
  all_goals
    first
    | exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub contDiff_const
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg

private def s24cStripAffHomeo (swap flip : Bool) : Euc 2 ≃ₜ Euc 2 where
  toFun := s24cStripAff swap flip
  invFun := s24cStripAffInv swap flip
  left_inv := fun p => by
    cases swap <;> cases flip <;> ext i <;> fin_cases i <;>
      simp [s24cStripAff, s24cStripAffInv] <;> ring
  right_inv := fun q => by
    cases swap <;> cases flip <;> ext i <;> fin_cases i <;>
      simp [s24cStripAff, s24cStripAffInv] <;> ring
  continuous_toFun := (s24cStripAff_contDiff swap flip).continuous
  continuous_invFun := (s24cStripAffInv_contDiff swap flip).continuous

private lemma s24c_chart_diff_2d {f : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f) (x : Euc 2) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x :=
  (contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp x
        hf.contMDiffAt).differentiableAt (by simp)

private lemma s24c_homeo_bij_fderiv (φ : Euc 2 ≃ₜ Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφinv : ContDiff ℝ ∞ φ.symm) (p : Euc 2) :
    Function.Bijective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := by
  have hc := fderiv_comp p (hφinv.differentiable (by simp) (φ p)) (hφ.differentiable (by simp) p)
  have hcomp : (φ.symm : Euc 2 → Euc 2) ∘ (φ : Euc 2 → Euc 2) = id := funext φ.symm_apply_apply
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (φ : Euc 2 → Euc 2) p) := fun v₁ v₂ h => by
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hc
    have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [h1, h2, h]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 800000 in
/-- **Single-Pair Collar & Raw Lens Fill Builder**:
Given pre-routed smooth strip homeomorphisms `ΦB_raw, ΦA_raw : Euc 2 ≃ₜ Euc 2` with strip sets
`KB_set, KA_set ⊆ ball 0 (1/2)` on `B₀` (`F`-sheet) and `A₀` (`G`-sheet), normalizes the
transverse orientation sign, constructs `(ρ_hi, Φ_col)` inside `U_col` via
`exists_whitney_circle_collar_chart_4d`, builds the convex boundary homotopy `H_hom` to `D_seg`
(matching `whitneySegLoop A₀.disc.core B₀.disc.core u_pos u_neg v_pos v_neg`), and converts the
glued disc into a continuous map `f_raw : Euc 2 → M` on `parabLens2D` matching `Φ_col` on
`parabLensBdry2D`. -/
theorem s24c_single_collar_and_raw_fill
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} {b_B b_A : FramedDiskBoundary M K_obs}
    (B₀ : SmoothCap4D b_B) (A₀ : SmoothCap4D b_A)
    {v_pos v_neg u_pos u_neg : ClosedD2}
    (hv_pos_half : ‖(v_pos : Euc 2)‖ < 1 / 2) (hv_neg_half : ‖(v_neg : Euc 2)‖ < 1 / 2)
    (hu_pos_half : ‖(u_pos : Euc 2)‖ < 1 / 2) (hu_neg_half : ‖(u_neg : Euc 2)‖ < 1 / 2)
    (hmeet_pos : B₀.disc.core v_pos = A₀.disc.core u_pos)
    (hmeet_neg : B₀.disc.core v_neg = A₀.disc.core u_neg)
    (hsign_pos : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) v_pos.1 u_pos.1 = 1)
    (hsign_neg : manifoldTransverseSign4D orient
      (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) v_neg.1 u_neg.1 = -1)
    (ΦB_raw ΦA_raw : Euc 2 ≃ₜ Euc 2)
    (hΦB_cd : ContDiff ℝ ∞ ΦB_raw) (hΦB_inv : ContDiff ℝ ∞ ΦB_raw.symm)
    (hΦA_cd : ContDiff ℝ ∞ ΦA_raw) (hΦA_inv : ContDiff ℝ ∞ ΦA_raw.symm)
    (hΦB_0 : ΦB_raw (WithLp.toLp 2 ![0, 0]) = v_neg.1)
    (hΦB_1 : ΦB_raw (WithLp.toLp 2 ![1, 0]) = v_pos.1)
    (hΦA_0 : ΦA_raw (WithLp.toLp 2 ![0, 0]) = u_neg.1)
    (hΦA_1 : ΦA_raw (WithLp.toLp 2 ![1, 0]) = u_pos.1)
    {δ₀ : ℝ} (hδ₀0 : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    {KB_set KA_set : Set (Euc 2)}
    (hKB_ball : KB_set ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hKA_ball : KA_set ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hKB_strip : ∀ w : Euc 2, w 0 ∈ Set.Icc (-δ₀) (1 + δ₀) → |w 1| ≤ δ₀ → ΦB_raw w ∈ KB_set)
    (hKA_strip : ∀ w : Euc 2, w 0 ∈ Set.Icc (-δ₀) (1 + δ₀) → |w 1| ≤ δ₀ → ΦA_raw w ∈ KA_set)
    (hB_inj : Set.InjOn (discCoreMap4D B₀.disc) KB_set)
    (hA_inj : Set.InjOn (discCoreMap4D A₀.disc) KA_set)
    (hBA_only : ∀ v ∈ KB_set, ∀ u ∈ KA_set,
      discCoreMap4D B₀.disc v = discCoreMap4D A₀.disc u →
        (v = v_pos.1 ∧ u = u_pos.1) ∨ (v = v_neg.1 ∧ u = u_neg.1))
    {U_col U_fill : Set M} (hUcol_open : IsOpen U_col)
    (hαB_col : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      discCoreMap4D B₀.disc (ΦB_raw (WithLp.toLp 2 ![(s + 1) / 2, 0])) ∈ U_col)
    (hαA_col : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      discCoreMap4D A₀.disc (ΦA_raw (WithLp.toLp 2 ![(s + 1) / 2, 0])) ∈ U_col)
    (hB_half_fill : ∀ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 → B₀.disc.core v ∈ U_fill)
    (hA_half_fill : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → A₀.disc.core u ∈ U_fill)
    (D_seg : C(ClosedD2, M))
    (hDseg_bdy : ∀ z : BoundaryS1, D_seg (boundaryS1ToD2 z) =
      whitneySegLoop A₀.disc.core B₀.disc.core u_pos u_neg v_pos v_neg
        hmeet_pos.symm hmeet_neg.symm z)
    (hDseg_fill : Set.range D_seg ⊆ U_fill) :
    ∃ (φ_F φ_G : Euc 2 ≃ₜ Euc 2) (ρ_hi : ℝ) (Φ_col : Euc4 → M) (f_raw : Euc 2 → M),
      0 < ρ_hi ∧ ρ_hi < δ₀ / 2 ∧
      ContDiff ℝ ∞ φ_F ∧ ContDiff ℝ ∞ φ_F.symm ∧
      ContDiff ℝ ∞ φ_G ∧ ContDiff ℝ ∞ φ_G.symm ∧
      φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = v_pos.1 ∧
      φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = v_neg.1 ∧
      φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = u_pos.1 ∧
      φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = u_neg.1 ∧
      (∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ → φ_F (WithLp.toLp 2 ![s, t]) ∈ KB_set) ∧
      (∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ → φ_G (WithLp.toLp 2 ![t, s]) ∈ KA_set) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_hi parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_hi parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_hi parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_hi parabLensBdry4D ⊆ U_col ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_hi / 4 → |t| < ρ_hi / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          discCoreMap4D B₀.disc (φ_F (WithLp.toLp 2 ![s, t]))) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_hi / 4 → |t| < ρ_hi / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          discCoreMap4D A₀.disc (φ_G (WithLp.toLp 2 ![t, s]))) ∧
      ContinuousOn f_raw parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      f_raw '' parabLens2D ⊆ U_fill := by
  classical
  let φF_pre : Euc 2 ≃ₜ Euc 2 := (s24cStripAffHomeo false false).trans ΦB_raw
  let φ_G : Euc 2 ≃ₜ Euc 2 := (s24cStripAffHomeo true false).trans ΦA_raw
  have hφFpre_cd : ContDiff ℝ ∞ φF_pre := hΦB_cd.comp (s24cStripAff_contDiff false false)
  have hφFpre_inv : ContDiff ℝ ∞ φF_pre.symm :=
    (s24cStripAffInv_contDiff false false).comp hΦB_inv
  have hφG_cd : ContDiff ℝ ∞ φ_G := hΦA_cd.comp (s24cStripAff_contDiff true false)
  have hφG_inv : ContDiff ℝ ∞ φ_G.symm :=
    (s24cStripAffInv_contDiff true false).comp hΦA_inv
  obtain ⟨ε_B0, hεB0_pm, hdetB0⟩ := stage3_const_sign_of_regular_plane_map φF_pre hφFpre_cd
    (s24c_homeo_bij_fderiv φF_pre hφFpre_cd hφFpre_inv)
  obtain ⟨ε_A0, hεA0_pm, hdetA0⟩ := stage3_const_sign_of_regular_plane_map φ_G hφG_cd
    (s24c_homeo_bij_fderiv φ_G hφG_cd hφG_inv)
  let needFlip : Bool := decide (ε_B0 * ε_A0 = -1)
  let φ_F : Euc 2 ≃ₜ Euc 2 := (s24cStripAffHomeo false needFlip).trans ΦB_raw
  have hφF_cd : ContDiff ℝ ∞ φ_F := hΦB_cd.comp (s24cStripAff_contDiff false needFlip)
  have hφF_inv : ContDiff ℝ ∞ φ_F.symm :=
    (s24cStripAffInv_contDiff false needFlip).comp hΦB_inv
  have hφF_neg : φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = v_neg.1 := by
    change ΦB_raw (s24cStripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0])) = v_neg.1
    have h0 : s24cStripAff false needFlip (WithLp.toLp 2 ![(-1 : ℝ), 0]) =
        WithLp.toLp 2 ![(0 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [s24cStripAff]
    rw [h0]; exact hΦB_0
  have hφF_pos : φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = v_pos.1 := by
    change ΦB_raw (s24cStripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0])) = v_pos.1
    have h0 : s24cStripAff false needFlip (WithLp.toLp 2 ![(1 : ℝ), 0]) =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      cases needFlip <;> ext i <;> fin_cases i <;> norm_num [s24cStripAff]
    rw [h0]; exact hΦB_1
  have hφG_neg : φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = u_neg.1 := by
    change ΦA_raw (s24cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1])) = u_neg.1
    have h0 : s24cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), -1]) =
        WithLp.toLp 2 ![(0 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [s24cStripAff]
    rw [h0]; exact hΦA_0
  have hφG_pos : φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = u_pos.1 := by
    change ΦA_raw (s24cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1])) = u_pos.1
    have h0 : s24cStripAff true false (WithLp.toLp 2 ![(0 : ℝ), 1]) =
        WithLp.toLp 2 ![(1 : ℝ), 0] := by
      ext i; fin_cases i <;> norm_num [s24cStripAff]
    rw [h0]; exact hΦA_1
  have hStripF_mem : ∀ s t : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
      φ_F (WithLp.toLp 2 ![s, t]) ∈ KB_set := by
    intro s t hs ht
    have hs' := abs_le.mp hs
    refine hKB_strip (s24cStripAff false needFlip (WithLp.toLp 2 ![s, t])) ?_ ?_
    · cases needFlip <;> exact
        ⟨by change -δ₀ ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + δ₀; linarith⟩
    · cases needFlip
      · simpa [s24cStripAff] using ht
      · simpa [s24cStripAff, abs_neg] using ht
  have hStripG_mem : ∀ t s : ℝ, |s| ≤ 1 + δ₀ → |t| ≤ δ₀ →
      φ_G (WithLp.toLp 2 ![t, s]) ∈ KA_set := by
    intro t s hs ht
    have hs' := abs_le.mp hs
    exact hKA_strip (s24cStripAff true false (WithLp.toLp 2 ![t, s]))
      ⟨by change -δ₀ ≤ (s + 1) / 2; linarith, by change (s + 1) / 2 ≤ 1 + δ₀; linarith⟩
      (by simpa [s24cStripAff] using ht)
  let f_A : Euc4 → M := fun z =>
    B₀.disc.extMap (euc2ProdToEuc4 (φ_F (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  let f_B : Euc4 → M := fun z =>
    A₀.disc.extMap (euc2ProdToEuc4 (φ_G (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
  have hfA_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_A :=
    B₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp
        ((hφF_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hfB_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B :=
    A₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp
        ((hφG_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).contMDiff
  have hlift_bij : ∀ (ψ : Euc 2 ≃ₜ Euc 2) (hψ : ContDiff ℝ ∞ ψ) (hψi : ContDiff ℝ ∞ ψ.symm)
      (z : Euc4), Function.Bijective (fderiv ℝ (fun w : Euc4 =>
        euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)) z) := by
    intro ψ hψ hψi z
    let F : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    let G : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 (ψ.symm (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    have hF : ContDiff ℝ ∞ F :=
      euc2ProdToEuc4CLM.contDiff.comp ((hψ.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hG : ContDiff ℝ ∞ G :=
      euc2ProdToEuc4CLM.contDiff.comp ((hψi.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)
    have hc := fderiv_comp z (hG.differentiable (by simp) (F z)) (hF.differentiable (by simp) z)
    have hFG : G ∘ F = id := funext fun w => by
      dsimp only [Function.comp_def, G, F, id_eq]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, ψ.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
    rw [hFG, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ F z) := fun v₁ v₂ h => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, h]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hnorm_v_le1 : ∀ z : Euc4, |z 2| < δ₀ → |z 3| < δ₀ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
    intro z h2 h3
    have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = |z 2| ^ 2 + |z 3| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rfl
    nlinarith only [hsq, abs_nonneg (z 2), abs_nonneg (z 3), norm_nonneg (euc4ToEuc2Prod z).2,
      h2.trans hδ₀_lt, h3.trans hδ₀_lt]
  have hfA_bij : ∀ z, |z 0| < 1 + δ₀ → |z 1| < δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_A z) ∘ f_A) z) := by
    intro z h0 h1 h2 h3
    have hmem := hKB_ball (hStripF_mem (z 0) (z 1) h0.le h1.le)
    have hu1 : ‖φ_F (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle :=
      (⟨φ_F (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp B₀.disc.contMDiff_extMap.contMDiffAt (B₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp
        ((hφF_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable
          (by simp) z)
      (hlift_bij φ_F hφF_cd hφF_inv z)
  have hfB_bij : ∀ z, |z 0| < δ₀ → |z 1| < 1 + δ₀ → |z 2| < δ₀ → |z 3| < δ₀ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z) := by
    intro z h0 h1 h2 h3
    have hmem := hKA_ball (hStripG_mem (z 0) (z 1) h1.le h0.le)
    have hu1 : ‖φ_G (euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have hEq : (euc4ToEuc2Prod z).1 = WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      rw [hEq]; linarith [mem_ball_zero_iff.mp hmem]
    let p : StandardHandle :=
      (⟨φ_G (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
       ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hnorm_v_le1 z h2 h3)⟩)
    exact swarmW04D_bij_comp A₀.disc.contMDiff_extMap.contMDiffAt (A₀.bij_fderiv p)
      ((euc2ProdToEuc4CLM.contDiff.comp
        ((hφG_cd.comp swarmW04C_contDiff_fst).prodMk swarmW04C_contDiff_snd)).differentiable
          (by simp) z)
      (hlift_bij φ_G hφG_cd hφG_inv z)
  have hfA_core_eq : (fun p : Euc 2 => f_A (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])) =
      discCoreMap4D B₀.disc ∘ φ_F := by
    funext p; dsimp only [f_A, Function.comp_def, discCoreMap4D]; congr 1
  have hfB_core_eq : (fun q : Euc 2 => f_B (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0])) =
      discCoreMap4D A₀.disc ∘ φ_G := by
    funext q; dsimp only [f_B, Function.comp_def, discCoreMap4D]; congr 1
  have hdetF_eq : ∀ p : Euc 2,
      (if 0 < LinearMap.det (fderiv ℝ (φ_F : Euc 2 → Euc 2) p).toLinearMap then (1 : ℤ) else -1) =
        ε_A0 := by
    have hflip_rel : (φ_F : Euc 2 → Euc 2) =
        (φF_pre : Euc 2 → Euc 2) ∘ (flipEuc2CLE needFlip : Euc 2 → Euc 2) := by
      funext p
      change ΦB_raw (s24cStripAff false needFlip p) =
        ΦB_raw (s24cStripAff false false (flipEuc2 needFlip p))
      congr 1; cases needFlip <;> ext i <;> fin_cases i <;> simp [s24cStripAff, flipEuc2]
    intro p
    rw [hflip_rel]
    have hchain := fderiv_comp p (hφFpre_cd.differentiable (by simp) (flipEuc2CLE needFlip p))
      (flipEuc2CLE needFlip).differentiableAt
    have hdet_mul : LinearMap.det
        (fderiv ℝ ((φF_pre : Euc 2 → Euc 2) ∘ (flipEuc2CLE needFlip : Euc 2 → Euc 2)) p).toLinearMap =
        LinearMap.det (fderiv ℝ (φF_pre : Euc 2 → Euc 2) (flipEuc2 needFlip p)).toLinearMap *
          LinearMap.det (fderiv ℝ (flipEuc2CLE needFlip : Euc 2 → Euc 2) p).toLinearMap := by
      rw [hchain]; exact LinearMap.det_comp _ _
    have hdet_fl : LinearMap.det
        (fderiv ℝ (flipEuc2CLE needFlip : Euc 2 → Euc 2) p).toLinearMap =
          if needFlip then -1 else 1 := by
      rw [(flipEuc2CLE needFlip).hasFDerivAt.fderiv]
      let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
      cases needFlip <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
    set dB : ℝ := LinearMap.det (fderiv ℝ (φF_pre : Euc 2 → Euc 2) (flipEuc2 needFlip p)).toLinearMap
    have hdB_ne : dB ≠ 0 := det_ne_zero_of_bijective_euc2
      (s24c_homeo_bij_fderiv φF_pre hφFpre_cd hφFpre_inv (flipEuc2 needFlip p))
    have hdB_sgn : (if 0 < dB then (1 : ℤ) else -1) = ε_B0 := hdetB0 (flipEuc2 needFlip p)
    rw [hdet_mul, hdet_fl]
    rcases hεB0_pm with hB1 | hB1 <;> rcases hεA0_pm with hA1 | hA1
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by
        by_contra hle; push Not at hle; rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one, ite_eq_left hpos]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hpos : 0 < dB := by
        by_contra hle; push Not at hle; rw [ite_eq_right (not_lt.mpr hle)] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_right (show ¬ (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = true := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by
        rcases lt_or_gt_of_ne hdB_ne with hlt | hgt
        · exact hlt
        · rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_left rfl, ite_eq_left (show (0 : ℝ) < dB * -1 by linarith)]
    · have hnf : needFlip = false := by simp [needFlip, hB1, hA1]
      have hneg : dB < 0 := by
        rcases lt_or_gt_of_ne hdB_ne with hlt | hgt
        · exact hlt
        · rw [ite_eq_left hgt] at hdB_sgn; omega
      rw [hnf, hA1, ite_eq_right (by decide : ¬ false = true), mul_one,
        ite_eq_right (not_lt.mpr hneg.le)]
  have hBcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D B₀.disc) :=
    B₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hAcore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D A₀.disc) :=
    A₀.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsign_trans : ∀ (p q : Euc 2),
      discCoreMap4D B₀.disc (φ_F p) = discCoreMap4D A₀.disc (φ_G q) →
      manifoldTransverseSign4D orient
          (discCoreMap4D B₀.disc ∘ φ_F) (discCoreMap4D A₀.disc ∘ φ_G) p q =
        manifoldTransverseSign4D orient
          (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc) (φ_F p) (φ_G q) := by
    intro p q heq
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (s24c_chart_diff_2d hBcore_sm (φ_F p))
        (hφF_cd.differentiable (by simp) p)
        (det_ne_zero_of_bijective_euc2 (s24c_homeo_bij_fderiv φ_F hφF_cd hφF_inv p)),
      hdetF_eq p]
    have hsw1 : manifoldTransverseSign4D orient
          (discCoreMap4D B₀.disc) (discCoreMap4D A₀.disc ∘ φ_G) (φ_F p) q =
        manifoldTransverseSign4D orient
          (discCoreMap4D A₀.disc ∘ φ_G) (discCoreMap4D B₀.disc) q (φ_F p) :=
      (manifoldTransverseSign4D_swap orient
        (show discCoreMap4D B₀.disc (φ_F p) = (discCoreMap4D A₀.disc ∘ φ_G) q from heq)).symm
    rw [hsw1, manifoldTransverseSign4D_comp_diffeo_left orient (s24c_chart_diff_2d hAcore_sm (φ_G q))
        (hφG_cd.differentiable (by simp) q)
        (det_ne_zero_of_bijective_euc2 (s24c_homeo_bij_fderiv φ_G hφG_cd hφG_inv q)),
      hdetA0 q, manifoldTransverseSign4D_swap orient heq]
    rcases hεA0_pm with hA | hA <;> simp [hA]
  have hfA_pt : ∀ (a b : ℝ),
      f_A (WithLp.toLp 2 ![a, b, (0 : ℝ), 0]) =
        discCoreMap4D B₀.disc (φ_F (WithLp.toLp 2 ![a, b])) :=
    fun a b => by simpa using congrFun hfA_core_eq (WithLp.toLp 2 ![a, b])
  have hfB_pt : ∀ (a b : ℝ),
      f_B (WithLp.toLp 2 ![a, b, (0 : ℝ), 0]) =
        discCoreMap4D A₀.disc (φ_G (WithLp.toLp 2 ![a, b])) :=
    fun a b => by simpa using congrFun hfB_core_eq (WithLp.toLp 2 ![a, b])
  have hmeet_neg4 :
      f_A (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
    rw [hfA_pt, hfB_pt, hφF_neg, hφG_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hmeet_neg
  have hmeet_pos4 :
      f_A (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) = f_B (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    rw [hfA_pt, hfB_pt, hφF_pos, hφG_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hmeet_pos
  obtain ⟨ρ_hi, Φ_col, hρhi0, hρhi_lt, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U, hΦ_F, hΦ_G⟩ :=
    exists_whitney_circle_collar_chart_4d orient hUcol_open hδ₀0 hδ₀_lt
      hfA_sm.contMDiffOn hfB_sm.contMDiffOn hfA_bij hfB_bij hmeet_neg4 hmeet_pos4
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        rw [hfA_pt, hfA_pt] at hEq
        have hφeq := hB_inj
          (hStripF_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0])
            (by simp [hδ₀0.le]))
          (hStripF_mem s₂ 0 (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0])
            (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 0) (φ_F.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        dsimp only at hEq
        rw [hfB_pt, hfB_pt] at hEq
        have hφeq := hA_inj
          (hStripG_mem 0 s₁ (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0])
            (by simp [hδ₀0.le]))
          (hStripG_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0])
            (by simp [hδ₀0.le]))
          hEq
        simpa using congrArg (fun p : Euc 2 => p 1) (φ_G.injective hφeq))
      (fun s₁ hs₁ s₂ hs₂ hEq => by
        rw [hfA_pt, hfB_pt] at hEq
        rcases hBA_only _
            (hStripF_mem s₁ 0 (by rw [abs_le]; constructor <;> linarith [hs₁.1, hs₁.2, hδ₀0])
              (by simp [hδ₀0.le]))
            _
            (hStripG_mem 0 s₂ (by rw [abs_le]; constructor <;> linarith [hs₂.1, hs₂.2, hδ₀0])
              (by simp [hδ₀0.le]))
            hEq with ⟨hB, hA⟩ | ⟨hB, hA⟩
        · right
          rw [← hφF_pos] at hB; rw [← hφG_pos] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_F.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_G.injective hA)⟩
        · left
          rw [← hφF_neg] at hB; rw [← hφG_neg] at hA
          exact ⟨by simpa using congrArg (fun p : Euc 2 => p 0) (φ_F.injective hB),
            by simpa using congrArg (fun p : Euc 2 => p 1) (φ_G.injective hA)⟩)
      (fun s hs => by
        rw [hfA_pt]
        have hEq_aff : φ_F (WithLp.toLp 2 ![s, 0]) =
            ΦB_raw (WithLp.toLp 2 ![(s + 1) / 2, 0]) := by
          change ΦB_raw (s24cStripAff false needFlip (WithLp.toLp 2 ![s, 0])) = _
          congr 1; cases needFlip <;> ext i <;> fin_cases i <;> simp [s24cStripAff]
        rw [hEq_aff]; exact hαB_col s hs)
      (fun s hs => by
        rw [hfB_pt]
        have hEq_aff : φ_G (WithLp.toLp 2 ![0, s]) =
            ΦA_raw (WithLp.toLp 2 ![(s + 1) / 2, 0]) := by
          change ΦA_raw (s24cStripAff true false (WithLp.toLp 2 ![0, s])) = _
          congr 1
        rw [hEq_aff]; exact hαA_col s hs)
      (by
        rw [hfA_core_eq, hfB_core_eq,
          hsign_trans _ _ (by
            rw [hφF_pos, hφG_pos, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos),
          hφF_pos, hφG_pos]
        exact hsign_pos)
      (by
        rw [hfA_core_eq, hfB_core_eq,
          hsign_trans _ _ (by
            rw [hφF_neg, hφG_neg, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg),
          hφF_neg, hφG_neg]
        exact hsign_neg)
  let γ_col : C(BoundaryS1, M) :=
    ⟨fun z => Φ_col (WithLp.toLp 2
        ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0]),
      hΦ_sm.continuousOn.comp_continuous
        ((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
          · change Continuous (fun z => (close3ParabLensBdryParam z) 1)
            exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
              close3ParabLensBdryParam_continuous
          · exact continuous_const))
        (fun z => Metric.self_subset_thickening hρhi0 _
          ⟨rfl, rfl, (close3ParabLensBdryParam_mem z).1, (close3ParabLensBdryParam_mem z).2⟩)⟩
  let H_hom_fun : unitInterval × BoundaryS1 → M := fun p =>
    let s : ℝ := p.1
    let z : BoundaryS1 := p.2
    let x0 : ℝ := (z.1 : Euc 2) 0
    let tseg : ℝ := (1 - x0) / 2
    if 0 ≤ (z.1 : Euc 2) 1 then
      discCoreMap4D A₀.disc ((1 - s) • φ_G (WithLp.toLp 2 ![0, x0]) +
        s • ((1 - tseg) • u_pos.1 + tseg • u_neg.1))
    else
      discCoreMap4D B₀.disc ((1 - s) • φ_F (WithLp.toLp 2 ![x0, 0]) +
        s • ((1 - tseg) • v_pos.1 + tseg • v_neg.1))
  have hHhom_cont : Continuous H_hom_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | 0 ≤ (p.2.1 : Euc 2) 1}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | (p.2.1 : Euc 2) 1 ≤ 0}
    have hz0_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hz1_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hs_c : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hS₁ : IsClosed S₁ := isClosed_le continuous_const hz1_c
    have hS₂ : IsClosed S₂ := isClosed_le hz1_c continuous_const
    have htop_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D A₀.disc ((1 - (p.1 : ℝ)) • φ_G (WithLp.toLp 2 ![0, (p.2.1 : Euc 2) 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • u_pos.1 +
            ((1 - (p.2.1 : Euc 2) 0) / 2) • u_neg.1))) :=
      hAcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_G.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact hz0_c])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hbot_c : Continuous (fun p : unitInterval × BoundaryS1 =>
        discCoreMap4D B₀.disc ((1 - (p.1 : ℝ)) • φ_F (WithLp.toLp 2 ![(p.2.1 : Euc 2) 0, 0]) +
          (p.1 : ℝ) • ((1 - (1 - (p.2.1 : Euc 2) 0) / 2) • v_pos.1 +
            ((1 - (p.2.1 : Euc 2) 0) / 2) • v_neg.1))) :=
      hBcore_sm.continuous.comp
        (((continuous_const.sub hs_c).smul
            (φ_F.continuous.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
              (continuous_pi fun i => by fin_cases i <;> [exact hz0_c; exact continuous_const])))).add
          (hs_c.smul
            (((continuous_const.sub ((continuous_const.sub hz0_c).div_const 2)).smul continuous_const).add
              (((continuous_const.sub hz0_c).div_const 2).smul continuous_const))))
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact htop_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]; rw [ite_eq_left (show 0 ≤ (p.2.1 : Euc 2) 1 from hp)]
    · exact hbot_c.continuousOn.congr fun p hp => by
        dsimp only [H_hom_fun]
        by_cases h1 : 0 ≤ (p.2.1 : Euc 2) 1
        · rw [ite_eq_left h1]
          have hz1_0 : (p.2.1 : Euc 2) 1 = 0 := le_antisymm hp h1
          have hsq : (p.2.1 : Euc 2) 0 ^ 2 + (p.2.1 : Euc 2) 1 ^ 2 = 1 := by
            have hn := norm_eq_one_of_boundaryS1 p.2
            have h2 : ‖(p.2.1 : Euc 2)‖ ^ 2 = 1 := by rw [hn]; norm_num
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
            simpa [Real.norm_eq_abs, sq_abs] using h2
          rw [hz1_0] at hsq
          have h0sq : (p.2.1 : Euc 2) 0 ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp h0sq with hx1 | hx1
          · simp only [hx1, sub_self, zero_div, sub_zero, one_smul, zero_smul, add_zero,
              hφG_pos, hφF_pos]
            have h1s : (1 - (p.1 : ℝ)) • u_pos.1 + (p.1 : ℝ) • u_pos.1 = u_pos.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2s : (1 - (p.1 : ℝ)) • v_pos.1 + (p.1 : ℝ) • v_pos.1 = v_pos.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [h1s, h2s, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_pos.symm
          · simp only [hx1, sub_neg_eq_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num, sub_self,
              zero_smul, one_smul, zero_add, hφG_neg, hφF_neg]
            have h1s : (1 - (p.1 : ℝ)) • u_neg.1 + (p.1 : ℝ) • u_neg.1 = u_neg.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            have h2s : (1 - (p.1 : ℝ)) • v_neg.1 + (p.1 : ℝ) • v_neg.1 = v_neg.1 := by
              rw [← add_smul, sub_add_cancel, one_smul]
            rw [h1s, h2s, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hmeet_neg.symm
        · rw [ite_eq_right h1]
  let H_hom : C(unitInterval × BoundaryS1, M) := ⟨H_hom_fun, hHhom_cont⟩
  have hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ_col z := by
    intro z
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using
        PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    change H_hom_fun (0, z) = Φ_col (WithLp.toLp 2
      ![(0 : ℝ), (close3ParabLensBdryParam z) 0, (close3ParabLensBdryParam z) 1, 0])
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hG := hΦ_G 0 ((z.1 : Euc 2) 0) (by linarith) (by simp; positivity)
      have hpb : parabSheetG (WithLp.toLp 2 ![(0 : ℝ), (z.1 : Euc 2) 0]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0,
            (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetG, close3ParabLensBdryParam, hz1]
      rw [← hpb, hG]
      exact (congrFun hfB_core_eq (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])).symm
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      have hF := hΦ_F ((z.1 : Euc 2) 0) 0 (by linarith) (by simp; positivity)
      have hpb : parabSheetF (WithLp.toLp 2 ![(z.1 : Euc 2) 0, (0 : ℝ)]) =
          WithLp.toLp 2 ![(0 : ℝ), (close3ParabLensBdryParam z) 0,
            (close3ParabLensBdryParam z) 1, 0] := by
        ext i; fin_cases i <;> simp [parabSheetF, close3ParabLensBdryParam, hz1]
      rw [← hpb, hF]
      exact (congrFun hfA_core_eq (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])).symm
  have hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_seg (boundaryS1ToD2 z) := by
    intro z
    rw [hDseg_bdy z]
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using
        PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    change H_hom_fun (1, z) = _
    dsimp only [H_hom_fun, whitneySegLoop, ContinuousMap.coe_mk]
    simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    split_ifs with hz1
    · exact discCoreMap4D_eq_core A₀.disc
        (closedD2Seg u_pos u_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
    · exact discCoreMap4D_eq_core B₀.disc
        (closedD2Seg v_pos v_neg ((1 - (z.1 : Euc 2) 0) / 2) ht0 ht1)
  have hHhom_sub : Set.range H_hom ⊆ U_fill := by
    rintro _ ⟨⟨s, z⟩, rfl⟩
    have hx0_abs : |(z.1 : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_one_of_boundaryS1 z] using
        PiLp.norm_apply_le (z.1 : Euc 2) (0 : Fin 2)
    have ht0 : 0 ≤ (1 - (z.1 : Euc 2) 0) / 2 := by linarith [(abs_le.mp hx0_abs).2]
    have ht1 : (1 - (z.1 : Euc 2) 0) / 2 ≤ 1 := by linarith [(abs_le.mp hx0_abs).1]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hconv : ∀ (t a b c : ℝ), 0 ≤ t → t ≤ 1 → a < c → b < c →
        (1 - t) * a + t * b < (1 - t) * c + t * c := fun t a b c ht0' ht1' ha hb => by
      by_cases ht : t = 0
      · rw [ht]; linarith
      · nlinarith only [lt_of_le_of_ne ht0' (Ne.symm ht), ht1', ha, hb]
    change H_hom_fun (s, z) ∈ U_fill
    dsimp only [H_hom_fun]
    split_ifs with hz1
    · have h1 : ‖φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp
          (hKA_ball (hStripG_mem 0 ((z.1 : Euc 2) 0) (by linarith) (by simp [hδ₀0.le])))
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 +
          ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1‖ +
              ‖((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖u_pos.1‖ +
              ((1 - (z.1 : Euc 2) 0) / 2) * ‖u_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - (1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) +
              ((1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) :=
              hconv _ _ _ _ ht0 ht1 hu_pos_half hu_neg_half
          _ = 1 / 2 := by ring
      have h3 : ‖(1 - (s : ℝ)) • φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 +
            ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 +
                ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_G (WithLp.toLp 2 ![0, (z.1 : Euc 2) 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • u_pos.1 +
                ((1 - (z.1 : Euc 2) 0) / 2) • u_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) := hconv _ _ _ _ hs0 hs1 h1 h2
          _ = 1 / 2 := by ring
      let u : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core A₀.disc u]; exact hA_half_fill u h3
    · have h1 : ‖φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp
          (hKB_ball (hStripF_mem ((z.1 : Euc 2) 0) 0 (by linarith) (by simp [hδ₀0.le])))
      have h2 : ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 +
          ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1‖ +
              ‖((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1‖ := norm_add_le _ _
          _ = (1 - (1 - (z.1 : Euc 2) 0) / 2) * ‖v_pos.1‖ +
              ((1 - (z.1 : Euc 2) 0) / 2) * ‖v_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
          _ < (1 - (1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) +
              ((1 - (z.1 : Euc 2) 0) / 2) * (1 / 2) :=
              hconv _ _ _ _ ht0 ht1 hv_pos_half hv_neg_half
          _ = 1 / 2 := by ring
      have h3 : ‖(1 - (s : ℝ)) • φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0]) +
          (s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 +
            ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1)‖ < 1 / 2 := by
        calc _ ≤ ‖(1 - (s : ℝ)) • φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              ‖(s : ℝ) • ((1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 +
                ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1)‖ := norm_add_le _ _
          _ = (1 - (s : ℝ)) * ‖φ_F (WithLp.toLp 2 ![(z.1 : Euc 2) 0, 0])‖ +
              (s : ℝ) * ‖(1 - (1 - (z.1 : Euc 2) 0) / 2) • v_pos.1 +
                ((1 - (z.1 : Euc 2) 0) / 2) • v_neg.1‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * (1 / 2) := hconv _ _ _ _ hs0 hs1 h1 h2
          _ = 1 / 2 := by ring
      let v : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      rw [discCoreMap4D_eq_core B₀.disc v]; exact hB_half_fill v h3
  obtain ⟨D_bdry, hDbdry_bdy, hDbdry_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D_seg γ_col H_hom hH0 hH1
  obtain ⟨f_raw, hf_cont, hf_bdry, hf_sub⟩ := s31c_bdry_fill_to_lens D_bdry hDbdry_bdy
  refine ⟨φ_F, φ_G, ρ_hi, Φ_col, f_raw, hρhi0, hρhi_lt,
    hφF_cd, hφF_inv, hφG_cd, hφG_inv, hφF_pos, hφF_neg, hφG_pos, hφG_neg,
    hStripF_mem, hStripG_mem, hΦ_sm, hΦ_inj, hΦ_bij, hΦ_U,
    fun s t hs ht => (hΦ_F s t hs ht).trans (congrFun hfA_core_eq (WithLp.toLp 2 ![s, t])),
    fun t s hs ht => (hΦ_G t s hs ht).trans (congrFun hfB_core_eq (WithLp.toLp 2 ![t, s])),
    hf_cont, hf_bdry, ?_⟩
  rintro y hy
  rcases hf_sub hy with ⟨w, rfl⟩
  rcases hDbdry_sub w with h1 | h2
  · exact hDseg_fill h1
  · exact hHhom_sub h2

end SingleCollarHelpers

#print axioms s24c_single_collar_and_raw_fill

end Poincare4DModern.Core
