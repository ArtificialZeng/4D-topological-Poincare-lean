import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2B2A_SeamBoundsAndStageA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_43_SeamModelParameters4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_75_JoinNativeRadialExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 05B1: Seam-Chart Geometric Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05B1_SeamGeomHelpers4D`)

Self-contained geometric helpers for the seam bridge and near-seam torus corridor:
1. `sub25ChildAGlue_sphereV2_mono_body`: monotone body-obstacle narrowing for `S31CSub25PuncturedDualSphereV2`.
2. `sub25ChildAGlue_seam_modelTorus_cone_bound`: any point of `modelPuncturedTorus4D` inside the seam
   transition box satisfies `(c_Au/2)‖q' - p₀‖ ≤ ‖u_b - a‖`, `‖v_b‖ ≤ 1 + 2 M_T ‖q' - p₀‖`, and the
   quadratic cone bound `inner (u_b - a) z.1 ≤ 5 M_Tu ‖q' - p₀‖²`.
3. `sub25ChildAGlue_seam_inward_T1_upper` & `sub25ChildAGlue_seam_inward_clear_retBase`: negative
   inward dot-product bound for `α < α_seam` and two-case (`‖v_b‖ > 1` vs `‖u_b - u_j‖ < δ_j`)
   retained-base exclusion on the torus side of the seam.
4. `sub25ChildAGlue_join_radial_exit_avoid_extra`: joins base-exit pieces `C, E` while preserving
   disjointness from an additional closed corridor reserve `Z_extra`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Monotone Body Narrowing for `S31CSub25PuncturedDualSphereV2` -/

/-- Narrow `Z_body` on a `S31CSub25PuncturedDualSphereV2` while leaving the sphere, framing,
boundary, puncture radius, and straightening chart definitionally unchanged. -/
def sub25ChildAGlue_sphereV2_mono_body
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {Z₁ Z₂ : Set M} {k : Qv.Q.S.κ} (hSub : Z₁ ⊆ Z₂)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z₂ k) :
    S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z₁ k where
  toS31CSub25PuncturedDualSphere := {
    Sph.toS31CSub25PuncturedDualSphere with
    hFraming_disj_body := Sph.hFraming_disj_body.mono_right hSub }
  hCollar_inj := Sph.hCollar_inj
  hCore_half_disj := Sph.hCore_half_disj
  hArr_sub_cball := Sph.hArr_sub_cball
  hArr_disj_obs := Sph.hArr_disj_obs.mono_right
    (union_subset_union_left _ (union_subset_union_left _
      (union_subset_union_left _ (union_subset_union_left _
        (union_subset_union_right _ hSub)))))
  hNeck_avoid_x_hit := Sph.hNeck_avoid_x_hit

/-! ## Section 2: Quadratic Cone Bound on `modelPuncturedTorus4D` & Inward Dot-Product Estimate -/

section SeamConeAndInward

private lemma sub25ChildAGlue_seamAngle_ge_quarter : (1 / 4 : ℝ) ≤ s31cMerTubeSeamAngle := by
  unfold s31cMerTubeSeamAngle
  have hcos : (31 / 32 : ℝ) ≤ Real.cos (1 / 4) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 4 : ℝ))
    linarith
  have harc : Real.arccos (Real.cos (1 / 4)) = 1 / 4 :=
    Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])
  rw [← harc]
  exact Real.arccos_le_arccos hcos

private lemma sub25ChildAGlue_modelTorus_alpha_quad {α ψ : ℝ}
    (hα_hi : α - s31cMerTubeSeamAlpha ≤ 1 / 16)
    (hQ : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2) :
    α - s31cMerTubeSeamAlpha ≤ 4 * ψ ^ 2 := by
  by_cases hle : α ≤ s31cMerTubeSeamAlpha
  · nlinarith [sq_nonneg ψ]
  · push Not at hle
    let t := α - s31cMerTubeSeamAlpha
    have ht0 : 0 < t := sub_pos.mpr hle
    have h1 : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
      rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, sub_zero]
      linarith [Real.cos_sq_add_sin_sq α, show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
        (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
    have h2 : ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos ψ := by
      rw [rotAngle2D_torusBaseE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, sub_zero]
      linarith [Real.cos_sq_add_sin_sq ψ, show (Real.cos ψ - 1) ^ 2 + Real.sin ψ ^ 2 =
        (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) + 1 - 2 * Real.cos ψ by ring]
    have hcos_ψ : 2 - 2 * Real.cos ψ ≤ ψ ^ 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]
    have hcos_s : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
      unfold s31cMerTubeSeamAlpha s31cMerTubeSeamAngle
      rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
    have hdiff_cos : 2 * (Real.cos s31cMerTubeSeamAlpha - Real.cos α) ≤ ψ ^ 2 := by
      rw [h1, h2] at hQ; linarith
    -- By MVT on `cos` over `[α_seam, α]`, `cos α_seam - cos α = sin ξ * t ≥ (1/8) * t`:
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope Real.cos hle
      Real.continuous_cos.continuousOn Real.differentiable_cos.differentiableOn
    rw [Real.deriv_cos] at hξ_eq
    have hcos_mvt : Real.cos s31cMerTubeSeamAlpha - Real.cos α = Real.sin ξ * t := by
      have h1' := (eq_div_iff ht0.ne').mp hξ_eq
      dsimp only [t]; linarith
    have hAng := s31cMerTubeSeamAngle_bounds
    have hAng_ge := sub25ChildAGlue_seamAngle_ge_quarter
    have hsin_ξ : (1 / 8 : ℝ) ≤ Real.sin ξ := by
      have hu : Real.pi - ξ ∈ Set.Icc (3 / 16 : ℝ) (Real.pi / 4) := by
        unfold s31cMerTubeSeamAlpha at hξ_mem hα_hi
        exact ⟨by linarith [hξ_mem.2, hAng_ge], by linarith [hξ_mem.1]⟩
      rw [← Real.sin_pi_sub ξ]
      have hsub := Real.sin_gt_sub_cube (show (0 : ℝ) < Real.pi - ξ by linarith [hu.1])
      have hcube : (Real.pi - ξ) ^ 3 / 6 ≤ (Real.pi - ξ) / 6 := by
        have hlt1 : Real.pi - ξ ≤ 1 := by linarith [hu.2, Real.pi_lt_four]
        have hsq : (Real.pi - ξ) ^ 2 ≤ 1 := by nlinarith [hu.1, hlt1]
        nlinarith [hsq, hu.1]
      linarith [hu.1, hsub, hcube]
    nlinarith [hdiff_cos, hcos_mvt, hsin_ξ, ht0]

/-- **Quadratic Cone Bound on `modelPuncturedTorus4D` inside the Seam Box**:
If `(q', v') ∈ s31cSeamBox p₀ δ_u (1 + ε_u)` has `‖v'‖ ≤ 1` and `s31cMerTubeChart4D false (q', v') ∈ modelPuncturedTorus4D`,
and `‖q' - p₀‖ ≤ c_Au / (2 M_Tu)`, then:
1. `(c_Au / 2) * ‖q' - p₀‖ ≤ ‖T₁(q', v') - a‖`,
2. `‖T₂(q', v')‖ ≤ 1 + M_Tu * ‖q' - p₀‖`,
3. `inner (T₁(q', v') - a) z.1 ≤ 5 * M_Tu * ‖q' - p₀‖ ^ 2`. -/
theorem sub25ChildAGlue_seam_modelTorus_cone_bound
    {a : Euc 2} {z_seam : BoundaryS1} {W_tr : Set Euc4} {T : Euc4 → Euc4}
    {δ_u ε_u c_Au M_Tu : ℝ}
    (hδu : 0 < δ_u) (hδu_le : δ_u ≤ 1 / 16) (hεu : 0 < ε_u) (_hcA : 0 < c_Au) (hMT : 1 ≤ M_Tu)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ_u (1 + ε_u) ⊆ W_tr)
    (hT_cd : ContDiffOn ℝ ∞ T W_tr)
    (hT_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 → T (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (a, v))
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ‖fderiv ℝ T z‖ ≤ M_Tu)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u),
      ‖fderiv ℝ T z₁ - fderiv ℝ T z₂‖ ≤ M_Tu * ‖z₁ - z₂‖)
    (hAT_low : ∀ z ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ∀ h : Euc 2, c_Au * ‖h‖ ≤ ‖s31cSeamAT T z h‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ T (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    (hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0)
    (hOut_pos : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      0 < inner ℝ (s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1)
    {q' v' : Euc 2} (hq' : ‖q' - s31cSeamP0‖ ≤ δ_u) (hq'_small : ‖q' - s31cSeamP0‖ ≤ c_Au / (2 * M_Tu))
    (hv' : ‖v'‖ ≤ 1)
    (hMod : s31cMerTubeChart4D false (euc2ProdToEuc4 (q', v')) ∈ modelPuncturedTorus4D) :
    let u_b := euc4FstCLM (T (euc2ProdToEuc4 (q', v')))
    let v_b := euc4SndCLM (T (euc2ProdToEuc4 (q', v')))
    (c_Au / 2) * ‖q' - s31cSeamP0‖ ≤ ‖u_b - a‖ ∧
    ‖v_b‖ ≤ 1 + M_Tu * ‖q' - s31cSeamP0‖ ∧
    inner ℝ (u_b - a) z_seam.1 ≤ 5 * M_Tu * ‖q' - s31cSeamP0‖ ^ 2 := by
  intro u_b v_b
  have hMT0 : 0 ≤ M_Tu := by linarith
  have hv'_box : ‖v'‖ ≤ 1 + ε_u := by linarith
  have hvp_eq : s31cRadProj2 v' = v' := by
    unfold s31cRadProj2; simp [hv']
  have hρ0 : max (0 : ℝ) (‖v'‖ - 1) = 0 := max_eq_left (by linarith)
  have happ1 := s31c_seamTrans_T1_approx hδu hεu hMT0 hW_open hBox_sub hT_cd hT_disc hLip hD0 hq' hv'_box
  rw [hvp_eq, hρ0] at happ1
  simp only [zero_pow two_ne_zero, zero_mul, zero_add] at happ1
  have happ2 := s31c_seamTrans_T2_approx hδu hεu hMT0 hW_open hBox_sub hT_cd hT_disc hBd hLip hD0 hq' hv'_box
  rw [hρ0] at happ2
  simp only [zero_pow two_ne_zero, add_zero] at happ2
  let A0 := s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v'))
  have hp_box : euc2ProdToEuc4 (s31cSeamP0, v') ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u) :=
    ⟨by simp [s31c_euc4Fst_euc2Prod, hδu.le], by simp [s31c_euc4Snd_euc2Prod, hv'_box]⟩
  have h1 : (c_Au / 2) * ‖q' - s31cSeamP0‖ ≤ ‖u_b - a‖ := by
    have hlow := hAT_low _ hp_box (q' - s31cSeamP0)
    have htri := norm_add_le (u_b - a) (A0 (q' - s31cSeamP0) - (u_b - a))
    rw [add_sub_cancel, norm_sub_rev (A0 (q' - s31cSeamP0)) (u_b - a)] at htri
    have hq_bd : M_Tu * ‖q' - s31cSeamP0‖ ^ 2 ≤ (c_Au / 2) * ‖q' - s31cSeamP0‖ := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_Tu)).mp hq'_small
      nlinarith [norm_nonneg (q' - s31cSeamP0), hMT, hcA]
    linarith
  have h2 : ‖v_b‖ ≤ 1 + M_Tu * ‖q' - s31cSeamP0‖ := by
    have htri := norm_add_le (v_b - v') v'
    rw [sub_add_cancel] at htri; linarith
  -- Extract `1/16 ≤ ‖rot(q' 0)(-e₀) - e₀‖² + ‖rot(q' 1)e₀ - e₀‖²` from `hMod`:
  have hQ : (1 / 16 : ℝ) ≤ ‖rotAngle2D (q' 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (q' 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    rcases hMod with ⟨⟨⟨θ₀, φ₀⟩, w₀⟩, hmem, hEq⟩
    have hI1 := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀) (norm_eq_one_of_boundaryS1 φ₀)
      (mem_closedBall_zero_iff.mp w₀.2)
    have hI2 := torusThickInv_leftInverse (θ := rotAngle2D (q' 0) torusAntiE0) (φ := rotAngle2D (q' 1) torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv'
    have hEq' : torusThickMap θ₀.1 φ₀.1 w₀.1 =
        torusThickMap (rotAngle2D (q' 0) torusAntiE0) (rotAngle2D (q' 1) torusBaseE0) v' := by
      have hchart : s31cMerTubeChart4D false (euc2ProdToEuc4 (q', v')) =
          torusThickMap (rotAngle2D (q' 0) torusAntiE0) (rotAngle2D (q' 1) torusBaseE0) v' := by
        have hq : q' = WithLp.toLp 2 ![q' 0, q' 1] := by ext i; fin_cases i <;> rfl
        conv_lhs => rw [hq]
        rw [s31cMerTubeChart4D_apply]; rfl
      exact hEq.trans hchart
    have hθ : θ₀.1 = rotAngle2D (q' 0) torusAntiE0 := by
      rw [← hI1.1, ← hI2.1, hEq']
    have hφ : φ₀.1 = rotAngle2D (q' 1) torusBaseE0 := by
      rw [← hI1.2.1, ← hI2.2.1, hEq']
    have hm1 : (1 / 16 : ℝ) ≤ ‖θ₀.1 - torusBaseE0‖ ^ 2 + ‖φ₀.1 - torusBaseE0‖ ^ 2 := hmem.1
    rwa [hθ, hφ] at hm1
  have hα_hi : q' 0 - s31cMerTubeSeamAlpha ≤ 1 / 16 := by
    have h0 : |q' 0 - s31cMerTubeSeamAlpha| ≤ ‖q' - s31cSeamP0‖ := by
      simpa [s31cSeamP0, Real.norm_eq_abs] using PiLp.norm_apply_le (q' - s31cSeamP0) (0 : Fin 2)
    linarith [(abs_le.mp h0).2, hq', hδu_le]
  have hα_quad : q' 0 - s31cMerTubeSeamAlpha ≤ 4 * (q' 1) ^ 2 :=
    sub25ChildAGlue_modelTorus_alpha_quad hα_hi hQ
  have hψ_sq : (q' 1) ^ 2 ≤ ‖q' - s31cSeamP0‖ ^ 2 := by
    have h1' : |q' 1| ≤ ‖q' - s31cSeamP0‖ := by
      simpa [s31cSeamP0, Real.norm_eq_abs] using PiLp.norm_apply_le (q' - s31cSeamP0) (1 : Fin 2)
    nlinarith [abs_le.mp h1', norm_nonneg (q' - s31cSeamP0)]
  have hq_dec : q' - s31cSeamP0 =
      (q' 0 - s31cMerTubeSeamAlpha) • WithLp.toLp 2 ![(1 : ℝ), 0] + (q' 1) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [s31cSeamP0]
  have hlin_in : inner ℝ (A0 (q' - s31cSeamP0)) z_seam.1 =
      (q' 0 - s31cMerTubeSeamAlpha) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 := by
    rw [hq_dec, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      hOrth v' hv', mul_zero, add_zero]; simp
  have hslope_le : inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 ≤ M_Tu := by
    have he0 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := norm_torusBaseE0
    calc inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1
        ≤ |inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1| := le_abs_self _
      _ ≤ ‖A0 (WithLp.toLp 2 ![1, 0])‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
      _ = ‖A0 (WithLp.toLp 2 ![1, 0])‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ ≤ ‖A0‖ * ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_Tu * 1 := by rw [he0]; exact mul_le_mul_of_nonneg_right (s31cSeam_block_norm_le (hBd _ hp_box)).1 zero_le_one
      _ = M_Tu := mul_one _
  have hrem_in : inner ℝ (u_b - a - A0 (q' - s31cSeamP0)) z_seam.1 ≤ M_Tu * ‖q' - s31cSeamP0‖ ^ 2 := by
    calc inner ℝ (u_b - a - A0 (q' - s31cSeamP0)) z_seam.1
        ≤ |inner ℝ (u_b - a - A0 (q' - s31cSeamP0)) z_seam.1| := le_abs_self _
      _ ≤ ‖u_b - a - A0 (q' - s31cSeamP0)‖ * ‖z_seam.1‖ := abs_real_inner_le_norm _ _
      _ = ‖u_b - a - A0 (q' - s31cSeamP0)‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ ≤ M_Tu * ‖q' - s31cSeamP0‖ ^ 2 := happ1
  have h3 : inner ℝ (u_b - a) z_seam.1 ≤ 5 * M_Tu * ‖q' - s31cSeamP0‖ ^ 2 := by
    have hsplit : inner ℝ (u_b - a) z_seam.1 =
        inner ℝ (A0 (q' - s31cSeamP0)) z_seam.1 + inner ℝ (u_b - a - A0 (q' - s31cSeamP0)) z_seam.1 := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hsplit, hlin_in]
    have hpos := hOut_pos v' hv'
    have hprod : (q' 0 - s31cMerTubeSeamAlpha) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 ≤
        4 * M_Tu * ‖q' - s31cSeamP0‖ ^ 2 := by
      have h1' : (q' 0 - s31cMerTubeSeamAlpha) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 ≤
          (4 * (q' 1) ^ 2) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 :=
        mul_le_mul_of_nonneg_right hα_quad hpos.le
      have h2' : (4 * (q' 1) ^ 2) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 ≤
          (4 * ‖q' - s31cSeamP0‖ ^ 2) * M_Tu :=
        mul_le_mul (by linarith) hslope_le hpos.le (by positivity)
      linarith
    linarith
  exact ⟨h1, h2, h3⟩

/-- Inward (`α ≤ α_seam`) upper bound on `inner (T₁(q, v) - a) z_seam.1` and norm bound `‖T₁(q, v) - a‖`. -/
theorem sub25ChildAGlue_seam_inward_T1_upper
    {a : Euc 2} {z_seam : BoundaryS1} {W_tr : Set Euc4} {T : Euc4 → Euc4}
    {δ_u ε_u c_out M_Tu : ℝ}
    (hδu : 0 < δ_u) (hεu : 0 < ε_u) (hMT : 0 ≤ M_Tu)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ_u (1 + ε_u) ⊆ W_tr)
    (hT_cd : ContDiffOn ℝ ∞ T W_tr)
    (hT_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 → T (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (a, v))
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ‖fderiv ℝ T z‖ ≤ M_Tu)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u),
      ‖fderiv ℝ T z₁ - fderiv ℝ T z₂‖ ≤ M_Tu * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ T (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    (hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0)
    (hOut : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      c_out ≤ inner ℝ (s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1)
    {q v : Euc 2} (hq : ‖q - s31cSeamP0‖ ≤ δ_u) (hv : ‖v‖ ≤ 1 + ε_u)
    (hα_le : q 0 ≤ s31cMerTubeSeamAlpha) :
    let ρ := max 0 (‖v‖ - 1)
    inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_seam.1 ≤
      -c_out * (s31cMerTubeSeamAlpha - q 0) +
        M_Tu * (ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) ∧
    ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a‖ ≤
      M_Tu * (‖q - s31cSeamP0‖ + ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) := by
  intro ρ
  let v_p := s31cRadProj2 v
  have hvp_le : ‖v_p‖ ≤ 1 := s31cRadProj2_norm_le v
  let A0 := s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v_p))
  have happ := s31c_seamTrans_T1_approx hδu hεu hMT hW_open hBox_sub hT_cd hT_disc hLip hD0 hq hv
  have hq_dec : q - s31cSeamP0 =
      (q 0 - s31cMerTubeSeamAlpha) • WithLp.toLp 2 ![(1 : ℝ), 0] + (q 1) • WithLp.toLp 2 ![(0 : ℝ), 1] := by
    ext i; fin_cases i <;> simp [s31cSeamP0]
  have hlin_in : inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 =
      -(s31cMerTubeSeamAlpha - q 0) * inner ℝ (A0 (WithLp.toLp 2 ![1, 0])) z_seam.1 := by
    rw [hq_dec, map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      hOrth v_p hvp_le, mul_zero, add_zero]; simp
  have hrem_in : |inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a - A0 (q - s31cSeamP0)) z_seam.1| ≤
      M_Tu * (ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2) := by
    calc |inner ℝ _ z_seam.1| ≤ ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a - A0 (q - s31cSeamP0)‖ * ‖z_seam.1‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a - A0 (q - s31cSeamP0)‖ := by rw [norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ ≤ _ := happ
  constructor
  · have hsplit : inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_seam.1 =
        inner ℝ (A0 (q - s31cSeamP0)) z_seam.1 +
        inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a - A0 (q - s31cSeamP0)) z_seam.1 := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hsplit, hlin_in]
    have h1 := mul_le_mul_of_nonneg_left (hOut v_p hvp_le) (sub_nonneg.mpr hα_le)
    linarith [(abs_le.mp hrem_in).2]
  · have hp_box : euc2ProdToEuc4 (s31cSeamP0, v_p) ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u) :=
      ⟨by simp [s31c_euc4Fst_euc2Prod, hδu.le], by simp [s31c_euc4Snd_euc2Prod]; linarith [hvp_le, hεu]⟩
    have hA0_le : ‖A0 (q - s31cSeamP0)‖ ≤ M_Tu * ‖q - s31cSeamP0‖ :=
      (ContinuousLinearMap.le_opNorm A0 _).trans
        (mul_le_mul_of_nonneg_right (s31cSeam_block_norm_le (hBd _ hp_box)).1 (norm_nonneg _))
    have htri := norm_add_le (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a - A0 (q - s31cSeamP0)) (A0 (q - s31cSeamP0))
    rw [sub_add_cancel] at htri; nlinarith only [htri, happ, hA0_le]

/-- Two-case retained-base exclusion on the torus side (`α < α_seam`, `|ψ| ≤ (α_seam - α)/2`, `1 < ‖v‖`)
of the seam box: either `‖v_b‖ > 1` or `‖u_b - u_j‖ < δ_j`. -/
theorem sub25ChildAGlue_seam_inward_clear_retBase
    {u_j : Euc 2} {δ_j : ℝ} (hδj : 0 < δ_j) {z_seam : BoundaryS1}
    {W_tr : Set Euc4} {T : Euc4 → Euc4} {δ_u ε_u c_out M_Tu : ℝ}
    (hδu : 0 < δ_u) (hεu : 0 < ε_u) (hcout : 0 < c_out) (hMT : 1 ≤ M_Tu)
    (hW_open : IsOpen W_tr) (hBox_sub : s31cSeamBox s31cSeamP0 δ_u (1 + ε_u) ⊆ W_tr)
    (hT_cd : ContDiffOn ℝ ∞ T W_tr)
    (hT_disc : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      T (euc2ProdToEuc4 (s31cSeamP0, v)) = euc2ProdToEuc4 (u_j + δ_j • z_seam.1, v))
    (hBd : ∀ z ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ‖fderiv ℝ T z‖ ≤ M_Tu)
    (hLip : ∀ z₁ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u), ∀ z₂ ∈ s31cSeamBox s31cSeamP0 δ_u (1 + ε_u),
      ‖fderiv ℝ T z₁ - fderiv ℝ T z₂‖ ≤ M_Tu * ‖z₁ - z₂‖)
    (hD0 : ∀ v : Euc 2, ‖v‖ ≤ 1 → ∀ dv : Euc 2,
      fderiv ℝ T (euc2ProdToEuc4 (s31cSeamP0, v)) (euc2ProdToEuc4 (0, dv)) = euc2ProdToEuc4 (0, dv))
    (hOrth : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      inner ℝ (s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![0, 1])) z_seam.1 = 0)
    (hOut : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      c_out ≤ inner ℝ (s31cSeamAT T (euc2ProdToEuc4 (s31cSeamP0, v)) (WithLp.toLp 2 ![1, 0])) z_seam.1) :
    ∃ δ_in ε_in : ℝ, 0 < δ_in ∧ δ_in ≤ δ_u ∧ 0 < ε_in ∧ ε_in ≤ ε_u ∧
      ∀ (q v : Euc 2), ‖q - s31cSeamP0‖ ≤ δ_in → 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_in →
        q 0 < s31cMerTubeSeamAlpha → |q 1| ≤ (s31cMerTubeSeamAlpha - q 0) / 2 →
        1 < ‖euc4SndCLM (T (euc2ProdToEuc4 (q, v)))‖ ∨
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - u_j‖ < δ_j := by
  let a := u_j + δ_j • z_seam.1
  let K_c : ℝ := 2 * δ_j * (M_Tu * (64 * M_Tu ^ 2 + 16 * M_Tu + 4)) + (M_Tu * (2 + 64 * M_Tu ^ 2 + 16 * M_Tu + 4)) ^ 2
  have hKc_pos : 0 < K_c := by positivity
  let δ_in := min δ_u (min (1 / 2) (δ_j * c_out / (2 * K_c)))
  let ε_in := min ε_u (1 / (4 * M_Tu))
  refine ⟨δ_in, ε_in, lt_min hδu (lt_min (by norm_num) (by positivity)), min_le_left _ _,
    lt_min hεu (by positivity), min_le_left _ _, fun q v hq hv1 hv2 hα hψ => ?_⟩
  have hq_u : ‖q - s31cSeamP0‖ ≤ δ_u := hq.trans (min_le_left _ _)
  have hv_u : ‖v‖ ≤ 1 + ε_u := hv2.trans (by linarith [min_le_left ε_u (1 / (4 * M_Tu))])
  set ρ := ‖v‖ - 1
  have hρ0 : 0 < ρ := sub_pos.mpr hv1
  have hρ_max : max 0 (‖v‖ - 1) = ρ := max_eq_right hρ0.le
  by_cases hC1 : ‖q - s31cSeamP0‖ ≤ ρ / (4 * M_Tu)
  · left
    have hT2 := s31c_seamTrans_T2_approx hδu hεu (by linarith) hW_open hBox_sub hT_cd hT_disc hBd hLip hD0 hq_u hv_u
    rw [hρ_max] at hT2
    have hρ_bd : ρ ≤ 1 / (4 * M_Tu) := by linarith [min_le_right ε_u (1 / (4 * M_Tu))]
    have h1 : M_Tu * ‖q - s31cSeamP0‖ ≤ ρ / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_Tu)).mp hC1; linarith
    have h2 : M_Tu * ρ ^ 2 ≤ ρ / 4 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_Tu)).mp hρ_bd; nlinarith [hρ0]
    have htri := norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (q, v)))) (v - euc4SndCLM (T (euc2ProdToEuc4 (q, v))))
    rw [add_sub_cancel, norm_sub_rev] at htri
    linarith
  · right
    push Not at hC1
    set s := s31cMerTubeSeamAlpha - q 0
    have hs0 : 0 < s := sub_pos.mpr hα
    have hq_le_2s : ‖q - s31cSeamP0‖ ≤ 2 * s := by
      have hsq : ‖q - s31cSeamP0‖ ^ 2 = s ^ 2 + (q 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, s31cSeamP0, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs, sub_zero]
        dsimp only [s]; ring
      have hψ_sq : (q 1) ^ 2 ≤ (s / 2) ^ 2 := by nlinarith [abs_le.mp hψ, hs0]
      nlinarith [hsq, hψ_sq, norm_nonneg (q - s31cSeamP0), hs0]
    have hρ_lt : ρ < 8 * M_Tu * s := by
      have h1 : ρ < 4 * M_Tu * ‖q - s31cSeamP0‖ := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * M_Tu)).mp hC1; linarith
      nlinarith [h1, hq_le_2s, hMT]
    have hT1 := sub25ChildAGlue_seam_inward_T1_upper hδu hεu (by linarith) hW_open hBox_sub hT_cd
      hT_disc hBd hLip hD0 hOrth hOut hq_u hv_u hα.le
    rw [hρ_max] at hT1
    have hs_le : s ≤ δ_in := by
      have h0 : |q 0 - s31cMerTubeSeamAlpha| ≤ ‖q - s31cSeamP0‖ := by
        simpa [s31cSeamP0, Real.norm_eq_abs] using PiLp.norm_apply_le (q - s31cSeamP0) (0 : Fin 2)
      linarith [(abs_le.mp h0).1]
    have hs1 : s ≤ 1 := hs_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num)))
    have hquad_bd : ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2 ≤ (64 * M_Tu ^ 2 + 16 * M_Tu + 4) * s ^ 2 := by
      have h1 : ρ ^ 2 ≤ 64 * M_Tu ^ 2 * s ^ 2 := by nlinarith [hρ0, hρ_lt]
      have h2 : ρ * ‖q - s31cSeamP0‖ ≤ 16 * M_Tu * s ^ 2 := by nlinarith [hρ0, hρ_lt, hq_le_2s, norm_nonneg (q - s31cSeamP0)]
      have h3 : ‖q - s31cSeamP0‖ ^ 2 ≤ 4 * s ^ 2 := by nlinarith [hq_le_2s, norm_nonneg (q - s31cSeamP0)]
      linarith
    have hnorm_bd : ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a‖ ≤ M_Tu * (2 + 64 * M_Tu ^ 2 + 16 * M_Tu + 4) * s := by
      have h1 : ‖q - s31cSeamP0‖ + ρ ^ 2 + ρ * ‖q - s31cSeamP0‖ + ‖q - s31cSeamP0‖ ^ 2 ≤
          (2 + 64 * M_Tu ^ 2 + 16 * M_Tu + 4) * s := by
        have hsq_le : s ^ 2 ≤ s := by nlinarith [hs0, hs1]
        nlinarith [hq_le_2s, hquad_bd, hsq_le, hMT]
      have h2 := hT1.2
      nlinarith [h1, h2, hMT]
    have hsq_exp : ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - u_j‖ ^ 2 =
        δ_j ^ 2 + 2 * δ_j * inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_seam.1 +
          ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a‖ ^ 2 := by
      have hdec : euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - u_j =
          (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) + δ_j • z_seam.1 := by dsimp only [a]; abel
      rw [hdec, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hδj.le, norm_eq_one_of_boundaryS1 z_seam,
        mul_one, inner_smul_right]; ring
    have hneg : 2 * δ_j * inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_seam.1 +
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a‖ ^ 2 < 0 := by
      have h1 : inner ℝ (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a) z_seam.1 ≤
          -c_out * s + M_Tu * (64 * M_Tu ^ 2 + 16 * M_Tu + 4) * s ^ 2 := by
        have := hT1.1; nlinarith [this, hquad_bd, hMT]
      have h2 : ‖euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a‖ ^ 2 ≤
          (M_Tu * (2 + 64 * M_Tu ^ 2 + 16 * M_Tu + 4)) ^ 2 * s ^ 2 := by
        nlinarith [hnorm_bd, norm_nonneg (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - a)]
      have h3 : (2 * δ_j * (M_Tu * (64 * M_Tu ^ 2 + 16 * M_Tu + 4)) +
          (M_Tu * (2 + 64 * M_Tu ^ 2 + 16 * M_Tu + 4)) ^ 2) * s ≤ δ_j * c_out / 2 := by
        have hle := hs_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K_c)).mp hle
        dsimp only [K_c] at h4; linarith
      have h1' := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * δ_j)
      have h3s := mul_le_mul_of_nonneg_right h3 hs0.le
      nlinarith [h1', h2, h3s, mul_pos hδj (mul_pos hcout hs0)]
    nlinarith [hsq_exp, hneg, hδj, norm_nonneg (euc4FstCLM (T (euc2ProdToEuc4 (q, v))) - u_j)]

end SeamConeAndInward

/-! ## Section 3: Radial-Exit Join Avoiding Extra Closed Reserve `Z_extra` -/

section JoinExtra

theorem sub25ChildAGlue_join_radial_exit_avoid_extra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {GN : CdxUltra25WideGluedNeckAndOuterData W}
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {Z_extra : Set M} (hZextra_cl : IsClosed Z_extra)
    {Room : Set M} (hRoom : IsOpen Room)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    (hMeet : (Room ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty)
    (C E : Cdx25B2RegularAnnulus M)
    (hCin : ∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q)
    (hSeam : ∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hCW : C.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall)
    (hEW : E.F '' cdx25B_annulus ⊆ Room)
    (hCSphere : Disjoint (C.F '' cdx25B_annulus) (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hObs : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ((⋃ y, (B.branch y).bodyEnv) ∪ Z_extra) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))))
    {R_out : ℝ} {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hU_bij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) p) ∘ (S1.B.base k).F (S1.ρ k)) p))
    (hC_above : C.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_above : E.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_closed : E.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    (hExt : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (s2bLocalFillGropeUnion S1 ∪ ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus) Z_extra ∧
      Disjoint (A.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus) (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  let Z := cdxUltra25_directChildCarrierObs B x
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph.D_sph.disc.framing
  have hKex : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hSq : IsClosed Sq := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hCar : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z := by
    unfold Z cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right (subset_union_left.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      (hObs.mono_right (subset_union_right.trans subset_union_left))) (hExt.mono_right subset_union_left))
      (hExt.mono_right fun _ hp => Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ hp⟩)))
      (hExt.mono_right fun _ hp => by obtain ⟨l, hl⟩ := mem_iUnion.mp hp; exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩))
  have hEx : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  have hZex_CE : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z_extra :=
    hObs.mono_right (subset_union_right.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  let Hi := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  have hHi : IsOpen Hi :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_nat hU_cd hU_bij
      (hU_nat.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) inter_subset_left
  let V_j := (Room ∩ (Z ∪ Kex ∪ Sq ∪ Z_extra)ᶜ) ∩ Hi
  have hVj : IsOpen V_j :=
    (hRoom.inter ((((cdxUltra25_directChildCarrierObs_isClosed B x).union hKex).union hSq).union hZextra_cl).isOpen_compl).inter hHi
  have hVj_clear : Disjoint V_j (Z ∪ Kex ∪ Sq ∪ Z_extra) := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hSeamV (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V_j := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩
    refine ⟨⟨hEW he, ?_⟩, hC_above ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hSeam q⟩⟩
    rintro (((hz | hk) | hs) | hex)
    · exact Set.disjoint_left.mp hCar (Or.inr he) hz
    · exact Set.disjoint_left.mp hEx (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
    · exact Set.disjoint_left.mp hZex_CE (Or.inr he) hex
  obtain ⟨A, hAin, hAout, hSub, hOpenSub⟩ := cdx25B2_join_annuli C E hVj hSeam hSep hSeamV
  have hAW : A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall :=
    hSub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have hSplit {S : Set M} (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V_j S) : Disjoint (A.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hSub
  have hSphere : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _))
  let Lo := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHiLo : Hi ⊆ Lo := Set.image_mono fun p hp => ⟨hp.1, le_of_lt (show R_out < ‖(euc4ToEuc2Prod p).2‖ from hp.2)⟩
  refine ⟨A, fun q => (hAin q).trans (hCin q), hAout,
    hOpenSub.trans (union_subset (union_subset hC_above inter_subset_right) hE_above),
    hSub.trans (union_subset (union_subset (hC_above.trans hHiLo) (inter_subset_right.trans hHiLo)) hE_closed),
    hAW,
    hSplit hCar (hVj_clear.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))),
    hSplit hZex_CE (hVj_clear.mono_right subset_union_right),
    hSplit hEx (hVj_clear.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))),
    hSplit hSphere (hVj_clear.mono_right ((Set.image_subset_range _ _).trans (subset_union_right.trans subset_union_left))),
    (cdx25B_two_native_segments_small η_fill hSmall (s31c_sub25_cball_props Qv sep k).1 hMeet).mono hAW⟩

end JoinExtra

#print axioms Poincare4DModern.Core.sub25ChildAGlue_seam_modelTorus_cone_bound
#print axioms Poincare4DModern.Core.sub25ChildAGlue_seam_inward_T1_upper
#print axioms Poincare4DModern.Core.sub25ChildAGlue_seam_inward_clear_retBase
#print axioms Poincare4DModern.Core.sub25ChildAGlue_join_radial_exit_avoid_extra

end Poincare4DModern.Core
