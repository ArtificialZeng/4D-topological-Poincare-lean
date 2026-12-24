import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06A_Stage2StrOrthoAndRadialLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B1_SmoothCoverAndParPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module BdyV2_06B1: Generic `SmoothModelSurfaceStage4D` & Full Stage-2 `GA` `b_B`-Free Push-Down
(`BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D`)

Implements **Pass 2 of Round-2 Step C**: clearing **100%** of any finite family of active Stage-2 `GA`
branches `(S2_r1.GA l j').bodyCarrier` while staying **100% `v6StepDKbB Qv`-FREE**, preserving all of
`K_base ∪ (⋃ m, S1.T m) ∪ K_s2_init` (parametric over closed `K_base`, Obstruction-14-free via
`BdyV2_06A.bdyV2_stage2_GA_all_caps_str_nobB`!), staying strictly inside the `(c, L)`-shell, and
agreeing with `Φ_col` on `parabLensBdry2D`!

Also exports shared re-smoothing, 1D seam-circle avoidance, and rim-guarded chart push-down engines
reused directly by `BdyV2_06B2_Stage2GBOnePassPushDown4D`.

Exports:
1. `bdyV2_resmooth_transv_miss_curves`: `03D1B` wrapper exposing both `surf` (2D transversality) and
   `curve` (1D curve avoidance, e.g., Stage-2 puncture seam circles) plus `(W, τ)`.
2. `bdyV2_stage_seam_curve_smooth`: global `C^∞` 1D parametrization of each puncture seam core circle
   `c j₂ + ρ • S¹ × {0}` on `SmoothModelSurfaceStage4D`.
3. `bdyV2_stage_torusPt_not_base`: strict `Q > 1/16` torus points avoid `st.baseMap '' puncturedDiscBase`.
4. `bdyV2_single_chart_pushdown_rim_guard`: rim-guarded single-chart transverse push-down via
   `r2b_chart_radial_pushout_box` (`u`-preservation keeps `A_full \ A` clear!).
5. `bdyV2_surfaceStage_pushdown_one`: clears 100% of `st.toThickened.thickening` (base including all
   thickened puncture seams + all `g` punctured tori) from small-radius base & torus meridian caps.
6. `bdyV2_stage2_GA_pushdown_one_nobB` & `bdyV2_stage2_GA_family_pushdown_nobB`: Obstruction-14-free,
   100% `v6StepDKbB Qv`-free full clearing of one / any finite family of Stage-2 `GA` branches!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

/-! ## Section 1: Shared Re-Smoothing, Seam-Circle & Stage Geometry Helpers -/

section SharedStageHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma bdyV2_exists_pos_dist_compact_closed {C K : Set M}
    (hC : IsCompact C) (hK : IsClosed K) (hdisj : Disjoint C K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ y ∈ K, δ ≤ dist x y := by
  obtain ⟨δ, hδ0, hsub⟩ := hC.exists_thickening_subset_open hK.isOpen_compl
    (fun x hx hxk => Set.disjoint_left.mp hdisj hx hxk)
  refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
  by_contra hlt; push Not at hlt
  exact hsub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩) hy

/-- **`03D1B` Re-Smoothing Wrapper with Both 2D Transversality & 1D Curve Avoidance**:
Returns the full `W : FramedWhitneyDiscOnCollar4D` and band radius `τ` along with smooth `W.wCore`
on an open `U_f ⊇ parabLens2D`, `δ_C0`-close to `f_core`, avoiding closed `K_full`, staying in the
`(c, L)`-shell, transverse to all `surf b` on `closedBall 0 1` wherever `W.wCore p ∈ Q`, and missing
all compact 1D curves `curve c_idx '' K_c c_idx` whenever `curve c_idx '' K_c c_idx ⊆ Q`! -/
theorem bdyV2_resmooth_transv_miss_curves
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {K_full : Set M} (hK_full : IsClosed K_full)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_full)
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {f_core : Euc 2 → M}
    (hf_cont : ContinuousOn f_core parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f_core '' parabLens2D) K_full)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀))
    {δ_C0 : ℝ} (hδC0 : 0 < δ_C0)
    {Q : Set M} (hQ_closed : IsClosed Q)
    (hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q)
    (hΦ_disj_Q : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D, Φ_col z ∉ Q)
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ b, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf b))
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c_idx, IsCompact (K_c c_idx))
    (hcurve_sm : ∀ c_idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c_idx))
    (hcurve_sub_Q : ∀ c_idx, ∀ s ∈ K_c c_idx, curve c_idx s ∈ Q) :
    ∃ (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_c Φ_col) (τ : ℝ) (U_f : Set (Euc 2)),
      1 - W.ε ^ 2 / 4 < τ ∧ τ < 1 - W.ε ^ 2 / 8 ∧
      IsOpen U_f ∧ parabLens2D ⊆ U_f ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore U_f ∧
      (∀ p ∈ parabLensBdry2D, W.wCore p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (W.wCore '' parabLens2D) K_full ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (W.wCore p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, W.wCore p ∈ Q →
        ∀ b : Fin B_pr, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (surf b) p u) ∧
      (∀ c_idx : Fin C_pr, ∀ p ∈ parabLens2D, ∀ s ∈ K_c c_idx, W.wCore p ≠ curve c_idx s) ∧
      (∀ p ∈ parabLens2D, dist (W.wCore p) (f_core p) < δ_C0) := by
  obtain ⟨W, τ, hW_shell, hτ1, hτ2, _, _, hW_tr, _, hW_cur, hW_bandQ, hW_outer_th, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip hK_full
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell hf_cont hf_bdry hf_disj hf_shell
      hδC0 hQ_closed hQ_col_clear hsurf_sm Set.finite_empty hKc_cpt hcurve_sm
  obtain ⟨hUf_open, hLens_Uf, hW_cd⟩ := r2b_wCore_contMDiffOn W
  have hin_tau : ∀ p ∈ parabLens2D, W.wCore p ∈ Q →
      p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ := fun p hp hQ => by
    by_contra hτ
    by_cases hball : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
    · exact hW_bandQ p hball hτ hQ
    · have heq : W.wCore p = Φ_col (collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
        W.core_outer_eq_collarTwist p hp hball
      rw [heq] at hQ
      exact hΦ_disj_Q _ (hW_outer_th p hp hball) hQ
  refine ⟨W, τ, _, hτ1, hτ2, hUf_open, hLens_Uf, hW_cd,
    fun p hp => r2b_wCore_bdry_eq W hp,
    Set.disjoint_left.mpr fun y hy hK => by
      rcases hy with ⟨p, hp, rfl⟩
      exact Set.disjoint_left.mp W.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK,
    fun p hp => hW_shell (W.wCore p) ⟨_, hLens_Uf hp, rfl⟩,
    fun p hp hQ b u hu => hW_tr b p (hin_tau p hp hQ) u hu,
    fun c_idx p hp s hs heq =>
      hW_cur c_idx p (hin_tau p hp (heq ▸ hcurve_sub_Q c_idx s hs)) s hs heq,
    hW_c0⟩

/-- Global `C^∞` 1D parametrization of puncture seam core circle `j₂` on `SmoothModelSurfaceStage4D`. -/
lemma bdyV2_stage_seam_curve_smooth
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) :
    let g := st.toThickened.genus
    let curve : Euc 1 → M := fun s =>
      st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1, 0))
    ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ curve ∧
    (∀ s : Euc 1, curve s ∈ st.toThickened.thickening \ Set.range b.map) ∧
    (∀ u : Euc 2, ‖u - punctureCenter g j₂‖ = punctureRadius g →
      ∃ s ∈ Metric.closedBall (0 : Euc 1) Real.pi,
        st.baseMap (euc2ProdToEuc4 (u, 0)) = curve s) := by
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  have hρ0 : 0 < punctureRadius g := punctureRadius_pos hgp
  have hgap : ∀ {i j : Fin g}, i ≠ j →
      4 * punctureRadius g ≤ ‖punctureCenter g i - punctureCenter g j‖ := by
    intro i j hij
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0 : |(punctureCenter g i - punctureCenter g j) 0| ≤
        ‖punctureCenter g i - punctureCenter g j‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0
    have hdiff : (punctureCenter g i - punctureCenter g j) 0 =
        ((i.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
    have hij_abs : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have hrad : 4 * punctureRadius g = 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius; field_simp [hg'.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at h0
    linarith [div_le_div_of_nonneg_right hij_abs (show (0 : ℝ) ≤ 4 * (g : ℝ) by positivity)]
  have hpt_pb : ∀ z : BoundaryS1,
      let u := punctureCenter g j₂ + punctureRadius g • z.1
      ‖u‖ < 1 / 4 ∧
      (⟨u, mem_closedBall_zero_iff.mpr
          ((punctureBall_norm_lt_quarter hgp j₂ (by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le,
              norm_eq_one_of_boundaryS1, mul_one])).le.trans (by norm_num))⟩,
        (⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ : ClosedD2)) ∈ puncturedDiscBase g hgp := by
    intro z
    have hd : ‖(punctureCenter g j₂ + punctureRadius g • z.1) - punctureCenter g j₂‖ =
        punctureRadius g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le,
        norm_eq_one_of_boundaryS1, mul_one]
    refine ⟨punctureBall_norm_lt_quarter hgp j₂ hd.le, fun j₃ => ?_⟩
    change punctureRadius g ≤ ‖(punctureCenter g j₂ + punctureRadius g • z.1) - punctureCenter g j₃‖
    by_cases h : j₃ = j₂
    · subst h; exact hd.ge
    · have hg3 := hgap (Ne.symm h)
      have htri := norm_sub_norm_le (punctureCenter g j₂ - punctureCenter g j₃)
        (-(punctureRadius g • z.1))
      rw [sub_neg_eq_add, show (punctureCenter g j₂ - punctureCenter g j₃) + punctureRadius g • z.1 =
          (punctureCenter g j₂ + punctureRadius g • z.1) - punctureCenter g j₃ by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one] at htri
      linarith
  have hγ_cd : ContDiff ℝ ∞ (fun s : Euc 1 =>
      euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1, 0)) := by
    have hrc : ContDiff ℝ ∞ (fun s : Euc 1 => (r2bUnitCircle (s 0) : Euc 2)) := by
      have hEq : (fun s : Euc 1 => (r2bUnitCircle (s 0) : Euc 2)) =
          fun s => WithLp.toLp 2 ![Real.cos (s 0), Real.sin (s 0)] := funext fun s => by
        ext i; fin_cases i
        · exact (bdyV2_r2bUnitCircle_coords (s 0)).1
        · exact (bdyV2_r2bUnitCircle_coords (s 0)).2
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)
    exact euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add (hrc.const_smul (punctureRadius g))).prodMk (contDiff_const (c := (0 : Euc 2))))
  refine ⟨st.contMDiffOn_baseMap.comp_contMDiff hγ_cd.contMDiff fun s =>
      st.base_subset_dom ⟨_, (hpt_pb (r2bUnitCircle (s 0))).2, rfl⟩,
    fun s => ?_, fun u hu => ?_⟩
  · have hp := (hpt_pb (r2bUnitCircle (s 0))).2
    have hlt := (hpt_pb (r2bUnitCircle (s 0))).1
    refine ⟨by rw [st.thickening_eq]; exact Or.inl ⟨_, ⟨_, hp, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨q, hq⟩
    have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase hgp (p := q.1)
      (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
    have hEq := st.injOn_base ⟨_, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hq.symm.trans (st.agrees_b q).symm)
    have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith
  · let z : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • (u - punctureCenter g j₂), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hu,
        inv_mul_cancel₀ hρ0.ne']⟩
    obtain ⟨t, ht1, ht2, hteq⟩ := s32c_exists_angle_boundaryS1 z
    refine ⟨WithLp.toLp 2 ![t], ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![t] : Euc 1)‖ ^ 2 = t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
      have ht_abs : |t| ≤ Real.pi := abs_le.mpr ⟨ht1, ht2⟩
      nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (WithLp.toLp 2 ![t] : Euc 1), Real.pi_pos]
    · congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext ?_ rfl
      change u = punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle t).1
      rw [hteq]; dsimp only [z]
      rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]

/-- Strict `Q(θ, φ) > 1/16` points on `st.torusMap j₂` avoid `st.baseMap '' puncturedDiscBase`. -/
lemma bdyV2_stage_torusPt_not_base
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {θ φ : BoundaryS1}
    (hQ : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2) (v : ClosedD2) :
    st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∉
      st.baseMap '' (handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos) := by
  intro hm
  have hmod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), v), ⟨hQ.le, trivial⟩, rfl⟩
  have hsm : st.torusMap j₂ (torusThickMap θ.1 φ.1 v.1) ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]; exact ⟨hm, _, hmod, rfl⟩
  rcases hsm with ⟨_, ⟨q, hqs, rfl⟩, hqe⟩
  have hρ0 : 0 < punctureRadius st.toThickened.genus := punctureRadius_pos st.genus_pos
  have hqd : ‖(q.1 : Euc 2) - punctureCenter st.toThickened.genus j₂‖ =
      punctureRadius st.toThickened.genus := hqs
  let α : BoundaryS1 := ⟨(punctureRadius st.toThickened.genus)⁻¹ •
      ((q.1 : Euc 2) - punctureCenter st.toThickened.genus j₂), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hqd,
      inv_mul_cancel₀ hρ0.ne']⟩
  have hqu : punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • α.1 = q.1.1 := by
    dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
  have hgl : st.baseMap (handleToEuc4 q) =
      st.torusMap j₂ (torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 q.2.1) := by
    have h0 := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, q.2), α.2⟩
    refine (congrArg (fun u : Euc 2 => st.baseMap (euc2ProdToEuc4 (u, q.2.1))) hqu.symm).trans h0
  have hmod_s : torusThickMap (st.seamParam j₂ α).1.1.1 (st.seamParam j₂ α).1.2.1 q.2.1 ∈
      modelPuncturedTorus4D :=
    ⟨((st.seamParam j₂ α).1, q.2), ⟨le_of_eq (st.seamParam j₂ α).2.symm, trivial⟩, rfl⟩
  have hEq := st.injOn_torus j₂ hmod hmod_s (hqe.symm.trans hgl)
  have hv_gt : ∀ w : ClosedD2, ∀ i : Fin 2, -4 < w.1 i := fun w i => by
    have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 i).trans (mem_closedBall_zero_iff.mp w.2)
    linarith [(abs_le.mp h1).1]
  have hu1 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v.1) (hv_gt v 0) (hv_gt v 1)
  have hu2 := r2bTorusUnpack_torusThickMap (θ := (st.seamParam j₂ α).1.1) (φ := (st.seamParam j₂ α).1.2)
    (v := q.2.1) (hv_gt q.2 0) (hv_gt q.2 1)
  have hθe : θ.1 = (st.seamParam j₂ α).1.1.1 :=
    hu1.2.2.1.symm.trans ((congrArg r2bTorusUnpackTheta hEq).trans hu2.2.2.1)
  have hφe : φ.1 = (st.seamParam j₂ α).1.2.1 :=
    hu1.2.2.2.symm.trans ((congrArg r2bTorusUnpackPhi hEq).trans hu2.2.2.2)
  rw [hθe, hφe] at hQ
  have hsq16 : ‖(st.seamParam j₂ α).1.1.1 - torusBaseE0‖ ^ 2 +
      ‖(st.seamParam j₂ α).1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := (st.seamParam j₂ α).2
  linarith

/-- Any point of `st.torusMap j₂ '' modelPuncturedTorus4D` avoids `Set.range b.map`. -/
lemma bdyV2_stage_torusPt_not_bdry'
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    st.torusMap j₂ z ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := q.1)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hsm : st.torusMap j₂ z ∈
      st.baseMap '' (handleToEuc4 '' punctureSeam st.toThickened.genus j₂) := by
    rw [← st.base_inter_torus j₂]
    exact ⟨⟨handleToEuc4 q.1, ⟨q.1, hq_pb, rfl⟩, (st.agrees_b q).trans hq⟩, ⟨z, hz, rfl⟩⟩
  rcases hsm with ⟨_, ⟨p, hps, rfl⟩, hpe⟩
  have hp_pb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
  have hEq := st.injOn_base ⟨p, hp_pb, rfl⟩ ⟨q.1, hq_pb, rfl⟩
    (hpe.trans (hq.symm.trans (st.agrees_b q).symm))
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  have hlt := punctureBall_norm_lt_quarter st.genus_pos j₂ (le_of_eq hps)
  rw [h1, mem_sphere_zero_iff_norm.mp q.2] at hlt; linarith

/-- Any `st.baseMap (u, v)` with `‖u‖ < 1` in `puncturedDiscBase` avoids `Set.range b.map`. -/
lemma bdyV2_stage_basePt_not_bdry'
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {p : StandardHandle} (hp : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos)
    (hplt : ‖(p.1 : Euc 2)‖ < 1) :
    st.baseMap (handleToEuc4 p) ∉ Set.range b.map := by
  rintro ⟨q, hq⟩
  have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase st.genus_pos (p := q.1)
    (by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hEq := st.injOn_base ⟨p, hp, rfl⟩ ⟨q.1, hq_pb, rfl⟩ (hq.symm.trans (st.agrees_b q).symm)
  have h1 := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
  rw [mem_sphere_zero_iff_norm.mp q.2] at h1; linarith

end SharedStageHelpers

/-! ## Section 2: Rim-Guarded Single-Chart Transverse Push-Down -/

section RimGuardedChartPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- **Rim-Guarded Single-Chart Transverse Push-Down (`bdyV2_single_chart_pushdown_rim_guard`)**:
Pushes a smooth transverse disc `f` off `Ψ '' (A_full ×ˢ ClosedD2)` when `A ⊆ A_full`, `f` already
avoids `Ψ '' (B_guard ×ˢ closedBall 0 (1 + 2 * ε))` with `A_full \ A ⊆ B_guard`, and `Ψ` is
injective on `(A_full ∪ cthickening δ_u A) ×ˢ closedBall 0 (1 + 2 * ε)`.
Because `r2b_chart_radial_pushout_box` preserves `u`, zero hits enter `A_full \ A`! -/
theorem bdyV2_single_chart_pushdown_rim_guard
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ z) ∘ Ψ) z))
    {A A_full B_guard : Set (Euc 2)}
    (hA_cpt : IsCompact A) (hA_ne : A.Nonempty) (hA_sub_full : A ⊆ A_full)
    (hRim_guard : A_full \ A ⊆ B_guard)
    {δ_u ε : ℝ} (hδu0 : 0 < δ_u) (hε0 : 0 < ε)
    (hFull_sub : euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U_Ψ)
    (hFull_inj : Set.InjOn Ψ (euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) (hLens_Uf : parabLens2D ⊆ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    {K_avoid U_shell : Set M}
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_guard : Disjoint (f '' parabLens2D)
      (Ψ '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hNfull_avoid : Disjoint (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_avoid)
    (hNfull_shell : Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (Ψ '' (euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))))
    (hHit_intA : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) → x ∈ interior A)
    (hHit_tr : ∀ p ∈ parabLens2D, ∀ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0)) →
      IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x p)
    (hCap : ∀ x ∈ interior A,
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
        Set.range D_mer ⊆ U_shell) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
      f' '' parabLens2D ⊆ U_shell := by
  classical
  let N_big : Set Euc4 :=
    euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  let N_full : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hNf_sub_big : N_full ⊆ N_big := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨Or.inr hu, hv⟩, rfl⟩
  have hA_sub_cth : A ⊆ Metric.cthickening δ_u A := Metric.self_subset_cthickening A
  have hf_cont : ContinuousOn f parabLens2D := hf_cd.continuousOn.mono hLens_Uf
  let K_core : Set M := Ψ '' (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))
  have hKcore_cpt : IsCompact K_core :=
    ((hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hΨ_cd.continuousOn.mono ((Set.image_mono (Set.prod_mono hA_sub_cth (by
        rintro _ rfl; rw [mem_closedBall_zero_iff, norm_zero]; linarith))).trans
        (hNf_sub_big.trans hFull_sub)))
  let S_hit : Set (Euc 2) := {p ∈ parabLens2D | ∃ x ∈ A, f p = Ψ (euc2ProdToEuc4 (x, 0))}
  have hShit_eq : S_hit = parabLens2D ∩ f ⁻¹' K_core := by
    ext p; constructor
    · rintro ⟨hp, x, hx, hfx⟩; exact ⟨hp, _, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, hfx.symm⟩
    · rintro ⟨hp, _, ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩, hfx⟩; exact ⟨hp, x, hx, hfx.symm⟩
  have hShit_cpt : IsCompact S_hit := by
    rw [hShit_eq]
    exact isCompact_parabLens2D.of_isClosed_subset
      (hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hKcore_cpt.isClosed)
      Set.inter_subset_left
  have hShit_int : S_hit ⊆ parabLensInt2D := fun p ⟨hpL, x, hxA, hfx⟩ => by
    by_cases hbd : p ∈ parabLensBdry2D
    · exfalso; exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hbd, rfl⟩
        ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨hA_sub_cth hxA, by rw [mem_closedBall_zero_iff, norm_zero]; linarith⟩, rfl⟩, hfx.symm⟩
    · refine ⟨lt_of_le_of_ne hpL.1 ?_, lt_of_le_of_ne hpL.2.1 ?_, lt_of_le_of_ne hpL.2.2 ?_⟩
      · intro habs; have : p 0 ^ 2 = 1 := by have := congrArg (· ^ 2) habs; simpa [sq_abs] using this
        exact hbd ⟨hpL.1, Or.inl (by linarith [hpL.2.1, hpL.2.2])⟩
      · intro hlow; exact hbd ⟨hpL.1, Or.inl hlow.symm⟩
      · intro hhi; exact hbd ⟨hpL.1, Or.inr hhi⟩
  have hopen_int : IsOpen parabLensInt2D :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)))
  have hloc_hit : ∀ p ∈ S_hit, ∀ r_ceil : ℝ, 0 < r_ceil →
      ∃ (x : Euc 2) (ρ r₀ : ℝ) (sgn : Bool) (H : C(unitInterval × BoundaryS1, M)),
        x ∈ interior A ∧ 0 < ρ ∧ ρ < r_ceil ∧ Metric.closedBall p ρ ⊆ parabLensInt2D ∧
        0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
        (∀ z : BoundaryS1, H (0, z) = f (p + ρ • z.1)) ∧
        (∀ z : BoundaryS1, H (1, z) = Ψ (euc2ProdToEuc4 (x, r₀ • (if sgn then z else r2bReflS1 z).1))) ∧
        (∀ t z, ∃ u ∈ interior A, ∃ v : Euc 2, 0 < ‖v‖ ∧ ‖v‖ ≤ r₀ ∧ H (t, z) = Ψ (euc2ProdToEuc4 (u, v))) ∧
        (∀ q ∈ Metric.closedBall p ρ, q ≠ p → q ∉ S_hit) := by
    intro p hp r_ceil hrc0
    rcases hp with ⟨hpL, x, hxA, hfx⟩
    have hx_int : x ∈ interior A := hHit_intA p hpL x hxA hfx
    obtain ⟨rb, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hopen_int p (hShit_int ⟨hpL, x, hxA, hfx⟩)
    let r_m := min r_ceil (rb / 2)
    have hrm0 : 0 < r_m := lt_min hrc0 (half_pos hrb0)
    have hcb_int : Metric.closedBall p r_m ⊆ parabLensInt2D := fun q hq =>
      hrb_sub (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (by dsimp only [r_m]; linarith [min_le_right r_ceil (rb / 2)]))
    have hcb_Uf : Metric.closedBall p r_m ⊆ U_f := fun q hq =>
      hLens_Uf (by have := hcb_int hq; exact ⟨this.1.le, this.2.1.le, this.2.2.le⟩)
    have hz_mem : euc2ProdToEuc4 (x, 0) ∈ U_Ψ :=
      hFull_sub (hNf_sub_big ⟨(x, 0), ⟨hA_sub_cth hxA, by rw [mem_closedBall_zero_iff, norm_zero]; linarith⟩, rfl⟩)
    obtain ⟨ρ, r₀, sgn, H, hρ0, hρlt, hr₀0, hr₀le, hH0, hH1, hH_in, hf_in⟩ :=
      r2b_transverse_hit_to_meridian_circle hUΨ_open hz_mem hΨ_cd (hΨ_bij _ hz_mem)
        hUf_open (hLens_Uf hpL) hf_cd hfx (hHit_tr p hpL x hxA hfx)
        isOpen_interior hx_int hrm0 (by norm_num : (0 : ℝ) < 1 / 2) hcb_Uf
        (fun u hu v hv => hFull_sub (hNf_sub_big
          ⟨(u, v), ⟨hA_sub_cth (interior_subset hu), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩))
    refine ⟨x, ρ, r₀, sgn, H, hx_int, hρ0, hρlt.trans_le (min_le_left _ _),
      (Metric.closedBall_subset_closedBall hρlt.le).trans hcb_int, hr₀0, hr₀le, hH0, hH1, hH_in,
      fun q hq hne ⟨_, x', hx'A, hfq⟩ => ?_⟩
    obtain ⟨u, hu, v, hv0, hvle, hfuv⟩ := hf_in q hq hne
    have hEq := hFull_inj
      (hNf_sub_big ⟨(u, v), ⟨hA_sub_cth (interior_subset hu), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩)
      (hNf_sub_big ⟨(x', 0), ⟨hA_sub_cth hx'A, by rw [mem_closedBall_zero_iff, norm_zero]; linarith⟩, rfl⟩)
      (hfuv.symm.trans hfq)
    have hvz : v = 0 := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    rw [hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0
  have hShit_fin : S_hit.Finite := by
    choose _ ρ _ _ _ _ hρ0 _ _ _ _ _ _ _ hiso using fun p : S_hit => hloc_hit p.1 p.2 1 zero_lt_one
    obtain ⟨s, hs⟩ := hShit_cpt.elim_finite_subcover (fun p : S_hit => Metric.ball p.1 (ρ p))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ0 ⟨p, hp⟩)⟩)
    refine (s.image Subtype.val).finite_toSet.subset fun p hp => ?_
    obtain ⟨q, hqs, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
    have heq : p = q.1 := by
      by_contra hne
      exact hiso q p (Metric.ball_subset_closedBall hpq) hne hp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, hqs, heq.symm⟩)
  let Fs : Finset (Euc 2) := hShit_fin.toFinset
  let eF : Fin Fs.card ≃ Fs := Fs.equivFin.symm
  let p_h : Fin Fs.card → Euc 2 := fun i => (eF i).1
  have hph_mem : ∀ i, p_h i ∈ S_hit := fun i => hShit_fin.mem_toFinset.mp (eF i).2
  have hph_inj : Function.Injective p_h := fun i j h => eF.injective (Subtype.ext h)
  have hceil : ∀ i : Fin Fs.card, ∃ rc > 0, ∀ j : Fin Fs.card, j ≠ i → 3 * rc ≤ dist (p_h i) (p_h j) := by
    intro i
    let T := Finset.univ.erase i
    by_cases hne : T.Nonempty
    · obtain ⟨j₀, hj₀, hmin⟩ := T.exists_min_image (fun j => dist (p_h i) (p_h j)) hne
      have hpos : 0 < dist (p_h i) (p_h j₀) :=
        dist_pos.mpr fun h => (Finset.mem_erase.mp hj₀).1 (hph_inj h).symm
      exact ⟨dist (p_h i) (p_h j₀) / 3, by positivity, fun j hji => by
        linarith [hmin j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]⟩
    · exact ⟨1, zero_lt_one, fun j hji => (hne ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩).elim⟩
  choose rc hrc0 hrc_sep using hceil
  choose x_h ρ r₀ sgn H hx_int hρ0 hρlt hcb_int hr₀0 hr₀le hH0 hH1 hH_in _ using
    fun i => hloc_hit (p_h i) (hph_mem i) (rc i) (hrc0 i)
  have hBall_pw : Pairwise fun i j : Fin Fs.card =>
      Disjoint (Metric.closedBall (p_h i) (ρ i)) (Metric.closedBall (p_h j) (ρ j)) := by
    intro i j hij; rw [Set.disjoint_left]; intro q hqi hqj
    have h1 : dist q (p_h i) ≤ ρ i := Metric.mem_closedBall.mp hqi
    have h2 : dist q (p_h j) ≤ ρ j := Metric.mem_closedBall.mp hqj
    have h3 : 3 * rc i ≤ dist (p_h i) (p_h j) := hrc_sep i j (Ne.symm hij)
    have h4 : 3 * rc j ≤ dist (p_h i) (p_h j) := by rw [dist_comm]; exact hrc_sep j i hij
    have hd : dist (p_h i) (p_h j) ≤ dist q (p_h i) + dist q (p_h j) := by
      have := dist_triangle (p_h i) q (p_h j); rwa [dist_comm (p_h i) q] at this
    linarith [hρlt i, hρlt j, hrc0 i]
  -- Pick single `r_lo ∈ (0, 1)` below BOTH `f '' (parabLens2D \ ⋃ ball)` AND every `Set.range (H i)`:
  let K_ext_dom : Set (Euc 2) := parabLens2D \ ⋃ i : Fin Fs.card, Metric.ball (p_h i) (ρ i)
  have hKext_cpt : IsCompact K_ext_dom :=
    isCompact_parabLens2D.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  let K_chk : Set M := f '' K_ext_dom ∪ ⋃ i : Fin Fs.card, Set.range (H i)
  have hKchk_cpt : IsCompact K_chk :=
    (hKext_cpt.image_of_continuousOn (hf_cont.mono Set.sdiff_subset)).union
      (isCompact_iUnion fun i => isCompact_range (H i).continuous)
  have hKchk_disj_core : Disjoint K_chk K_core := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨x', _⟩, ⟨hx'A, rfl⟩, rfl⟩, hyeq⟩
    rcases hy with ⟨q, ⟨hqL, hqout⟩, rfl⟩ | hHu
    · have hqS : q ∈ S_hit := ⟨hqL, x', hx'A, hyeq.symm⟩
      let i := eF.symm ⟨q, hShit_fin.mem_toFinset.mpr hqS⟩
      have hpi : p_h i = q := congrArg Subtype.val (eF.apply_symm_apply _)
      exact hqout (Set.mem_iUnion.mpr ⟨i, hpi ▸ Metric.mem_ball_self (hρ0 i)⟩)
    · rcases Set.mem_iUnion.mp hHu with ⟨i, ⟨t, z⟩, rfl⟩
      obtain ⟨u, hu, v, hv0, hvle, hHuv⟩ := hH_in i t z
      have hEq := hFull_inj
        (hNf_sub_big ⟨(u, v), ⟨hA_sub_cth (interior_subset hu), mem_closedBall_zero_iff.mpr (by linarith [hr₀le i])⟩, rfl⟩)
        (hNf_sub_big ⟨(x', 0), ⟨hA_sub_cth hx'A, by rw [mem_closedBall_zero_iff, norm_zero]; linarith⟩, rfl⟩)
        (hHuv.symm.trans hyeq.symm)
      have hvz : v = 0 := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
      rw [hvz, norm_zero] at hv0; exact lt_irrefl 0 hv0
  let U_no : Set Euc4 := U_Ψ ∩ Ψ ⁻¹' K_chkᶜ
  have hUno_open : IsOpen U_no := hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open hKchk_cpt.isClosed.isOpen_compl
  have hA0_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) :=
    (hA_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_t, hrt0, hrt_sub⟩ := hA0_cpt.exists_thickening_subset_open hUno_open (by
    rintro _ ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
    exact ⟨hFull_sub (hNf_sub_big ⟨(x, 0), ⟨hA_sub_cth hx, by rw [mem_closedBall_zero_iff, norm_zero]; linarith⟩, rfl⟩),
      fun hm => Set.disjoint_left.mp hKchk_disj_core hm ⟨_, ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩, rfl⟩⟩)
  let r_lo : ℝ := min (1 / 2 : ℝ) (r_t / 2)
  have hrlo0 : 0 < r_lo := lt_min (by norm_num) (half_pos hrt0)
  have hrlo1 : r_lo < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hno_lo : ∀ y ∈ K_chk, y ∉ Ψ '' (euc2ProdToEuc4 '' (A ×ˢ {v : Euc 2 | ‖v‖ < r_lo})) := by
    rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_t
        (euc2ProdToEuc4 '' (A ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))) := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, v) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hn : ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
      rw [hn]; linarith [show ‖v‖ < r_lo from hv, min_le_right (1 / 2 : ℝ) (r_t / 2)]
    exact (hrt_sub hth).2 hy
  obtain ⟨P, hP_out, hP_push, hP_box, hP_clr⟩ := r2b_chart_radial_pushout_box hUΨ_open hΨ_cd hΨ_bij
    hA_cpt hA_ne hδu0 hrlo0 hrlo1 hε0 (hNf_sub_big.trans hFull_sub) (hFull_inj.mono hNf_sub_big)
  -- Patch each hit disc on `P ∘ f`:
  have hD_each : ∀ i : Fin Fs.card, ∃ D_p : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_p (boundaryS1ToD2 z) = P (f (p_h i + ρ i • z.1))) ∧
      Disjoint (Set.range D_p) (K_avoid ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) ∧
      Set.range D_p ⊆ U_shell := by
    intro i
    obtain ⟨D_mer, hDm_b, hDm_av, hDm_sh⟩ := hCap (x_h i) (hx_int i)
    let PH : C(unitInterval × BoundaryS1, M) := P.comp (H i)
    have hPH_sph : ∀ t z, ∃ u ∈ interior A, ∃ w : BoundaryS1,
        PH (t, z) = Ψ (euc2ProdToEuc4 (u, (1 + ε) • w.1)) := fun t z => by
      obtain ⟨u, hu, v, hv0, hvle, hHuv⟩ := hH_in i t z
      have hv_ge : r_lo ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact hno_lo (H i (t, z)) (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨t, z⟩, rfl⟩))
          ⟨_, ⟨(u, v), ⟨interior_subset hu, hlt⟩, rfl⟩, hHuv.symm⟩
      refine ⟨u, hu, ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv0.le),
          inv_mul_cancel₀ hv0.ne']⟩, ?_⟩
      change P (H i (t, z)) = _
      rw [hHuv, hP_push u (interior_subset hu) v hv_ge (by linarith [hr₀le i])]
      congr 1; apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
      change ((1 + ε) / ‖v‖) • v = (1 + ε) • (‖v‖⁻¹ • v)
      rw [smul_smul, div_eq_mul_inv]
    have hPH1 : ∀ z : BoundaryS1,
        PH (1, z) = Ψ (euc2ProdToEuc4 (x_h i, (1 + ε) • (if sgn i then z else r2bReflS1 z).1)) := fun z => by
      let wz := if sgn i then z else r2bReflS1 z
      have hnw : ‖r₀ i • wz.1‖ = r₀ i := by
        rw [norm_smul, Real.norm_of_nonneg (hr₀0 i).le, norm_eq_one_of_boundaryS1 wz, mul_one]
      have hrge : r_lo ≤ r₀ i := by
        by_contra hlt; push Not at hlt
        exact hno_lo (H i (1, z)) (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨1, z⟩, rfl⟩))
          ⟨_, ⟨(x_h i, r₀ i • wz.1), ⟨interior_subset (hx_int i), show ‖r₀ i • wz.1‖ < r_lo by rwa [hnw]⟩, rfl⟩, (hH1 i z).symm⟩
      change P (H i (1, z)) = _
      rw [hH1 i z, hP_push (x_h i) (interior_subset (hx_int i)) _ (by rwa [hnw]) (by rw [hnw]; linarith [hr₀le i]),
        hnw, smul_smul, div_mul_cancel₀ _ (hr₀0 i).ne']
    obtain ⟨D_p, hDp_b, hDp_sub⟩ := r2b_transverse_hit_meridian_cap_glue (Ψ := Ψ) (f := P ∘ f)
      (r₀ := 1 + ε) PH (fun z => congrArg P (hH0 i z)) hPH1 D_mer hDm_b
    refine ⟨D_p, hDp_b, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun y hy hbad => ?_
      rcases hDp_sub hy with hD | ⟨⟨t, z⟩, rfl⟩
      · exact Set.disjoint_left.mp hDm_av hD hbad
      · obtain ⟨u, hu, w, hEq⟩ := hPH_sph t z; rw [hEq] at hbad
        have hmem_Nf : euc2ProdToEuc4 (u, (1 + ε) • w.1) ∈ N_full :=
          ⟨(u, (1 + ε) • w.1), ⟨hA_sub_cth (interior_subset hu), mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
        rcases hbad with hKa | ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hpe⟩
        · exact Set.disjoint_left.mp hNfull_avoid ⟨_, hmem_Nf, rfl⟩ hKa
        · have hze := hFull_inj (hNf_sub_big hmem_Nf)
            ⟨(u', v'), ⟨Or.inl hu', mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
            hpe.symm
          have hve := congrArg (fun q => ‖(euc4ToEuc2Prod q).2‖) hze
          simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hve
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at hve
          linarith [mem_closedBall_zero_iff.mp hv']
    · rintro y hy
      rcases hDp_sub hy with hD | ⟨⟨t, z⟩, rfl⟩
      · exact hDm_sh hD
      · obtain ⟨u, hu, w, hEq⟩ := hPH_sph t z; rw [hEq]
        exact hNfull_shell ⟨_, ⟨(u, (1 + ε) • w.1), ⟨hA_sub_cth (interior_subset hu),
          mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩, rfl⟩
  choose D_p hDp_b hDp_av hDp_sh using hD_each
  obtain ⟨f', hf'_c, _, hf'_b, hf'_rng⟩ := r2b_replace_multi_discs_on_lens
    (P.continuous.comp_continuousOn hf_cont) p_h ρ hρ0 hcb_int hBall_pw D_p hDp_b
  let B_box : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ {v : Euc 2 | r_lo / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + 2 * ε})
  have hB_sub_Nf : B_box ⊆ N_full := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, _, hv2⟩, rfl⟩; exact ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩
  refine ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (hP_out (f p) fun hm => ?_), ?_, ?_⟩
  · rcases hm with ⟨z, hz, hze⟩
    exact Set.disjoint_left.mp hf_bdry_miss ⟨p, hp, rfl⟩ ⟨z, hB_sub_Nf hz, hze⟩
  · rw [Set.disjoint_left]; rintro y hy hbad
    rcases hf'_rng hy with ⟨q, hq_ext, rfl⟩ | hDu
    · rcases hbad with hKa | ⟨_, ⟨⟨u', v'⟩, ⟨hu'F, hv'⟩, rfl⟩, hpe⟩
      · by_cases hB : f q ∈ Ψ '' B_box
        · rcases hB with ⟨z, hz, hfqz⟩
          obtain ⟨t, _, htz, hPz⟩ := hP_box z hz
          change P (f q) ∈ K_avoid at hKa
          rw [← hfqz, hPz] at hKa; exact Set.disjoint_left.mp hNfull_avoid ⟨_, hB_sub_Nf htz, rfl⟩ hKa
        · change P (f q) ∈ K_avoid at hKa
          rw [hP_out _ hB] at hKa; exact Set.disjoint_left.mp hf_avoid ⟨q, hq_ext.1, rfl⟩ hKa
      · by_cases hu'A : u' ∈ A
        · exact hP_clr (f q) (hno_lo (f q) (Or.inl ⟨q, hq_ext, rfl⟩))
            ⟨_, ⟨(u', v'), ⟨hu'A, hv'⟩, rfl⟩, hpe⟩
        · have hu'G : u' ∈ B_guard := hRim_guard ⟨hu'F, hu'A⟩
          by_cases hB : f q ∈ Ψ '' B_box
          · rcases hB with ⟨z, hz, hfqz⟩
            obtain ⟨t, _, htz, hPz⟩ := hP_box z hz
            have hze := hFull_inj (hNf_sub_big (hB_sub_Nf htz))
              ⟨(u', v'), ⟨Or.inl hu'F, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩
              (hPz.symm.trans ((congrArg P hfqz).trans hpe.symm))
            have hu_eq : (euc4ToEuc2Prod z).1 = u' := by
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hze
            rcases hz with ⟨⟨u, v⟩, ⟨_, _, hv2⟩, rfl⟩
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hu_eq; subst hu_eq
            exact Set.disjoint_left.mp hf_guard ⟨q, hq_ext.1, rfl⟩
              ⟨_, ⟨(u, v), ⟨hu'G, mem_closedBall_zero_iff.mpr hv2⟩, rfl⟩, hfqz⟩
          · change Ψ (euc2ProdToEuc4 (u', v')) = P (f q) at hpe
            rw [hP_out _ hB] at hpe
            exact Set.disjoint_left.mp hf_guard ⟨q, hq_ext.1, rfl⟩
              ⟨_, ⟨(u', v'), ⟨hu'G, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv'])⟩, rfl⟩, hpe⟩
    · rcases Set.mem_iUnion.mp hDu with ⟨i, hi⟩
      exact Set.disjoint_left.mp (hDp_av i) hi hbad
  · rintro y hy
    rcases hf'_rng hy with ⟨q, hq_ext, rfl⟩ | hDu
    · by_cases hB : f q ∈ Ψ '' B_box
      · rcases hB with ⟨z, hz, hfqz⟩
        obtain ⟨t, _, htz, hPz⟩ := hP_box z hz
        change P (f q) ∈ U_shell
        rw [← hfqz, hPz]; exact hNfull_shell ⟨_, hB_sub_Nf htz, rfl⟩
      · change P (f q) ∈ U_shell
        rw [hP_out _ hB]; exact hf_shell ⟨q, hq_ext.1, rfl⟩
    · rcases Set.mem_iUnion.mp hDu with ⟨i, hi⟩
      exact hDp_sh i hi

end RimGuardedChartPushDown

/-! ## Section 3: Generic `SmoothModelSurfaceStage4D` & Full Stage-2 `GA` Push-Down -/

section Stage2GAPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Generic `SmoothModelSurfaceStage4D` Full Push-Down (`bdyV2_surfaceStage_pushdown_one`)**:
Clears **100%** of `st.toThickened.thickening` (base including every thickened puncture seam,
then all `g` punctured tori sequentially via `s32c_trimmed_torus_pushdown_keep_closed`),
preserving closed `K_keep` (which contains `Set.range b.map`), boundary `Φ_col`, and the strict
`(c, L)`-shell! -/
theorem bdyV2_surfaceStage_pushdown_one
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_keep : Set M} (hKkeep_cl : IsClosed K_keep)
    (hBdry_sub_keep : Set.range b.map ⊆ K_keep)
    (hOpen_disj : Disjoint (st.toThickened.thickening \ Set.range b.map) K_keep)
    (hSt_shell : ∀ y ∈ st.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_keep)
    (hΦ_disj_st : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) st.toThickened.thickening)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) K_keep)
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBaseCap : ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) (K_keep ∪ st.toThickened.thickening) ∧
          ∀ y ∈ Set.range D, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hTorCap : ∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) (K_keep ∪ st.toThickened.thickening) ∧
          ∀ y ∈ Set.range D, dist (r p₀) (r y) < c * η_r2W (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_keep ∪ st.toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  classical
  let g := st.toThickened.genus
  have hgp : 1 ≤ g := st.genus_pos
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let A_full : Set (Euc 2) :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
  have hAfull_eq : euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2) =
      handleToEuc4 '' puncturedDiscBase g hgp := by
    ext x; constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hup⟩, hv⟩, rfl⟩
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hup, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩
  have hAfull_cl : IsClosed A_full := by
    have : A_full = {u : Euc 2 | ‖u‖ ≤ 1} ∩
        ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A_full]
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter <|
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hAfull_cpt : IsCompact A_full :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAfull_cl fun _ h =>
      mem_closedBall_zero_iff.mpr h.1
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hgp) := by
    rw [← hAfull_eq]; exact (hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let K_base : Set M := st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp)
  have hKbase_cpt : IsCompact K_base :=
    hPB_cpt.image_of_continuousOn (st.contMDiffOn_baseMap.continuousOn.mono st.base_subset_dom)
  have hKbase_sub_st : K_base ⊆ st.toThickened.thickening := by
    rw [st.thickening_eq]; exact Set.subset_union_left
  -- **Step 1: Clear 100% of `K_base` (including every thickened puncture seam!)**
  have hBaseCleared : ∃ f_b : Euc 2 → M,
      ContinuousOn f_b parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_b p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_b '' parabLens2D) (K_keep ∪ K_base) ∧
      (∀ p ∈ parabLens2D, f_b p ∈ U_sh) := by
    -- Outer rim margin `η_rim ∈ (0, 1/4)` avoided by `f '' parabLens2D`!
    have hf_cpt : IsCompact (f '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hf_cont
    let S_bdy : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2)
    have hSbdy_cpt : IsCompact S_bdy :=
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    have hSbdy_sub : S_bdy ⊆ st.baseOpenDom ∩ st.baseMap ⁻¹' (f '' parabLens2D)ᶜ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let q : attachingRegion := ⟨(⟨u, Metric.sphere_subset_closedBall hu⟩, ⟨v, hv⟩), hu⟩
      have hq_pb := bdyV2_outerHalf_mem_puncturedDiscBase hgp (p := q.1)
        (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)
      refine ⟨st.base_subset_dom ⟨q.1, hq_pb, rfl⟩, fun hm => ?_⟩
      exact Set.disjoint_left.mp hf_disj hm (hBdry_sub_keep ⟨q, (st.agrees_b q).symm⟩)
    obtain ⟨r_rim, hrrim0, hrrim_sub⟩ := hSbdy_cpt.exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        hf_cpt.isClosed.isOpen_compl) hSbdy_sub
    let η_rim : ℝ := min (1 / 4 : ℝ) (r_rim / 2)
    have hηr0 : 0 < η_rim := lt_min (by norm_num) (half_pos hrrim0)
    have hηr_le : η_rim ≤ 1 / 4 := min_le_left _ _
    let B_guard : Set (Euc 2) := {u : Euc 2 | 1 - η_rim ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
    have hBg_cpt : IsCompact B_guard :=
      (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun _ h => mem_closedBall_zero_iff.mpr h.2
    have hBg_sub_Afull : B_guard ⊆ A_full := fun u hu => by
      refine ⟨hu.2, fun j₂ => ?_⟩
      by_contra hlt; push Not at hlt
      linarith [punctureBall_norm_lt_quarter hgp j₂ hlt.le, hu.1, hηr_le]
    have hBg_disj_f : Disjoint (f '' parabLens2D) (st.baseMap '' (euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2))) := by
      rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      have hu_pos : 0 < ‖u‖ := by linarith [hu.1, hηr_le]
      let u1 : Euc 2 := ‖u‖⁻¹ • u
      have hu1_s : u1 ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      have hdist : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u1, v)) < r_rim := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u1, v) = euc2ProdToEuc4 (u - u1, 0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u - u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have heq : u - u1 = (‖u‖ - 1) • u1 := by
          dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
        have hnu : ‖u - u1‖ = 1 - ‖u‖ := by
          rw [heq, norm_smul, mem_sphere_zero_iff_norm.mp hu1_s, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith [hu.2])]; ring
        have hne : ‖euc2ProdToEuc4 (u - u1, 0)‖ = 1 - ‖u‖ := by
          rw [← hnu]; nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u1, 0)), norm_nonneg (u - u1)]
        rw [hne]; linarith [hu.1, min_le_right (1 / 4 : ℝ) (r_rim / 2)]
      exact (hrrim_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u1, v), ⟨hu1_s, hv⟩, rfl⟩, hdist⟩)).2 hy
    let K_guard : Set M := st.baseMap '' (euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2))
    have hKg_cpt : IsCompact K_guard :=
      ((hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
        (st.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨p, hp, hpe⟩ =>
          st.base_subset_dom (hAfull_eq ▸ ⟨p, ⟨hBg_sub_Afull hp.1, hp.2⟩, hpe⟩))
    obtain ⟨δ_g, hδg0, hδg⟩ := bdyV2_exists_pos_dist_compact_closed hf_cpt hKg_cpt.isClosed hBg_disj_f
    -- Trimmed base `A := {u ∈ A_full | ‖u‖ ≤ 1 - η_rim / 2}` (includes ALL `g` puncture seams!)
    let A : Set (Euc 2) :=
      {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2 ∧ ∀ j₂ : Fin g, punctureRadius g ≤ ‖u - punctureCenter g j₂‖}
    have hA_sub_full : A ⊆ A_full := fun u hu => ⟨by linarith [hu.1], hu.2⟩
    have hRim_guard : A_full \ A ⊆ B_guard := fun u ⟨h1, h2⟩ => by
      refine ⟨?_, h1.1⟩; by_contra hlt; push Not at hlt
      exact h2 ⟨by linarith, h1.2⟩
    have hA_cl : IsClosed A := by
      have : A = {u : Euc 2 | ‖u‖ ≤ 1 - η_rim / 2} ∩
          ⋂ j₂ : Fin g, {u : Euc 2 | punctureRadius g ≤ ‖u - punctureCenter g j₂‖} := by ext; simp [A]
      rw [this]
      exact (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hA_cpt : IsCompact A := hAfull_cpt.of_isClosed_subset hA_cl hA_sub_full
    have hA_ne : A.Nonempty := by
      refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 0], ?_, fun j₂ => ?_⟩
      · have : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ = 1 / 2 := by
          have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
          nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
        linarith [hηr_le]
      · by_contra hlt; push Not at hlt
        have hq := punctureBall_norm_lt_quarter hgp j₂ hlt.le
        have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc 2)]
    -- Smooth finite disc cover of `A` inside `U_g := {u | euc2ProdToEuc4 (u, 0) ∈ st.baseOpenDom}`:
    let U_g : Set (Euc 2) := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' st.baseOpenDom
    have hUg_open : IsOpen U_g :=
      st.isOpen_baseOpenDom.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hAUg : A ⊆ U_g := fun u hu => st.base_subset_dom (hAfull_eq ▸
      ⟨(u, 0), ⟨hA_sub_full hu, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩)
    obtain ⟨B_n, surf, hsurf_cd, hsurf_tr⟩ := r2b_chart_local_transv_cover hUg_open hA_cpt hAUg
      (st.contMDiffOn_baseMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
        fun _ hu => hu)
    -- Re-smooth `f` (`δ_C0 = δ_g / 2`), transverse to `surf` on `K_base`, avoiding all 1D seam circles!
    let seamCur : Fin g → Euc 1 → M := fun j₂ s =>
      st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1, 0))
    obtain ⟨W, _, U_f, _, _, hUf_open, hLens_Uf, hW_cd, hW_bdry, hW_keep, hW_sh, hW_tr, hW_seam, hW_c0⟩ :=
      bdyV2_resmooth_transv_miss_curves hr hc hL hcL hη_lip hKkeep_cl hρc0 hρc1
        hΦ_sm hΦ_inj hΦ_bij hΦ_disj_keep hΦ_shell hf_cont hf_bdry hf_disj hf_shell
        (half_pos hδg0) hKbase_cpt.isClosed
        (fun p _ hm hkb => Set.disjoint_left.mp hΦ_disj_st ⟨_, hm, rfl⟩ (hKbase_sub_st hkb))
        (fun z hz hkb => Set.disjoint_left.mp hΦ_disj_st ⟨z, hz, rfl⟩ (hKbase_sub_st hkb))
        hsurf_cd (K_c := fun _ => Metric.closedBall (0 : Euc 1) Real.pi) (curve := seamCur)
        (fun _ => isCompact_closedBall _ _)
        (fun j₂ => (bdyV2_stage_seam_curve_smooth st j₂).1)
        (fun j₂ s _ => by
          obtain ⟨_, hmem, _⟩ := bdyV2_stage_seam_curve_smooth st j₂
          -- `seamCur j₂ s ∈ K_base`:
          have hsm := (bdyV2_stage_seam_curve_smooth st j₂).2.1 s
          rw [st.thickening_eq] at hsm
          rcases hsm.1 with hb | htor
          · exact hb
          · -- directly via `punctureSeam_subset_puncturedDiscBase`:
            have hd : ‖(punctureCenter g j₂ + punctureRadius g • (r2bUnitCircle (s 0)).1) -
                punctureCenter g j₂‖ = punctureRadius g := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
                norm_eq_one_of_boundaryS1, mul_one]
            exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr
                ((punctureBall_norm_lt_quarter hgp j₂ hd.le).le.trans (by norm_num))⟩,
                ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              punctureSeam_subset_puncturedDiscBase hgp j₂ hd, rfl⟩, rfl⟩)
    -- `W.wCore '' parabLens2D` misses `K_guard`, so it misses `B_guard × closedBall 0 (1 + 2 * ε)` for small `ε`!
    have hW_cpt : IsCompact (W.wCore '' parabLens2D) :=
      isCompact_parabLens2D.image_of_continuousOn (hW_cd.continuousOn.mono hLens_Uf)
    have hW_disj_Kg : Disjoint (W.wCore '' parabLens2D) K_guard := by
      rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
      linarith [dist_comm (W.wCore p) (f p), hW_c0 p hp, hδg (f p) ⟨p, hp, rfl⟩ (W.wCore p) hy]
    obtain ⟨r_inj, hrinj0, hrinj_dom, hrinj⟩ := r2b_injOn_open_nhds_of_compact
      st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
      st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
    let K_bdryW : Set M := W.wCore '' parabLensBdry2D
    have hBdry2D_cpt : IsCompact parabLensBdry2D := by
      have hcl : IsClosed parabLensBdry2D :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
            (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2)))
      exact isCompact_parabLens2D.of_isClosed_subset hcl fun q hq => by
        refine ⟨hq.1, ?_, ?_⟩
        · rcases hq.2 with h | h
          · linarith
          · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
            linarith
        · rcases hq.2 with h | h
          · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
            linarith
          · linarith
    have hKbdryW_cpt : IsCompact K_bdryW :=
      hBdry2D_cpt.image_of_continuousOn
        ((hW_cd.continuousOn.mono hLens_Uf).mono fun q hq => by
          refine ⟨hq.1, ?_, ?_⟩
          · rcases hq.2 with h | h
            · linarith
            · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
              linarith
          · rcases hq.2 with h | h
            · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
              linarith
            · linarith)
    have hAD_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ ClosedD2)) :=
      (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    let U_col : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_sh ∩ K_keepᶜ ∩ K_bdryWᶜ)
    have hUcol_open : IsOpen U_col := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
      st.isOpen_baseOpenDom ((hUsh_open.inter hKkeep_cl.isOpen_compl).inter hKbdryW_cpt.isClosed.isOpen_compl)
    obtain ⟨r_col, hrcol0, hrcol_sub⟩ := hAD_cpt.exists_thickening_subset_open hUcol_open (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (hA_sub_full hu).1⟩, ⟨v, hv⟩)
      have hp_pb : p ∈ puncturedDiscBase g hgp := hu.2
      have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening :=
        hKbase_sub_st ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩
      refine ⟨st.base_subset_dom ⟨p, hp_pb, rfl⟩, ⟨⟨hSt_shell _ hth,
        Set.disjoint_left.mp hOpen_disj ⟨hth, bdyV2_stage_basePt_not_bdry' st hp_pb (by linarith [hu.1])⟩⟩, ?_⟩⟩
      rintro ⟨q, hq, hqe⟩
      rw [hW_bdry q hq] at hqe
      exact Set.disjoint_left.mp hΦ_disj_st
        ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨by simp, by simp, hq.1, hq.2⟩, rfl⟩ (hqe ▸ hth))
    let BgD_cpt : IsCompact (euc2ProdToEuc4 '' (B_guard ×ˢ ClosedD2)) :=
      (hBg_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r_bg, hrbg0, hrbg_sub⟩ := BgD_cpt.exists_thickening_subset_open
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom
        hW_cpt.isClosed.isOpen_compl)
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact ⟨st.base_subset_dom (hAfull_eq ▸ ⟨(u, v), ⟨hBg_sub_Afull hu, hv⟩, rfl⟩),
            fun hm => Set.disjoint_left.mp hW_disj_Kg hm ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩)
    let δ_u : ℝ := min (r_inj / 4) (r_col / 4)
    let ε : ℝ := min (r_inj / 8) (min (r_col / 8) (r_bg / 4))
    have hδu0 : 0 < δ_u := lt_min (by positivity) (by positivity)
    have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hth_v : ∀ (u v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
        ∃ v0 : Euc 2, v0 ∈ ClosedD2 ∧ dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (u, v0)) ≤ 2 * ε := by
      intro u v hv
      by_cases h1 : ‖v‖ ≤ 1
      · exact ⟨v, mem_closedBall_zero_iff.mpr h1, by simp; linarith⟩
      · push Not at h1
        let v0 : Euc 2 := ‖v‖⁻¹ • v
        refine ⟨v0, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]), ?_⟩
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v0) = euc2ProdToEuc4 (0, v - v0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (0, v - v0)‖ ^ 2 = ‖v - v0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have hvn : ‖v - v0‖ = ‖v‖ - 1 := by
          have : v - v0 = (‖v‖ - 1) • v0 := by
            dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
          rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
            norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith), mul_one]
        nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v - v0)), norm_nonneg (v - v0)]
    have hcth_dist : ∀ u ∈ Metric.cthickening δ_u A, ∃ a ∈ A, dist u a ≤ δ_u := fun u hu => by
      obtain ⟨a, ha, hae⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
      exact ⟨a, ha, hae ▸ ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)⟩
    have hNf_in_col : ∀ z ∈ euc2ProdToEuc4 '' (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)),
        z ∈ U_col ∧ z ∈ Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      obtain ⟨a, ha, hua⟩ := hcth_dist u hu
      obtain ⟨v0, hv0, hvv⟩ := hth_v a v (mem_closedBall_zero_iff.mp hv)
      have hdu : dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (a, v)) ≤ δ_u := by
        rw [dist_eq_norm]
        have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (a, v) = euc2ProdToEuc4 (u - a, 0) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (u - a, 0)‖ ^ 2 = ‖u - a‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have : ‖u - a‖ ≤ δ_u := by simpa [dist_eq_norm] using hua
        nlinarith [norm_nonneg (euc2ProdToEuc4 (u - a, 0)), norm_nonneg (u - a)]
      have hdt := (dist_triangle _ (euc2ProdToEuc4 (a, v)) _).trans (add_le_add hdu hvv)
      have hδ_rc : δ_u ≤ r_col / 4 := min_le_right _ _
      have hδ_ri : δ_u ≤ r_inj / 4 := min_le_left _ _
      have hε_rc : ε ≤ r_col / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_ri : ε ≤ r_inj / 8 := min_le_left _ _
      refine ⟨hrcol_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(a, v0), ⟨ha, hv0⟩, rfl⟩,
          hdt.trans_lt (by linarith)⟩),
        Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(a, v0), ⟨hA_sub_full ha, hv0⟩, rfl⟩,
          hdt.trans_lt (by linarith)⟩⟩
    have hBig_in_rinj : euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ
        Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
        Metric.thickening r_inj (handleToEuc4 '' puncturedDiscBase g hgp) := by
      rintro _ ⟨⟨u, v⟩, ⟨hu | hu, hv⟩, rfl⟩
      · obtain ⟨v0, hv0, hvv⟩ := hth_v u v (mem_closedBall_zero_iff.mp hv)
        have hε_ri : ε ≤ r_inj / 8 := min_le_left _ _
        exact Metric.mem_thickening_iff.mpr ⟨_, hAfull_eq ▸ ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩,
          hvv.trans_lt (by linarith)⟩
      · exact (hNf_in_col _ ⟨(u, v), ⟨hu, hv⟩, rfl⟩).2
    have hA_int_eq : ∀ u ∈ A, ‖u‖ < 1 - η_rim / 2 →
        (∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖) → u ∈ interior A := fun u _ h1 h2 => by
      let O_set : Set (Euc 2) := {w : Euc 2 | ‖w‖ < 1 - η_rim / 2} ∩
          ⋂ j₂ : Fin g, {w : Euc 2 | punctureRadius g < ‖w - punctureCenter g j₂‖}
      have hO : IsOpen O_set :=
        (isOpen_lt continuous_norm continuous_const).inter <|
          isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      exact mem_interior.mpr ⟨O_set, fun w ⟨hw1, hw2⟩ => ⟨hw1.le, fun j₂ =>
        (Set.mem_iInter.mp hw2 j₂).le⟩, hO, ⟨h1, Set.mem_iInter.mpr h2⟩⟩
    have hInt_props : ∀ u ∈ interior A, ‖u‖ < 1 - η_rim / 2 ∧
        ∀ j₂ : Fin g, punctureRadius g < ‖u - punctureCenter g j₂‖ := fun u hu => by
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
      constructor
      · by_cases hu0 : u = 0
        · subst hu0; simp; linarith [hηr_le]
        · have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu0
          let u' := (1 + (δ / 2) / ‖u‖) • u
          have hu'A : u' ∈ A := interior_subset (hδ (by
            rw [Metric.mem_ball, dist_eq_norm, show u' - u = ((δ / 2) / ‖u‖) • u by dsimp only [u']; module,
              norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hup.ne']; linarith))
          have hnu' : ‖u'‖ = ‖u‖ + δ / 2 := by
            dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
              div_mul_cancel₀ _ hup.ne']
          linarith [hu'A.1]
      · intro j₂
        have huA := interior_subset hu
        have hne : u - punctureCenter g j₂ ≠ 0 :=
          norm_pos_iff.mp (lt_of_lt_of_le (punctureRadius_pos hgp) (huA.2 j₂))
        have hdp : 0 < ‖u - punctureCenter g j₂‖ := norm_pos_iff.mpr hne
        let t := min (δ / 2) (‖u - punctureCenter g j₂‖ / 2)
        have ht0 : 0 < t := lt_min (half_pos hδ0) (half_pos hdp)
        let u' := u - (t / ‖u - punctureCenter g j₂‖) • (u - punctureCenter g j₂)
        have hu'A : u' ∈ A := interior_subset (hδ (by
          rw [Metric.mem_ball, dist_eq_norm, show u' - u = -((t / ‖u - punctureCenter g j₂‖) •
              (u - punctureCenter g j₂)) by dsimp only [u']; abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hdp.ne']
          linarith [min_le_left (δ / 2) (‖u - punctureCenter g j₂‖ / 2)]))
        have hd' : ‖u' - punctureCenter g j₂‖ = ‖u - punctureCenter g j₂‖ - t := by
          have : u' - punctureCenter g j₂ =
              (1 - t / ‖u - punctureCenter g j₂‖) • (u - punctureCenter g j₂) := by
            dsimp only [u']; module
          have hnn : 0 ≤ 1 - t / ‖u - punctureCenter g j₂‖ := by
            rw [sub_nonneg, div_le_one hdp]; linarith [min_le_right (δ / 2) (‖u - punctureCenter g j₂‖ / 2)]
          rw [this, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul, div_mul_cancel₀ _ hdp.ne']
        linarith [hu'A.2 j₂]
    obtain ⟨f_b, hfb_c, hfb_b, hfb_av, hfb_sh⟩ := bdyV2_single_chart_pushdown_rim_guard
      st.isOpen_baseOpenDom st.contMDiffOn_baseMap st.bij_fderiv_baseMap
      hA_cpt hA_ne hA_sub_full hRim_guard hδu0 hε0
      (hBig_in_rinj.trans hrinj_dom) (hrinj.mono hBig_in_rinj)
      hUf_open hLens_Uf hW_cd hW_keep (U_shell := U_sh)
      (fun y hy => by rcases hy with ⟨p, hp, rfl⟩; exact hW_sh p hp)
      (Set.disjoint_left.mpr fun y hy hm => by
        rcases hm with ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
        obtain ⟨v0, hv0, hvv⟩ := hth_v u v (mem_closedBall_zero_iff.mp hv)
        exact (hrbg_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(u, v0), ⟨hu, hv0⟩, rfl⟩,
          hvv.trans_lt (by
            have hε_bg : ε ≤ r_bg / 4 := (min_le_right _ _).trans (min_le_right _ _)
            linarith)⟩)).2 hy)
      (Set.disjoint_left.mpr fun y hy hK => by
        rcases hy with ⟨z, hz, rfl⟩; exact (hNf_in_col z hz).1.2.1.2 hK)
      (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; exact (hNf_in_col z hz).1.2.1.1)
      (Set.disjoint_left.mpr fun y hy hm => by
        rcases hm with ⟨z, hz, rfl⟩; exact (hNf_in_col z hz).1.2.2 hy)
      (fun p hp x hx hfx => hA_int_eq x hx (lt_of_le_of_ne hx.1 fun heq => by
        have hxBg : x ∈ B_guard := ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp hW_disj_Kg ⟨p, hp, rfl⟩
          ⟨_, ⟨(x, 0), ⟨hxBg, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hfx.symm⟩)
        (fun j₂ => lt_of_le_of_ne (hx.2 j₂) fun heq => by
          obtain ⟨s, hs, hse⟩ := (bdyV2_stage_seam_curve_smooth st j₂).2.2 x heq.symm
          exact hW_seam j₂ p hp s hs (hfx.trans hse)))
      (fun p hp x hx hfx => hsurf_tr W.wCore p (hW_tr p hp
        ⟨_, hAfull_eq ▸ ⟨(x, 0), ⟨hA_sub_full hx, mem_closedBall_zero_iff.mpr (by simp)⟩, rfl⟩, hfx.symm⟩) x hx)
      (fun x hx => by
        obtain ⟨hx1, hx2⟩ := hInt_props x hx
        obtain ⟨D, hDb, hDav, hDsh⟩ := bdyV2_lift_stage_base_cap_radius st hε0
          (K_bad := K_keep ∪ K_base) (U_shell := U_sh)
          (fun s hs1 hs2 w => (hNf_in_col _ ⟨(x, s • w.1), ⟨Metric.self_subset_cthickening A (interior_subset hx),
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩).1.1)
          (fun s hs1 hs2 w => by
            have hmem : euc2ProdToEuc4 (x, s • w.1) ∈ euc2ProdToEuc4 ''
                (Metric.cthickening δ_u A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
              ⟨(x, s • w.1), ⟨Metric.self_subset_cthickening A (interior_subset hx),
                mem_closedBall_zero_iff.mpr (by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
            refine ⟨fun hm => hm.elim (hNf_in_col _ hmem).1.2.1.2 fun hkb => ?_, (hNf_in_col _ hmem).1.2.1.1⟩
            change st.baseMap (euc2ProdToEuc4 (x, s • w.1)) ∈
              st.baseMap '' (handleToEuc4 '' puncturedDiscBase g hgp) at hkb
            rw [← hAfull_eq] at hkb
            rcases hkb with ⟨_, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩, hpe⟩
            have hze := hrinj (hNf_in_col _ hmem).2
              (Metric.self_subset_thickening hrinj0 _ (hAfull_eq ▸ ⟨(u', v'), ⟨hu', hv'⟩, rfl⟩)) hpe.symm
            have hve := congrArg (fun q => ‖(euc4ToEuc2Prod q).2‖) hze
            simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hve
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at hve
            linarith [mem_closedBall_zero_iff.mp hv'])
          (by
            obtain ⟨rm, hrm0, hD⟩ := hBaseCap x (by linarith) hx2
            exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
              obtain ⟨D, h1, h2, h3⟩ := hD r₀ hr0 hrle
              exact ⟨D, h1, h2.mono_right (Set.union_subset_union_right _ hKbase_sub_st), fun _ hy => h3 _ hy⟩⟩)
        exact ⟨D, hDb, by rwa [hAfull_eq], hDsh⟩)
    exact ⟨f_b, hfb_c, fun p hp => (hfb_b p hp).trans (hW_bdry p hp), by rwa [hAfull_eq] at hfb_av,
      fun p hp => hfb_sh ⟨p, hp, rfl⟩⟩
  obtain ⟨f_b, hfb_c, hfb_b, hfb_av, hfb_sh⟩ := hBaseCleared
  -- **Step 2: Sequentially clear all `g` punctured tori `st.torusMap j₂ '' modelPuncturedTorus4D`!**
  have hTorLoop : ∀ k : ℕ, k ≤ g →
      ∃ fk : Euc 2 → M,
        ContinuousOn fk parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, fk p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (fk '' parabLens2D) (K_keep ∪ K_base ∪
          ⋃ (j₂ : Fin g) (_ : j₂.1 < k), st.torusMap j₂ '' modelPuncturedTorus4D) ∧
        (∀ p ∈ parabLens2D, fk p ∈ U_sh) := by
    intro k; induction k with
    | zero =>
      intro _; refine ⟨f_b, hfb_c, hfb_b, ?_, hfb_sh⟩
      simpa using hfb_av
    | succ k ih =>
      intro hk_le
      obtain ⟨fk, hfk_c, hfk_b, hfk_av, hfk_sh⟩ := ih (Nat.le_of_succ_le hk_le)
      let j₂ : Fin g := ⟨k, hk_le⟩
      let K_prev : Set M := K_keep ∪ K_base ∪
        ⋃ (j₃ : Fin g) (_ : j₃.1 < k), st.torusMap j₃ '' modelPuncturedTorus4D
      have hKprev_cl : IsClosed K_prev :=
        (hKkeep_cl.union hKbase_cpt.isClosed).union <|
          isClosed_iUnion_of_finite fun j₃ => isClosed_iUnion_of_finite fun _ =>
            (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
              ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
      have hT_cpt : IsCompact (st.torusMap j₂ '' modelPuncturedTorus4D) :=
        s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          ((st.contMDiffOn_torusMap j₂).continuousOn.mono (st.torus_subset_dom j₂))
      have hT_sub_st : st.torusMap j₂ '' modelPuncturedTorus4D ⊆ st.toThickened.thickening := by
        rw [st.thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₂, hy⟩)
      -- Seam avoidance gives `η_Q > 0` strictly avoiding `{Q ≤ 1/16 + η_Q} × ClosedD2`!
      have hfk_cpt : IsCompact (fk '' parabLens2D) := isCompact_parabLens2D.image_of_continuousOn hfk_c
      let S_seam : Set (BoundaryS1 × BoundaryS1) := torusPuncturedBdry
      have hSseam_cpt : IsCompact S_seam := v0_isCompact_torusPunctured2D.of_isClosed_subset
        (isClosed_eq
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
          continuous_const)
        (fun _ h => le_of_eq h.symm)
      have hSeam_in_base : ∀ (q : BoundaryS1 × BoundaryS1) (v : ClosedD2), q ∈ torusPuncturedBdry →
          st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) ∈ K_base := fun q v hq => by
        let α := (st.seamParam j₂).symm ⟨q, hq⟩
        have hsp : (st.seamParam j₂ α).1 = q := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
        have hgl := st.seam_glue j₂ ⟨(boundaryS1ToD2 α, v), α.2⟩
        have hd : ‖(punctureCenter g j₂ + punctureRadius g • α.1) - punctureCenter g j₂‖ =
            punctureRadius g := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hgp).le,
            norm_eq_one_of_boundaryS1, mul_one]
        have hgl' : st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + punctureRadius g • α.1, v.1)) =
            st.torusMap j₂ (torusThickMap q.1.1 q.2.1 v.1) := by
          refine hgl.trans ?_
          congr 1; apply congrArg (fun p : BoundaryS1 × BoundaryS1 => torusThickMap p.1.1 p.2.1 v.1) hsp
        rw [← hgl']
        exact ⟨_, ⟨(⟨_, mem_closedBall_zero_iff.mpr
            ((punctureBall_norm_lt_quarter hgp j₂ hd.le).le.trans (by norm_num))⟩, v),
          punctureSeam_subset_puncturedDiscBase hgp j₂ hd, rfl⟩, rfl⟩
      have hEx_ηQ : ∃ η_Q > 0, Disjoint (fk '' parabLens2D)
          (st.torusMap j₂ '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
              torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
            ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
              ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q} ×ˢ Set.univ))) := by
        let Q_fn : (BoundaryS1 × BoundaryS1) × ClosedD2 → ℝ := fun p =>
          ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2
        have hQ_cont : Continuous Q_fn :=
          ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))
        let h_map : (BoundaryS1 × BoundaryS1) × ClosedD2 → Euc4 := fun p =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1
        have hm_c : Continuous h_map := s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd))
        let S_hitT : Set ((BoundaryS1 × BoundaryS1) × ClosedD2) :=
          {p | p.1 ∈ torusPunctured2D ∧ st.torusMap j₂ (h_map p) ∈ fk '' parabLens2D}
        have hdom_sub : torusPunctured2D ×ˢ (Set.univ : Set ClosedD2) ⊆ h_map ⁻¹' st.torusOpenDom j₂ :=
          fun p hp => st.torus_subset_dom j₂ ⟨p, ⟨hp.1, trivial⟩, rfl⟩
        have hSt_cpt : IsCompact S_hitT := by
          have hc_on : ContinuousOn (fun p => st.torusMap j₂ (h_map p))
              (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
            (st.contMDiffOn_torusMap j₂).continuousOn.comp hm_c.continuousOn hdom_sub
          have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
          have hP_cpt : IsCompact (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) :=
            v0_isCompact_torusPunctured2D.prod isCompact_univ
          have hSeq : S_hitT = (torusPunctured2D ×ˢ (Set.univ : Set ClosedD2)) ∩
              (fun p => st.torusMap j₂ (h_map p)) ⁻¹' (fk '' parabLens2D) := by
            ext p; simp [S_hitT]
          rw [hSeq]
          exact hP_cpt.of_isClosed_subset
            (hc_on.preimage_isClosed_of_isClosed hP_cpt.isClosed hfk_cpt.isClosed)
            Set.inter_subset_left
        by_cases hne : S_hitT.Nonempty
        · obtain ⟨p_m, hpm, hmin⟩ := hSt_cpt.exists_isMinOn hne hQ_cont.continuousOn
          have hgt : 1 / 16 < Q_fn p_m := lt_of_le_of_ne hpm.1 fun heq =>
            Set.disjoint_left.mp hfk_av hpm.2 (Or.inl (Or.inr (hSeam_in_base p_m.1 p_m.2 heq.symm)))
          refine ⟨(Q_fn p_m - 1 / 16) / 2, by linarith, Set.disjoint_left.mpr ?_⟩
          rintro _ hy ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, _⟩, rfl⟩, rfl⟩
          linarith [show Q_fn p_m ≤ Q_fn p from hmin ⟨hp1, hy⟩]
        · refine ⟨1 / 16, by norm_num, Set.disjoint_left.mpr ?_⟩
          rintro _ hy ⟨_, ⟨p, ⟨⟨hp1, _⟩, _⟩, rfl⟩, rfl⟩
          exact hne ⟨p, hp1, hy⟩
      obtain ⟨η_Q, hηQ0, hηQ_disj⟩ := hEx_ηQ
      let S_trim : Set (BoundaryS1 × BoundaryS1) :=
        {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
      have hStrim_cpt : IsCompact S_trim := v0_isCompact_torusPunctured2D.of_isClosed_subset
        (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
        (fun q h => show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 by
          linarith [show 1 / 16 + η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 from h])
      let K_band : Set M := st.torusMap j₂ '' ((fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
          torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
        ({q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
          ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q} ×ˢ Set.univ))
      have hKband_cpt : IsCompact K_band := by
        have hQb_cpt : IsCompact {q : BoundaryS1 × BoundaryS1 | q ∈ torusPunctured2D ∧
            ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + η_Q} :=
          v0_isCompact_torusPunctured2D.of_isClosed_subset
            (v0_isCompact_torusPunctured2D.isClosed.inter <| isClosed_le
              ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
              continuous_const)
            fun _ h => h.1
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
        exact ((hQb_cpt.prod isCompact_univ).image (s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd)))).image_of_continuousOn
          ((st.contMDiffOn_torusMap j₂).continuousOn.mono fun _ ⟨p, hp, hpe⟩ =>
            st.torus_subset_dom j₂ ⟨p, ⟨hp.1.1, trivial⟩, hpe⟩)
      obtain ⟨δ_q, hδq0, hδq⟩ := bdyV2_exists_pos_dist_compact_closed hfk_cpt hKband_cpt.isClosed hηQ_disj
      obtain ⟨B_t, surf_t, hst_cd, hst_tr⟩ := r2b_torus_local_transv_cover
        (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) hStrim_cpt
        (fun q hq => st.torus_subset_dom j₂ ⟨(q, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
          ⟨show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 by
            linarith [show 1 / 16 + η_Q ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 from hq], trivial⟩, rfl⟩)
      have hΦ_disj_prev : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) K_prev :=
        (hΦ_disj_keep.union_right (hΦ_disj_st.mono_right hKbase_sub_st)).union_right
          (Set.disjoint_iUnion_right.mpr fun j₃ => Set.disjoint_iUnion_right.mpr fun _ =>
            hΦ_disj_st.mono_right (by rw [st.thickening_eq]; exact fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨j₃, hy⟩)))
      obtain ⟨W, _, U_f, _, _, hUf_open, hLens_Uf, hW_cd, hW_bdry, hW_prev, hW_sh, hW_tr, _, hW_c0⟩ :=
        bdyV2_resmooth_transv_miss_curves hr hc hL hcL hη_lip hKprev_cl hρc0 hρc1
          hΦ_sm hΦ_inj hΦ_bij hΦ_disj_prev hΦ_shell hfk_c hfk_b hfk_av hfk_sh
          (half_pos hδq0) hT_cpt.isClosed
          (fun p _ hm ht => Set.disjoint_left.mp hΦ_disj_st ⟨_, hm, rfl⟩ (hT_sub_st ht))
          (fun z hz ht => Set.disjoint_left.mp hΦ_disj_st ⟨z, hz, rfl⟩ (hT_sub_st ht))
          hst_cd (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
          (fun c => c.elim0) (fun c => c.elim0) (fun c => c.elim0)
      have hW_disj_band : Disjoint (W.wCore '' parabLens2D) K_band := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
        linarith [dist_comm (W.wCore p) (fk p), hW_c0 p hp, hδq (fk p) ⟨p, hp, rfl⟩ (W.wCore p) hy]
      -- Pick small `ε ∈ (0, 1/2)` for `N_trim` on `{Q ≥ 1/16 + η_Q / 2}`:
      obtain ⟨r_G, hrG0, hrG_dom, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
        (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
        (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
      let K_bdryW : Set M := W.wCore '' parabLensBdry2D
      have hBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
        have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hq.1, abs_nonneg (q 0)]
        rcases hq.2 with h | h <;> exact ⟨hq.1, by linarith, by linarith⟩
      have hKbdryW_cpt : IsCompact K_bdryW :=
        (isCompact_parabLens2D.of_isClosed_subset
          ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter <|
            (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
              (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
              (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
                (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
          hBdry2D_sub).image_of_continuousOn
          ((hW_cd.continuousOn.mono hLens_Uf).mono hBdry2D_sub)
      let S_half : Set (BoundaryS1 × BoundaryS1) :=
        {q : BoundaryS1 × BoundaryS1 | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
      have hShalf_cpt : IsCompact S_half := v0_isCompact_torusPunctured2D.of_isClosed_subset
        (isClosed_le continuous_const
          ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)))
        (fun q h => show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 by
          linarith [show 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 from h])
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      let M_half : Set Euc4 :=
        (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => torusThickMap p.1.1.1 p.1.2.1 p.2.1) ''
          (S_half ×ˢ Set.univ)
      have hMhalf_cpt : IsCompact M_half :=
        (hShalf_cpt.prod isCompact_univ).image (s32c_torusThickMap_continuous.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
            (continuous_subtype_val.comp continuous_snd)))
      let U_tc : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_sh ∩ K_prevᶜ ∩ K_bdryWᶜ)
      obtain ⟨r_tc, hrtc0, hrtc_sub⟩ := hMhalf_cpt.exists_thickening_subset_open
        ((st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage (st.isOpen_torusOpenDom j₂)
          ((hUsh_open.inter hKprev_cl.isOpen_compl).inter hKbdryW_cpt.isClosed.isOpen_compl))
        (by
          rintro _ ⟨⟨q, v⟩, ⟨hq, _⟩, rfl⟩
          have hQgt : 1 / 16 < ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 := by
            linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq]
          have hmod : torusThickMap q.1.1 q.2.1 v.1 ∈ modelPuncturedTorus4D := ⟨(q, v), ⟨hQgt.le, trivial⟩, rfl⟩
          have hth := hT_sub_st ⟨_, hmod, rfl⟩
          refine ⟨st.torus_subset_dom j₂ hmod, ⟨⟨hSt_shell _ hth, fun hm => ?_⟩, ?_⟩⟩
          · rcases hm with (hkk | hkb) | ho
            · exact Set.disjoint_left.mp hOpen_disj ⟨hth, bdyV2_stage_torusPt_not_bdry' st j₂ hmod⟩ hkk
            · exact bdyV2_stage_torusPt_not_base st j₂ hQgt v hkb
            · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hlt, hmt⟩
              exact Set.disjoint_left.mp (st.torus_pw_disjoint (show j₂ ≠ j₃ from fun h => by
                subst h; exact Nat.lt_irrefl _ hlt)) ⟨_, hmod, rfl⟩ hmt
          · rintro ⟨p, hp, hpe⟩; rw [hW_bdry p hp] at hpe
            exact Set.disjoint_left.mp hΦ_disj_st
              ⟨_, Metric.self_subset_thickening hρc0 parabLensBdry4D ⟨by simp, by simp, hp.1, hp.2⟩, rfl⟩ (hpe ▸ hth))
      let ε : ℝ := min (1 / 4 : ℝ) (min (r_G / 4) (r_tc / 4))
      have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have hε1 : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
      have htor_v : ∀ (q : BoundaryS1 × BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 + 2 * ε →
          ∃ v0 : ClosedD2, dist (torusThickMap q.1.1 q.2.1 v) (torusThickMap q.1.1 q.2.1 v0.1) ≤ ε := by
        intro q v hv
        by_cases h1 : ‖v‖ ≤ 1
        · exact ⟨⟨v, mem_closedBall_zero_iff.mpr h1⟩, by simp; linarith⟩
        · push Not at h1
          let v0 : ClosedD2 := ⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)])⟩
          have hvn : ‖v - v0.1‖ = ‖v‖ - 1 := by
            have : v - v0.1 = (‖v‖ - 1) • v0.1 := by
              dsimp only [v0]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
            rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
              show ‖v0.1‖ = 1 by dsimp only [v0]; rw [norm_smul,
                Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)], mul_one]
          refine ⟨v0, ?_⟩
          unfold torusThickMap
          refine (s24c_euc2Prod_dist_le _ _ _ _).trans ?_
          have h0 : dist ((1 + (1 / 4 : ℝ) * v 0) • q.1.1) ((1 + (1 / 4 : ℝ) * v0.1 0) • q.1.1) ≤
              (1 / 4 : ℝ) * ‖v - v0.1‖ := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
              show (1 + (1 / 4 : ℝ) * v 0) - (1 + (1 / 4 : ℝ) * v0.1 0) = (1 / 4) * (v - v0.1) 0 by simp; ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - v0.1) 0; nlinarith
          have h1' : dist ((1 + (1 / 4 : ℝ) * v 1) • q.2.1) ((1 + (1 / 4 : ℝ) * v0.1 1) • q.2.1) ≤
              (1 / 4 : ℝ) * ‖v - v0.1‖ := by
            rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_one_of_boundaryS1, mul_one, Real.norm_eq_abs,
              show (1 + (1 / 4 : ℝ) * v 1) - (1 + (1 / 4 : ℝ) * v0.1 1) = (1 / 4) * (v - v0.1) 1 by simp; ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - v0.1) 1; nlinarith
          linarith [hvn]
      have hFull_in_rG : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
          Metric.thickening r_G modelPuncturedTorus4D := by
        rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        obtain ⟨v0, hdv⟩ := htor_v q v (mem_closedBall_zero_iff.mp hv)
        exact Metric.mem_thickening_iff.mpr ⟨_, ⟨(q, v0), ⟨hq, trivial⟩, rfl⟩,
          hdv.trans_lt (by linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_left (r_G / 4) (r_tc / 4))])⟩
      have hNt_in_tc : ∀ z ∈ (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          (S_half ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)), z ∈ U_tc := by
        rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
        obtain ⟨v0, hdv⟩ := htor_v q v (mem_closedBall_zero_iff.mp hv)
        exact hrtc_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨(q, v0), ⟨hq, trivial⟩, rfl⟩,
          hdv.trans_lt (by linarith [(min_le_right (1 / 4 : ℝ) _).trans (min_le_right (r_G / 4) (r_tc / 4))])⟩)
      obtain ⟨fk1, _, _, _, _, hfk1_c, hfk1_b, hfk1_av, hfk1_sh, _⟩ :=
        s32c_trimmed_torus_pushdown_keep_closed
          (st.isOpen_torusOpenDom j₂) (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂)
          hηQ0 hε0 hε1 (hFull_in_rG.trans hrG_dom) (hrG_inj.mono hFull_in_rG)
          hUf_open hLens_Uf hW_cd hW_prev (U_shell := U_sh)
          (fun y hy => by rcases hy with ⟨p, hp, rfl⟩; exact hW_sh p hp)
          (Set.disjoint_left.mpr fun y hy hm => by
            rcases hy with ⟨z, hz, rfl⟩; exact (hNt_in_tc z hz).2.1.2 hm)
          (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; exact (hNt_in_tc z hz).2.1.1)
          (Set.disjoint_left.mpr fun y hy hm => by
            rcases hm with ⟨z, hz, rfl⟩; exact (hNt_in_tc z hz).2.2 hy)
          (fun p hp θ φ v hmem hlt heq => Set.disjoint_left.mp hW_disj_band ⟨p, hp, rfl⟩
            ⟨_, ⟨((θ, φ), v), ⟨⟨hmem, hlt.le⟩, trivial⟩, rfl⟩, heq.symm⟩)
          (fun p hp θ φ hmem heq => by
            by_contra hle; push Not at hle
            exact Set.disjoint_left.mp hW_disj_band ⟨p, hp, rfl⟩
              ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨⟨hmem, hle⟩, trivial⟩, rfl⟩, heq.symm⟩)
          (fun p hp θ φ hmem heq => by
            have hge : 1 / 16 + η_Q ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
              by_contra hlt; push Not at hlt
              exact Set.disjoint_left.mp hW_disj_band ⟨p, hp, rfl⟩
                ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), ⟨⟨hmem, hlt.le⟩, trivial⟩, rfl⟩, heq.symm⟩
            exact hst_tr W.wCore p (hW_tr p hp ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩),
              ⟨hmem, trivial⟩, rfl⟩, heq.symm⟩) θ φ hge)
          isClosed_empty (fun _ _ _ _ _ _ h => h)
          (fun θ φ hQgt => bdyV2_lift_stage_torus_cap_radius st j₂ hε0
            (K_bad := K_prev ∪ st.torusMap j₂ '' modelPuncturedTorus4D) (U_shell := U_sh)
            (fun s hs1 hs2 w => (hNt_in_tc _ ⟨((θ, φ), s • w.1),
              ⟨show 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith,
              mem_closedBall_zero_iff.mpr (by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩).1)
            (fun s hs1 hs2 w => by
              have hmem : torusThickMap θ.1 φ.1 (s • w.1) ∈
                  (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
                    (S_half ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) :=
                ⟨((θ, φ), s • w.1),
                  ⟨show 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith,
                  mem_closedBall_zero_iff.mpr (by
                    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩
              refine ⟨fun hm => hm.elim (hNt_in_tc _ hmem).2.1.2 fun hmt => ?_, (hNt_in_tc _ hmem).2.1.1⟩
              rcases hmt with ⟨_, ⟨⟨q', v'⟩, ⟨hq', _⟩, rfl⟩, hpe⟩
              have hze := hrG_inj (hFull_in_rG ⟨((θ, φ), s • w.1),
                ⟨show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith,
                mem_closedBall_zero_iff.mpr (by
                  rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)⟩, rfl⟩)
                (Metric.self_subset_thickening hrG0 _ ⟨(q', v'), ⟨hq', trivial⟩, rfl⟩) hpe.symm
              have hsw_gt : ∀ i : Fin 2, -4 < (s • w.1) i := fun i => by
                have h1 : |(s • w.1) i| ≤ s := by
                  have := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (s • w.1) i
                  rwa [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at this
                linarith [(abs_le.mp h1).1]
              have hv'_gt : ∀ i : Fin 2, -4 < v'.1 i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans (mem_closedBall_zero_iff.mp v'.2)
                linarith [(abs_le.mp h1).1]
              have hu1 := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := s • w.1) (hsw_gt 0) (hsw_gt 1)
              have hu2 := r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (v := v'.1) (hv'_gt 0) (hv'_gt 1)
              have hve : s • w.1 = v'.1 := hu1.2.1.symm.trans ((congrArg r2bTorusUnpackV hze).trans hu2.2.1)
              have hns := congrArg norm hve
              rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at hns
              linarith [mem_closedBall_zero_iff.mp v'.2])
            (by
              obtain ⟨rm, hrm0, hD⟩ := hTorCap j₂ θ φ
                (show (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 by linarith)
              exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
                obtain ⟨D, h1, h2, h3⟩ := hD r₀ hr0 hrle
                refine ⟨D, h1, h2.mono_right ?_, fun _ hy => h3 _ hy⟩
                rintro y (((hkk | hkb) | ho) | ht)
                · exact Or.inl hkk
                · exact Or.inr (hKbase_sub_st hkb)
                · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨_, hmt⟩
                  right; rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₃, hmt⟩)
                · exact Or.inr (hT_sub_st ht)⟩))
      refine ⟨fk1, hfk1_c, fun p hp => (hfk1_b p hp).trans (hW_bdry p hp),
        hfk1_av.mono_right ?_, fun p hp => hfk1_sh ⟨p, hp, rfl⟩⟩
      rintro y ((hkk | hkb) | ho)
      · exact Or.inl (Or.inl (Or.inl hkk))
      · exact Or.inl (Or.inl (Or.inr hkb))
      · rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hlt, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨hlt', hmt⟩⟩))
        · have : j₃ = j₂ := Fin.ext heq; subst this; exact Or.inr hmt
  obtain ⟨f', hf'_c, hf'_b, hf'_av, hf'_sh⟩ := hTorLoop g le_rfl
  refine ⟨f', hf'_c, hf'_b, hf'_av.mono_right ?_, hf'_sh⟩
  rintro y (hkk | hst)
  · exact Or.inl (Or.inl hkk)
  · rw [st.thickening_eq] at hst
    rcases hst with hkb | htu
    · exact Or.inl (Or.inr hkb)
    · rcases Set.mem_iUnion.mp htu with ⟨j₂, hmt⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, Set.mem_iUnion.mpr ⟨j₂.2, hmt⟩⟩)

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstruction-14-Free, 100% `b_B`-Free Single Stage-2 `GA` Push-Down (`bdyV2_stage2_GA_pushdown_one_nobB`)**:
Clears `(S2_r1.GA l j').bodyCarrier` while preserving `K_ext ∪ v6StepDKbB Qv ∪ (S1.T l) ∪ K_prev_s2`
(where `K_prev_s2` is ANY closed subset of all OTHER Stage-2 bodies!), staying in the `(c, L)`-shell! -/
theorem bdyV2_stage2_GA_pushdown_one_nobB
    (hr : Continuous r)
    {η η_branch η_r1 η_body η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_ext K_prev_s2 : Set M} (hK_cl : IsClosed K_ext) (hPrev_cl : IsClosed K_prev_s2)
    (hPrev_sub : K_prev_s2 ⊆ ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨l, Sum.inl (j.cast (S1.stage1_basis_props l).1.symm)⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2)
    (hSph_avoid : Disjoint (Set.range (S'.sphere l).core) K_ext)
    (hSph_shell : ∀ y ∈ Set.range (S'.sphere l).core, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hBase_avoid_noOwn : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_ext)
    (hS1_shell : ∀ y ∈ (S1.T l).stage.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hGA_avoid : Disjoint (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier K_ext)
    (hGA_shell : ∀ y ∈ (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_prev_s2))
    (hΦ_disj_GA : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S2_r1.GA l (j.cast (S1.stage1_basis_props l).1.symm)).bodyCarrier)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D)
      (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_prev_s2))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D)
        (K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_prev_s2 ∪
          (S2_r1.GA l j').bodyCarrier) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
  let U_sh : Set M := {y : M | dist (r p₀) (r y) < c * η_r2W (r p₀)}
  have hUsh_open : IsOpen U_sh := isOpen_lt (continuous_const.dist hr) continuous_const
  let K_keep : Set M := K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_prev_s2
  have hKkeep_cl : IsClosed K_keep :=
    ((hK_cl.union (bdyV2_v6StepDKbB_isClosed Qv)).union
      (bdyV2_surfaceStage_thickening_isCompact (S1.T l).stage).isClosed).union hPrev_cl
  have hBdy_eq := bdyV2_height1_bodyCarrier_eq (S2_r1.GA l j')
  obtain ⟨hBCap, _, hTCap⟩ := bdyV2_stage2_GA_all_caps_str_nobB Qv hLift hCorner_pw ownProbe S1 hS1_own
    hKind hExt S2_r1 W3 S' hS'_cap hS2_lf l j hK_cl hUsh_open hSph_avoid hSph_shell
    hBase_avoid_noOwn hTor_avoid hS1_shell hGA_avoid hGA_shell
  have hSub_bad : K_keep ∪ (S2_r1.GA l j').stage.toThickened.thickening ⊆
      K_ext ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪
        ⋃ m : Qv.Q.S.κ, ⋃ j'' : Fin (S1.T m).stage.toThickened.genus,
          (S2_r1.GA m j'').bodyCarrier ∪ (S2_r1.GB m j'').bodyCarrier := by
    rintro y ((((hKe | hKb) | hS1) | hP) | hG)
    · exact Or.inl (Or.inl (Or.inl hKe))
    · exact Or.inl (Or.inl (Or.inr hKb))
    · exact Or.inl (Or.inr hS1)
    · right; have hp := hPrev_sub hP
      rcases Set.mem_iUnion.mp hp with ⟨⟨m, s⟩, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨_, hs⟩
      cases s with
      | inl j'' => exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inl hs⟩⟩
      | inr j'' => exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j'', Or.inr hs⟩⟩
    · right; rw [← hBdy_eq] at hG
      exact Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j', Or.inl hG⟩⟩
  intro j'
  rw [hBdy_eq]
  refine bdyV2_surfaceStage_pushdown_one hr hc hL hcL hη_lip hρc0 hρc1
    hΦ_sm hΦ_inj hΦ_bij hΦ_shell (S2_r1.GA l j').stage hKkeep_cl
    (fun y hy => Or.inl (Or.inr (S2_r1.seamA l j' ▸ hy).2))
    (by
      rw [← hBdy_eq, Set.disjoint_left]; rintro y ⟨hyG, hynB⟩ (((hKe | hKb) | hS1) | hP)
      · exact Set.disjoint_left.mp hGA_avoid hyG hKe
      · exact Set.disjoint_left.mp (W3.openBody_clear_v6KbB l j').1 ⟨hyG, hynB⟩ hKb
      · exact hynB (S2_r1.seamA l j' ▸ ⟨hyG, hS1⟩)
      · rcases Set.mem_iUnion.mp (hPrev_sub hP) with ⟨x, hx⟩
        rcases Set.mem_iUnion.mp hx with ⟨hne, hyx⟩
        exact Set.disjoint_left.mp (S2_r1.branchBodiesDisjoint_global hne.symm) hyG hyx)
    (fun y hy => hGA_shell y (hBdy_eq.symm ▸ hy))
    hΦ_disj_keep (hBdy_eq ▸ hΦ_disj_GA) hf_cont hf_bdry hf_disj hf_shell
    (fun u₀ h1 h2 => by
      obtain ⟨rm, hrm0, hD⟩ := hBCap u₀ h1 h2
      exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
        obtain ⟨D, hb, ha, hs⟩ := hD r₀ hr0 hrle
        exact ⟨D, hb, ha.mono_right hSub_bad, fun y hy => hs hy⟩⟩)
    (fun j₂ θ₀ φ₀ hm => by
      obtain ⟨rm, hrm0, hD⟩ := hTCap j₂ θ₀ φ₀ hm
      exact ⟨rm, hrm0, fun r₀ hr0 hrle => by
        obtain ⟨D, hb, ha, hs⟩ := hD r₀ hr0 hrle
        exact ⟨D, hb, ha.mono_right hSub_bad, fun y hy => hs hy⟩⟩)

/-- **Obstruction-14-Free, 100% `b_B`-Free Finite Family Stage-2 `GA` Push-Down (`bdyV2_stage2_GA_family_pushdown_nobB`)**:
Inductively clears EVERY Stage-2 `GA` branch in an injective finite list `idx : Fin N → Σ l, Fin (S1.C l).g`,
preserving `K_base ∪ v6StepDKbB Qv ∪ (⋃ m, S1.T m) ∪ K_s2_init` (parametric over closed `K_base`),
boundary `Φ_col`, and the strict `(c, L)`-shell! -/
theorem bdyV2_stage2_GA_family_pushdown_nobB
    (hr : Continuous r)
    {η η_branch η_r1 η_body η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (hS'_cap : ∀ m k : Qv.Q.S.κ,
      Disjoint (Set.range (S'.sphere m).core)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map))
    (hS1_lf : LocallyFinite fun m : Qv.Q.S.κ => (S1.T m).stage.toThickened.thickening)
    (hS2_lf : LocallyFinite fun m : Qv.Q.S.κ =>
      ⋃ j' : Fin (S1.T m).stage.toThickened.genus,
        (S2_r1.GA m j').bodyCarrier ∪ (S2_r1.GB m j').bodyCarrier)
    {N : ℕ} (idx : Fin N → Σ l : Qv.Q.S.κ, Fin (S1.C l).g)
    (hIdx_inj : Function.Injective idx)
    {K_base K_s2_init : Set M} (hKbase_cl : IsClosed K_base) (hInit_cl : IsClosed K_s2_init)
    (hInit_sub : ∀ a : Fin N, K_s2_init ⊆ ⋃ (x : Σ m : Qv.Q.S.κ,
        Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
      (_ : x ≠ ⟨(idx a).1, Sum.inl ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)⟩),
      Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
        (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2)
    (hSph_avoid_base : ∀ a : Fin N, Disjoint (Set.range (S'.sphere (idx a).1).core) K_base)
    (hSph_avoid_forS1 : ∀ a : Fin N, ∀ m : Qv.Q.S.κ, m ≠ (idx a).1 →
      Disjoint (Set.range (S'.sphere (idx a).1).core) (S1.T m).stage.toThickened.thickening)
    (hSph_shell : ∀ a : Fin N, ∀ y ∈ Set.range (S'.sphere (idx a).1).core,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hBase_avoid_noOwn : ∀ a : Fin N, ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C (idx a).1).g, (S1.δ (idx a).1).1 m < ‖u - (S1.C (idx a).1).u m‖) →
      ∀ v : ClosedD2,
      (S1.B.base (idx a).1).F (S1.ρ (idx a).1) (euc2ProdToEuc4 (u, v.1)) ∈ K_base →
        (S1.B.base (idx a).1).F (S1.ρ (idx a).1) (euc2ProdToEuc4 (u, v.1)) ∈
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv (idx a).1)
    (hTor_avoid_base : ∀ a : Fin N,
      Disjoint ((S1.t (idx a).1).torusMap (idx a).2 '' modelPuncturedTorus4D) K_base)
    (hS1_shell : ∀ a : Fin N, ∀ y ∈ (S1.T (idx a).1).stage.toThickened.thickening,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hGA_avoid_base : ∀ a : Fin N,
      Disjoint (S2_r1.GA (idx a).1 ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)).bodyCarrier K_base)
    (hGA_shell : ∀ a : Fin N,
      ∀ y ∈ (S2_r1.GA (idx a).1 ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)).bodyCarrier,
        dist (r p₀) (r y) < c * η_r2W (r p₀))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_init : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_base ∪ v6StepDKbB Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪ K_s2_init))
    (hΦ_disj_GA : ∀ a : Fin N, Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (S2_r1.GA (idx a).1 ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)).bodyCarrier)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D)
      (K_base ∪ v6StepDKbB Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪ K_s2_init))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀)) :
    let GA_of (a : Fin N) : Set M :=
      (S2_r1.GA (idx a).1 ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)).bodyCarrier
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D)
        (K_base ∪ v6StepDKbB Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
          K_s2_init ∪ ⋃ a : Fin N, GA_of a) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  let GA_of (a : Fin N) : Set M :=
    (S2_r1.GA (idx a).1 ((idx a).2.cast (S1.stage1_basis_props (idx a).1).1.symm)).bodyCarrier
  have hStep : ∀ k : ℕ, k ≤ N →
      ∃ fk : Euc 2 → M,
        ContinuousOn fk parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, fk p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (fk '' parabLens2D)
          (K_base ∪ v6StepDKbB Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            K_s2_init ∪ ⋃ (a : Fin N) (_ : a.1 < k), GA_of a) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (fk p)) < c * η_r2W (r p₀)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨f, hf_cont, hf_bdry, by simpa using hf_disj, hf_shell⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨fk, hfk_c, hfk_b, hfk_av, hfk_sh⟩ := ih (Nat.le_of_succ_le hk_le)
      let a : Fin N := ⟨k, hk_le⟩
      let l := (idx a).1
      let j := (idx a).2
      let j' : Fin (S1.T l).stage.toThickened.genus := j.cast (S1.stage1_basis_props l).1.symm
      let K_forS1 : Set M := ⋃ (m : Qv.Q.S.κ) (_ : m ≠ l), (S1.T m).stage.toThickened.thickening
      have hKforS1_cl : IsClosed K_forS1 :=
        (hS1_lf.subset fun m => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun m =>
          isClosed_iUnion_of_finite fun _ => (bdyV2_surfaceStage_thickening_isCompact (S1.T m).stage).isClosed
      let K_prev : Set M := K_s2_init ∪ ⋃ (b : Fin N) (_ : b.1 < k), GA_of b
      have hKprev_cl : IsClosed K_prev := hInit_cl.union <|
        isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun _ =>
          (bdyV2_height1_bodyCarrier_isCompact _).isClosed
      have hKprev_sub : K_prev ⊆ ⋃ (x : Σ m : Qv.Q.S.κ,
            Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus)
          (_ : x ≠ ⟨l, Sum.inl j'⟩),
          Sum.elim (fun j'' => (S2_r1.GA x.1 j'').bodyCarrier)
            (fun j'' => (S2_r1.GB x.1 j'').bodyCarrier) x.2 := by
        rintro y (hi | hbu)
        · exact hInit_sub a hi
        · rcases Set.mem_iUnion.mp hbu with ⟨b, hb⟩; rcases Set.mem_iUnion.mp hb with ⟨hbk, hyb⟩
          refine Set.mem_iUnion.mpr ⟨⟨(idx b).1, Sum.inl ((idx b).2.cast
            (S1.stage1_basis_props (idx b).1).1.symm)⟩, Set.mem_iUnion.mpr ⟨fun h => ?_, hyb⟩⟩
          have hs_inj : ∀ (x y : Σ m : Qv.Q.S.κ, Fin (S1.C m).g),
              (⟨x.1, Sum.inl (x.2.cast (S1.stage1_basis_props x.1).1.symm)⟩ :
                Σ m, Fin (S1.T m).stage.toThickened.genus ⊕ Fin (S1.T m).stage.toThickened.genus) =
              ⟨y.1, Sum.inl (y.2.cast (S1.stage1_basis_props y.1).1.symm)⟩ → x = y := by
            rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
            injection heq with hm hj; subst hm
            have hj' := eq_of_heq hj; injection hj' with hf
            exact congrArg (Sigma.mk m₁) (Fin.ext (congrArg Fin.val hf))
          have hba : b = a := hIdx_inj (hs_inj (idx b) (idx a) h)
          have hbk' : a.1 < k := hba ▸ hbk
          exact Nat.lt_irrefl k hbk'
      have hEq_set : (K_base ∪ K_forS1) ∪ v6StepDKbB Qv ∪ (S1.T l).stage.toThickened.thickening ∪ K_prev =
          K_base ∪ v6StepDKbB Qv ∪ (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
            K_s2_init ∪ ⋃ (b : Fin N) (_ : b.1 < k), GA_of b := by
        ext y; constructor
        · rintro ((((h1 | h2) | h3) | h4) | (h5 | h6))
          · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
          · rcases Set.mem_iUnion.mp h2 with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨_, hym⟩
            exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hym⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
          · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, h4⟩)))
          · exact Or.inl (Or.inr h5)
          · exact Or.inr h6
        · rintro ((((h1 | h3) | hS1) | h5) | h6)
          · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inl (Or.inl (Or.inr h3))
          · rcases Set.mem_iUnion.mp hS1 with ⟨m, hym⟩
            by_cases hml : m = l
            · subst hml; exact Or.inl (Or.inr hym)
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hml, hym⟩⟩))))
          · exact Or.inr (Or.inl h5)
          · exact Or.inr (Or.inr h6)
      obtain ⟨fk1, hfk1_c, hfk1_b, hfk1_av, hfk1_sh⟩ := bdyV2_stage2_GA_pushdown_one_nobB
        hr hc hL hcL hη_lip Qv hLift hCorner_pw ownProbe S1 hS1_own hKind hExt S2_r1 W3 S' hS'_cap
        hS2_lf l j (hKbase_cl.union hKforS1_cl) hKprev_cl hKprev_sub
        ((hSph_avoid_base a).union_right (Set.disjoint_iUnion_right.mpr fun m =>
          Set.disjoint_iUnion_right.mpr fun hml => hSph_avoid_forS1 a m hml))
        (hSph_shell a)
        (fun u hu hret v hm => hm.elim (hBase_avoid_noOwn a u hu hret v) fun hf => by
          exfalso; rcases Set.mem_iUnion.mp hf with ⟨m, hm⟩; rcases Set.mem_iUnion.mp hm with ⟨hml, hym⟩
          have hy_l : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈
              (S1.T l).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq l]
            exact Or.inl ⟨handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v),
              ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v), fun i => (hret i).le, rfl⟩, rfl⟩
          exact Set.disjoint_left.mp (S1.stage1_pw hml.symm) hy_l hym)
        ((hTor_avoid_base a).union_right (Set.disjoint_iUnion_right.mpr fun m =>
          Set.disjoint_iUnion_right.mpr fun hml =>
            (S1.stage1_pw hml.symm).mono_left fun y hy => by
              change y ∈ (S1.T l).stage.toThickened.thickening
              rw [S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hy⟩)))
        (hS1_shell a)
        ((hGA_avoid_base a).union_right (Set.disjoint_iUnion_right.mpr fun m =>
          Set.disjoint_iUnion_right.mpr fun hml => S2_r1.branchBodyDisjointForeignStage1 l m hml.symm (Sum.inl j')))
        (hGA_shell a)
        hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_shell
        (hEq_set ▸ hΦ_disj_init.union_right (Set.disjoint_iUnion_right.mpr fun b =>
          Set.disjoint_iUnion_right.mpr fun _ => hΦ_disj_GA b))
        (hΦ_disj_GA a) hfk_c hfk_b (hEq_set ▸ hfk_av) hfk_sh
      rw [hEq_set] at hfk1_av
      refine ⟨fk1, hfk1_c, hfk1_b, hfk1_av.mono_right ?_, hfk1_sh⟩
      rintro y (hi | hbu)
      · exact Or.inl (Or.inl hi)
      · rcases Set.mem_iUnion.mp hbu with ⟨b, hb⟩; rcases Set.mem_iUnion.mp hb with ⟨hlt, hyb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hlt', hyb⟩⟩))
        · have : b = a := Fin.ext heq; subst this; exact Or.inr hyb
  obtain ⟨f', hf'_c, hf'_b, hf'_av, hf'_sh⟩ := hStep N le_rfl
  exact ⟨f', hf'_c, hf'_b, hf'_av.mono_right (fun y hy => hy.imp id fun hu => by
    rcases Set.mem_iUnion.mp hu with ⟨a, ha⟩
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨a.2, ha⟩⟩), hf'_sh⟩

end Stage2GAPushDown

#print axioms bdyV2_resmooth_transv_miss_curves
#print axioms bdyV2_stage_seam_curve_smooth
#print axioms bdyV2_stage_torusPt_not_base
#print axioms bdyV2_single_chart_pushdown_rim_guard
#print axioms bdyV2_surfaceStage_pushdown_one
#print axioms bdyV2_stage2_GA_pushdown_one_nobB
#print axioms bdyV2_stage2_GA_family_pushdown_nobB

end Poincare4DModern.Core
