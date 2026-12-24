import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_04_Round1StrictBaseAvoid4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_06B1_ParTorusTrimmedPushDownTwoWall4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
private lemma cdx24_parabLensBdry2D_sub : parabLensBdry2D ⊆ parabLens2D := by
  intro p ⟨hp0, hor⟩
  have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  refine ⟨hp0, ?_, ?_⟩ <;> (rcases hor with h | h <;> linarith)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma cdx24_exists_pos_dist_compact_closed {C K : Set M}
    (hC : IsCompact C) (hK : IsClosed K) (hdisj : Disjoint C K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ y ∈ K, δ ≤ dist x y := by
  obtain ⟨δ, hδ0, hsub⟩ := hC.exists_thickening_subset_open hK.isOpen_compl
    (fun x hx hxk => Set.disjoint_left.mp hdisj hx hxk)
  refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
  by_contra hlt; push Not at hlt
  exact hsub (Metric.mem_thickening_iff.mpr ⟨x, hx, by rwa [dist_comm]⟩) hy

private lemma cdx24_norm_sub_e0_ge_quarter_of_absAlpha_lt_quarter {θ : BoundaryS1}
    (h : r2bThetaAbsAlphaClamped θ.1 < 1 / 4) : (1 / 4 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ := by
  by_contra hlt; push Not at hlt
  have hθn : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq (θ : Euc 2); rw [Fin.sum_univ_two, hθn] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1.symm
  have hd2 : (θ.1 0 - 1) ^ 2 + (θ.1 1) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    have h1 := EuclideanSpace.norm_sq_eq ((θ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two] at h1
    have h0 : ((θ : Euc 2) - torusBaseE0) 0 = θ.1 0 - 1 := by simp [torusBaseE0]
    have h2 : ((θ : Euc 2) - torusBaseE0) 1 = θ.1 1 := by simp [torusBaseE0]
    rw [h0, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
    nlinarith [h1, norm_nonneg ((θ : Euc 2) - torusBaseE0)]
  have hθ0_pos : (0 : ℝ) < θ.1 0 := by nlinarith
  have hθ1_le : |θ.1 1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (θ.1 0)]
  set t : ℝ := Real.arcsin (θ.1 1)
  have hsin_t : Real.sin t = θ.1 1 := Real.sin_arcsin (abs_le.mp hθ1_le).1 (abs_le.mp hθ1_le).2
  have hcos_t : Real.cos t = θ.1 0 := by
    have hnn : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hcs := Real.cos_sq_add_sin_sq t; rw [hsin_t] at hcs; nlinarith
  have hθ_eq : (θ : Euc 2) = rotAngle2D t torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos_t, hsin_t]
  have ht_abs : |t| ≤ 63 / 250 := by
    have h2sin : 2 * |Real.sin (t / 2)| ≤ 1 / 4 := by
      have hsq_half : (2 * Real.sin (t / 2)) ^ 2 = 2 - 2 * Real.cos t := by
        have h1 := Real.cos_two_mul' (t / 2)
        have hcs := Real.cos_sq_add_sin_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1; nlinarith
      have : 2 - 2 * Real.cos t ≤ (1 / 4 : ℝ) ^ 2 := by rw [hcos_t]; nlinarith
      have hab : (2 * |Real.sin (t / 2)|) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]; linarith
      nlinarith [abs_nonneg (Real.sin (t / 2))]
    have hpi := Real.pi_gt_three
    have ht_half_le : |t / 2| ≤ Real.pi / 4 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_pi_div_two_le_arcsin (θ.1 1), Real.arcsin_le_pi_div_two (θ.1 1)]
    by_contra hgt; push Not at hgt
    have hsin_lb : Real.sin (63 / 500) ≤ |Real.sin (t / 2)| := by
      have habs_eq : |Real.sin (t / 2)| = Real.sin |t / 2| := by
        rcases le_or_gt 0 (t / 2) with hnn | hneg
        · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp ht_half_le).2]))]
        · rw [abs_of_neg hneg, Real.sin_neg, abs_of_nonpos (by
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(t / 2)) (by linarith [(abs_le.mp ht_half_le).1]), Real.sin_neg (t / 2)])]
      rw [habs_eq]
      have hgt2 : (63 / 500 : ℝ) ≤ |t / 2| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith [abs_nonneg (t / 2)], by linarith⟩ hgt2
    have hcube := r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 63 / 500)
    linarith
  obtain ⟨hpd_eq, hcp_lt⟩ := swarmPuncDiskDiffeo2D_near_baseE0 ht_abs
  set a : ℝ := swarmParZeroAngle + circlePinchAngle (1 / 64) t
  have hpi := Real.pi_gt_three
  have hphi := swarmParZeroAngle_bounds
  have ha_lo : -(1 / 2 : ℝ) - 1 / 64 < a := by linarith [(abs_lt.mp hcp_lt).1]
  have ha_hi : a < -(2 / 5 : ℝ) + 1 / 64 := by linarith [(abs_lt.mp hcp_lt).2]
  have hrot_anti : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D a torusAntiE0 := by
    rw [hθ_eq, hpd_eq, show swarmParBeta + circlePinchAngle (1 / 64) t = Real.pi + a by unfold swarmParBeta a; ring]
    ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add, Real.sin_add]
  have hcos_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hx0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    rw [hrot_anti]; simp [rotAngle2D_torusAntiE0]; linarith
  have hraw : r2bThetaRawAlpha θ.1 = a := by
    unfold r2bThetaRawAlpha; rw [hrot_anti]
    simp only [rotAngle2D_torusAntiE0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith) (by linarith)
  have hcl : r2bThetaAbsAlphaClamped θ.1 = min (1 / 2 : ℝ) |a| := by
    unfold r2bThetaAbsAlphaClamped; rw [ite_eq_left hx0, hraw]
  rw [hcl, abs_of_neg (by linarith)] at h
  rcases le_total (1 / 2 : ℝ) (-a) with hm | hm
  · rw [min_eq_left hm] at h; linarith
  · rw [min_eq_right hm] at h; linarith


set_option maxHeartbeats 2400000 in
/-- Complete Round-1 torus push-down once two wall bands have been cleared.
The accumulated obstacle has a closed non-wall part disjoint from the current torus. -/
theorem cdx24_round1_torus_finish_after_walls
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (sph_l : S24CRound1SphereOne Qv hLift S1 l ∅)
    (p₀ : M)
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hS1_shell : (S1.T l).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hSph_shell : Set.range sph_l.sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_ext K_avoid : Set M} (hK_avoid_cl : IsClosed K_avoid)
    (hKext_eq : K_ext = K_avoid ∪ v0AllCapBdy Qv)
    (hKavoid_tor : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid)
    (hKext_sub_obs : K_ext ⊆ s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv))
    (hSph_avoid : Disjoint (Set.range sph_l.sphere.core) K_ext)
    (hK_ext_base : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m < ‖u - (S1.C l).u m‖) → ∀ v : ClosedD2,
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ K_ext →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l)
    {α₁ α_s ε_w : ℝ} (hα₁0 : 0 < α₁) (hα₁lt : α₁ < α_s) (hαs_lt : α_s < 1 / 4)
    (hεw0 : 0 < ε_w)
    (hWallFree : ∀ θ φ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 →
      α₁ ≤ r2bThetaAbsAlphaClamped φ.1 → (θ, φ) ∈ torusPunctured2D →
      ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_w →
        torusThickMap θ.1 φ.1 v ∈ (S1.t l).torusOpenDom j ∧
        (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v) ∉ v0AllCapBdy Qv)
    {fw : Euc 2 → M}
    (hfw_c : ContinuousOn fw parabLens2D)
    (hfw_b' : ∀ p ∈ parabLensBdry2D, fw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hfw_d0 : Disjoint (fw '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l))
    (hfw_s : fw '' parabLens2D ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hfw_noWall : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      (r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s) →
      ‖v‖ ≤ 1 + ε_w → fw p ≠ (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_ext ∪ S1.B.swarmRetainedBase S1.ρ l ∪
        (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  classical
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)}
  have hUshell_open : IsOpen U_shell := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hcL : (2 : ℝ) * (2 / 5) + (2 / 5) * (1 / 12) ≤ 1 := by norm_num
  let G := (S1.t l).torusMap j
  let UG := (S1.t l).torusOpenDom j
  let K_pref := K_avoid ∪ S1.B.swarmRetainedBase S1.ρ l
  have hKpref_eq : K_ext ∪ S1.B.swarmRetainedBase S1.ρ l = K_pref ∪ v0AllCapBdy Qv := by
    rw [hKext_eq]; ext y; simp only [K_pref, Set.mem_union]; tauto
  have hBdy_cl0 := v0AllCapBdy_isClosed Qv
  have hK_ext_cl : IsClosed K_ext := hKext_eq ▸ hK_avoid_cl.union hBdy_cl0
  have hKpref_cl : IsClosed K_pref := hK_avoid_cl.union (s31c_retainedBase_isCompact Qv hLift S1 l).isClosed
  have hfw_d : Disjoint (fw '' parabLens2D) (K_pref ∪ v0AllCapBdy Qv) := hKpref_eq ▸ hfw_d0
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq l]; exact Set.subset_union_left
  have hTor_sub_S1 : ∀ j : Fin (S1.C l).g,
      (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T l).stage.toThickened.thickening := fun j => by
    rw [S1.stage1_thickening_eq l]; exact (Set.subset_iUnion (fun i => (S1.t l).torusMap i '' modelPuncturedTorus4D) j).trans Set.subset_union_right
  have hΦ_disj_S1 : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (S1.T l).stage.toThickened.thickening :=
    hΦ_disj.mono_right (fun y hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hy⟩)))
  have hPhi_disj_Kn : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_pref ∪ v0AllCapBdy Qv) :=
    hKpref_eq ▸ ((hΦ_disj.mono_right hKext_sub_obs).union_right (hΦ_disj_S1.mono_right hRet_sub_S1))
  have hBdry_col : ∀ p ∈ parabLensBdry2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D := fun p hp =>
    Metric.self_subset_thickening hρc0 parabLensBdry4D (by
      rcases hp.2 with hlo | hhi
      · exact ⟨rfl, rfl, hp.1, Or.inl hlo⟩
      · exact ⟨rfl, rfl, hp.1, Or.inr hhi⟩)
  have hTor_cl : ∀ j : Fin (S1.C l).g, IsClosed ((S1.t l).torusMap j '' modelPuncturedTorus4D) :=
    fun j => (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hG_strictQ_disj : ∀ θ φ : BoundaryS1,
      (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ K_pref := fun θ φ hQ v hmem => by
    rcases hmem with hA | hR
    · exact Set.disjoint_left.mp hKavoid_tor
        ⟨_, ⟨((θ, φ), v), ⟨hQ.le, Set.mem_univ _⟩, rfl⟩, rfl⟩ hA
    · exact cdx24_torus_strictQ_disj_retainedBase Qv hLift S1 l j hQ v hR
  have hKpref_in_ext_S1 : K_pref ∪ v0AllCapBdy Qv ∪ G '' modelPuncturedTorus4D ⊆
      K_ext ∪ (S1.T l).stage.toThickened.thickening := by
    rw [← hKpref_eq]; exact fun y hy => by
      rcases hy with (hK | hR) | hT
      · exact Or.inl hK
      · exact Or.inr (hRet_sub_S1 hR)
      · exact Or.inr (hTor_sub_S1 j hT)
  have hSeamMargin : ∀ (g : Euc 2 → M), ContinuousOn g parabLens2D →
      Disjoint (g '' parabLens2D) (S1.B.swarmRetainedBase S1.ρ l) →
      ∃ η_Q : ℝ, 0 < η_Q ∧ Disjoint (g '' parabLens2D)
        (G '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
          ({q ∈ torusPunctured2D | ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
            Metric.closedBall (0 : Euc 2) 1))) := fun g hg_c hg_d => by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
    have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
    let dom : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) 1
    have hdom_cpt : IsCompact dom := v0_isCompact_torusPunctured2D.prod (isCompact_closedBall _ 1)
    have hdom_sub : mkT '' dom ⊆ UG := by
      rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
      exact (S1.t l).htor_dom j ⟨(q, ⟨v, hv⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩
    have hGmk_c : ContinuousOn (G ∘ mkT) dom :=
      (((S1.t l).htor_cd j).continuousOn.mono hdom_sub).comp hmkT_c.continuousOn (Set.mapsTo_image _ _)
    have hgc_cl : IsClosed (g '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hg_c).isClosed
    let S_q : Set (BoundaryS1 × BoundaryS1) := Prod.fst '' (dom ∩ (G ∘ mkT) ⁻¹' (g '' parabLens2D))
    have hSq_cpt : IsCompact S_q :=
      (hdom_cpt.of_isClosed_subset
        (hGmk_c.preimage_isClosed_of_isClosed hdom_cpt.isClosed hgc_cl) Set.inter_subset_left).image continuous_fst
    let qFun : BoundaryS1 × BoundaryS1 → ℝ :=
      fun q => ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 - 1 / 16
    have hqf_c : Continuous qFun :=
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2)).sub continuous_const
    have hSq_pos : ∀ q ∈ S_q, 0 < qFun q := by
      rintro _ ⟨⟨q, v⟩, ⟨⟨hq, hv⟩, hgv⟩, rfl⟩
      refine sub_pos.mpr (lt_of_le_of_ne hq fun heq => ?_)
      exact Set.disjoint_left.mp hg_d hgv
        (cdx24_torus_seam_in_retainedBase Qv hLift S1 l j heq.symm ⟨v, hv⟩)
    obtain ⟨η_Q, hηQ0, hηQ⟩ : ∃ η_Q : ℝ, 0 < η_Q ∧ ∀ q ∈ S_q, 2 * η_Q < qFun q := by
      by_cases hne : S_q.Nonempty
      · obtain ⟨q₀, hq₀, hmin⟩ := hSq_cpt.exists_isMinOn hne hqf_c.continuousOn
        exact ⟨qFun q₀ / 3, by linarith [hSq_pos q₀ hq₀], fun q hq => by
          have hm : qFun q₀ ≤ qFun q := hmin hq; linarith [hSq_pos q₀ hq₀]⟩
      · exact ⟨1 / 32, by norm_num, fun q hq => (hne ⟨q, hq⟩).elim⟩
    refine ⟨η_Q, hηQ0, ?_⟩
    rw [Set.disjoint_left]
    rintro y hyg ⟨_, ⟨⟨q, v⟩, ⟨⟨hq, hqle⟩, hv⟩, rfl⟩, hEq⟩
    have hgt := hηQ q ⟨(q, v), ⟨⟨hq, hv⟩, by show G (mkT (q, v)) ∈ g '' parabLens2D; rwa [hEq]⟩, rfl⟩
    dsimp only [qFun] at hgt; linarith
  -- Helper: lift small-radius torus cap at `(θ, φ)` to target `ε > 0`:
  have hLiftTor : ∀ (θ φ : BoundaryS1) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (θ, φ) ∈ torusPunctured2D →
      (∀ s : ℝ, 1 ≤ s → s ≤ 1 + ε → ∀ w : BoundaryS1,
        torusThickMap θ.1 φ.1 (s • w.1) ∈ UG) →
      Set.InjOn G ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) →
      (∀ s : ℝ, 1 < s → s ≤ 1 + ε → ∀ w : BoundaryS1,
        G (torusThickMap θ.1 φ.1 (s • w.1)) ∉ K_pref ∪ v0AllCapBdy Qv ∧
        G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ U_shell) →
      (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε' : ℝ, 0 < ε' → ε' ≤ ε₀ →
        ∃ D : C(ClosedD2, M),
          (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε') • w.1))) ∧
          Disjoint (Set.range D) (K_pref ∪ v0AllCapBdy Qv ∪ G '' modelPuncturedTorus4D) ∧
          Set.range D ⊆ U_shell) →
      ∃ D : C(ClosedD2, M),
        (∀ w : BoundaryS1, D (boundaryS1ToD2 w) = G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1))) ∧
        Disjoint (Set.range D) (K_pref ∪ v0AllCapBdy Qv ∪ G '' modelPuncturedTorus4D) ∧
        Set.range D ⊆ U_shell := fun θ φ ε hε0 hε1 hq hdom hinj hcol ⟨ε₀, hε₀0, hD⟩ => by
    let ε₁ := min ε₀ ε
    have hε₁0 : 0 < ε₁ := lt_min hε₀0 hε0
    have hε₁_le : ε₁ ≤ ε := min_le_right _ _
    obtain ⟨D₁, hD1_b, hD1_d, hD1_s⟩ := hD ε₁ hε₁0 (min_le_left _ _)
    let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * (1 + ε) + (t : ℝ) * (1 + ε₁)
    have hrad_c : Continuous rad :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hrad_b : ∀ t : unitInterval, 1 < rad t ∧ rad t ≤ 1 + ε := fun t => by
      dsimp only [rad]; constructor <;> nlinarith [t.2.1, t.2.2]
    let H_rad : C(unitInterval × BoundaryS1, M) :=
      ⟨fun p => G (torusThickMap θ.1 φ.1 (rad p.1 • p.2.1)),
        ((S1.t l).htor_cd j).continuousOn.comp_continuous
          (s32c_torusThickMap_continuous.comp
            ((continuous_const (y := (θ.1, φ.1))).prodMk
              ((hrad_c.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))))
          fun p => hdom (rad p.1) (hrad_b p.1).1.le (hrad_b p.1).2 p.2⟩
    let γ_b : C(BoundaryS1, M) := ⟨fun w => G (torusThickMap θ.1 φ.1 ((1 + ε) • w.1)),
      (H_rad.continuous.comp (continuous_const.prodMk continuous_id)).congr fun w => by
        change G (torusThickMap θ.1 φ.1 (rad 0 • w.1)) = _; simp [rad]⟩
    obtain ⟨D, hDb, hDsub⟩ := swarm_glue_disc_and_boundary_homotopy D₁ γ_b H_rad
      (fun w => by change G (torusThickMap θ.1 φ.1 (rad 0 • w.1)) = _; simp [rad]; rfl)
      (fun w => by change G (torusThickMap θ.1 φ.1 (rad 1 • w.1)) = _; rw [hD1_b]; simp [rad])
    refine ⟨D, hDb, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro y ⟨w0, rfl⟩ hbad
      rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
      · exact Set.disjoint_left.mp hD1_d ⟨w1, hw1⟩ hbad
      · rw [← htw] at hbad
        rcases hbad with hkp | ⟨_, ⟨⟨⟨θ₂, φ₂⟩, v₂⟩, ⟨hq₂, _⟩, rfl⟩, hE2⟩
        · exact (hcol (rad t) (hrad_b t).1 (hrad_b t).2 w).1 hkp
        · have hns : ‖rad t • w.1‖ = rad t := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [(hrad_b t).1]), norm_eq_one_of_boundaryS1 w, mul_one]
          have hv2 : ‖v₂.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
          have hze := hinj
            ⟨((θ, φ), rad t • w.1), ⟨hq, mem_closedBall_zero_iff.mpr (by rw [hns]; linarith [(hrad_b t).2])⟩, rfl⟩
            ⟨((θ₂, φ₂), v₂.1), ⟨hq₂, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩ hE2.symm
          have hU1 := (r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := rad t • w.1)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans (show ‖rad t • w.1‖ ≤ 1 + 2 * ε by rw [hns]; linarith [(hrad_b t).2])); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans (show ‖rad t • w.1‖ ≤ 1 + 2 * ε by rw [hns]; linarith [(hrad_b t).2])); linarith)).2.1
          have hU2 := (r2bTorusUnpack_torusThickMap (θ := θ₂) (φ := φ₂) (v := v₂.1)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 0).trans hv2); linarith)
            (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le _ 1).trans hv2); linarith)).2.1
          have hveq : rad t • w.1 = v₂.1 := by
            have := congrArg r2bTorusUnpackV hze; rwa [hU1, hU2] at this
          linarith [(hrad_b t).1, hns ▸ hveq ▸ hv2]
    · rintro _ ⟨w0, rfl⟩
      rcases hDsub w0 with ⟨w1, hw1⟩ | ⟨⟨t, w⟩, htw⟩
      · exact hD1_s ⟨w1, hw1⟩
      · rw [← htw]; exact (hcol (rad t) (hrad_b t).1 (hrad_b t).2 w).2
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT := s32c_torusThickMap_continuous.comp
    ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have hTrimEps : ∀ (η_Q : ℝ) (hηQ0 : 0 < η_Q) (K_bad : Set M) (hKb_cl : IsClosed K_bad),
      (∀ θ φ : BoundaryS1, 1 / 16 + η_Q / 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
        ∀ v : ClosedD2, G (torusThickMap θ.1 φ.1 v.1) ∉ K_bad) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧
        mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ UG ∧
        Set.InjOn G (mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ∧
        Disjoint (G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
            1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))) K_bad ∧
        G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
            1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) ⊆ U_shell := by
    intro η_Q hηQ0 K_bad hKb_cl hKb_disj
    obtain ⟨ε₁, hε₁0, hε₁_le, hcol1⟩ :=
      v0_torus_collar_clear_open Qv hLift S1 l j hUshell_open (fun y hy => hS1_shell (hTor_sub_S1 j hy))
    let Q_tr : Set (BoundaryS1 × BoundaryS1) :=
      {q | 1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2}
    have hQtr_cpt : IsCompact Q_tr := (isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))).isCompact
    let K_tr : Set Euc4 := mkT '' (Q_tr ×ˢ Metric.closedBall (0 : Euc 2) 1)
    have hKtr_cpt : IsCompact K_tr := (hQtr_cpt.prod (isCompact_closedBall _ 1)).image hmkT_c
    let U_kb : Set Euc4 := UG ∩ G ⁻¹' K_badᶜ
    have hUkb_open : IsOpen U_kb := ((S1.t l).htor_cd j).continuousOn.isOpen_inter_preimage
      ((S1.t l).htor_open j) hKb_cl.isOpen_compl
    obtain ⟨r_kb, hrkb0, hrkb_sub⟩ := hKtr_cpt.exists_thickening_subset_open hUkb_open (by
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩
      exact ⟨(S1.t l).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨by show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq], Set.mem_univ _⟩, rfl⟩,
        hKb_disj θ φ hq ⟨v, hv⟩⟩)
    let ε := min ε₁ (r_kb / 4)
    have hε0 : 0 < ε := lt_min hε₁0 (by positivity)
    obtain ⟨hd, hi, hs⟩ := hcol1 ε hε0 (min_le_left _ _)
    refine ⟨ε, hε0, (min_le_left _ _).trans hε₁_le, hd, hi, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩ hkb
      have hv2 : ‖v‖ ≤ 1 + 2 * ε := mem_closedBall_zero_iff.mp hv
      let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
      have hv₀_le : ‖v₀‖ ≤ 1 := by
        dsimp only [v₀]; split_ifs with h1
        · exact h1
        · push Not at h1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hdv : ‖v - v₀‖ ≤ 2 * ε := by
        dsimp only [v₀]; split_ifs with h1
        · rw [sub_self, norm_zero]; positivity
        · push Not at h1
          rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
            sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]; linarith
      have hdz : dist (torusThickMap θ.1 φ.1 v) (torusThickMap θ.1 φ.1 v₀) < r_kb := by
        have hsq := s24c_euc2Prod_dist_le
          ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1)
          ((1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) 0 0
        have hz0 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
          ext i; fin_cases i <;> rfl
        rw [hz0, dist_zero_right, dist_zero_right, dist_zero_right] at hsq
        have h0 : ‖(1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
          rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 θ, mul_one,
            show 1 + (1 / 4 : ℝ) * v 0 - (1 + (1 / 4 : ℝ) * v₀ 0) = (1 / 4 : ℝ) * (v - v₀) 0 by simp; ring,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 0) (by norm_num)
        have h1 : ‖(1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1‖ ≤ (1 / 4 : ℝ) * ‖v - v₀‖ := by
          rw [← sub_smul, norm_smul, norm_eq_one_of_boundaryS1 φ, mul_one,
            show 1 + (1 / 4 : ℝ) * v 1 - (1 + (1 / 4 : ℝ) * v₀ 1) = (1 / 4 : ℝ) * (v - v₀) 1 by simp; ring,
            Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) 1) (by norm_num)
        have hsub_eq : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
            euc2ProdToEuc4 ((1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * v₀ 0) • θ.1,
              (1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * v₀ 1) • φ.1) := by
          ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4]
        rw [dist_eq_norm, hsub_eq]
        linarith [min_le_right ε₁ (r_kb / 4)]
      exact (hrkb_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨((θ, φ), v₀), ⟨hq, mem_closedBall_zero_iff.mpr hv₀_le⟩, rfl⟩, hdz⟩)).2 hkb
    · refine Set.Subset.trans (Set.image_mono (Set.image_mono (Set.prod_mono ?_ subset_rfl))) hs
      intro q hq; show (1 / 16 : ℝ) ≤ _; linarith [show 1 / 16 + η_Q / 2 ≤ _ from hq]
  obtain ⟨η_Q, hηQ0, hfw_seam⟩ := hSeamMargin fw hfw_c
    (hfw_d0.mono_right Set.subset_union_right)
  have hBdry_cl : IsClosed (fw '' parabLensBdry2D) :=
    (swarmW04G_isCompact_parabLensBdry2D.image_of_continuousOn (hfw_c.mono cdx24_parabLensBdry2D_sub)).isClosed
  obtain ⟨ε_tr, hεtr0, hεtr_le, hd_tr, hi_tr, hNt_avoid_tr, hNt_sh_tr⟩ := hTrimEps η_Q hηQ0
    (K_pref ∪ fw '' parabLensBdry2D) ((hKpref_cl).union hBdry_cl)
    (fun θ φ hQ v hbad => hbad.elim (hG_strictQ_disj θ φ (by linarith) v) fun ⟨p, hpB, hfp⟩ =>
      Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hBdry_col p hpB, (hfw_b' p hpB).symm.trans hfp⟩
        (hTor_sub_S1 j ⟨_, ⟨((θ, φ), v), ⟨by show (1 / 16 : ℝ) ≤ _; linarith, Set.mem_univ _⟩, rfl⟩, rfl⟩))
  let ε : ℝ := min ε_tr (ε_w / 2)
  have hε0 : 0 < ε := lt_min hεtr0 (by positivity)
  have hε_le_tr : ε ≤ ε_tr := min_le_left _ _
  have h2ε_le_ew : 2 * ε ≤ ε_w := by linarith [min_le_right ε_tr (ε_w / 2)]
  have hsub_col : mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      mkT '' (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr)) :=
    Set.image_mono (Set.prod_mono subset_rfl (Metric.closedBall_subset_closedBall (by linarith)))
  have hsub_trim : mkT '' ({q : BoundaryS1 × BoundaryS1 |
      1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      mkT '' ({q : BoundaryS1 × BoundaryS1 |
      1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε_tr)) :=
    Set.image_mono (Set.prod_mono subset_rfl (Metric.closedBall_subset_closedBall (by linarith)))
  have hd := hsub_col.trans hd_tr
  have hi := hi_tr.mono hsub_col
  have hNt_avoid := hNt_avoid_tr.mono_left (Set.image_mono hsub_trim)
  have hNt_sh := (Set.image_mono hsub_trim).trans hNt_sh_tr
  let α_mid : ℝ := (α₁ + α_s) / 2
  let K_seam : Set M := G '' (mkT '' ({q ∈ torusPunctured2D |
      ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 ≤ 1 / 16 + 2 * η_Q} ×ˢ
      Metric.closedBall (0 : Euc 2) 1))
  let Q_wall : Set (BoundaryS1 × BoundaryS1) := {q | r2bThetaAbsAlphaClamped q.1.1 ≤ α_mid ∨ r2bThetaAbsAlphaClamped q.2.1 ≤ α_mid}
  have hQwall_cpt : IsCompact Q_wall :=
    ((isClosed_le (continuousOn_r2bThetaAbsAlphaClamped.comp_continuous
      (continuous_subtype_val.comp continuous_fst) fun q => q.1.2) continuous_const).union
      (isClosed_le (continuousOn_r2bThetaAbsAlphaClamped.comp_continuous
      (continuous_subtype_val.comp continuous_snd) fun q => q.2.2) continuous_const)).isCompact
  have hQwall_sub_punc : Q_wall ⊆ torusPunctured2D := fun q hq => by
    rcases hq with hq | hq
    · have h14 := cdx24_norm_sub_e0_ge_quarter_of_absAlpha_lt_quarter (θ := q.1)
        (lt_of_le_of_lt hq (by dsimp only [α_mid]; linarith))
      show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖q.2.1 - torusBaseE0‖]
    · have h14 := cdx24_norm_sub_e0_ge_quarter_of_absAlpha_lt_quarter (θ := q.2)
        (lt_of_le_of_lt hq (by dsimp only [α_mid]; linarith))
      show (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖q.1.1 - torusBaseE0‖]
  let K_wall : Set M := G '' (mkT '' (Q_wall ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
  have hKwall_cl : IsClosed K_wall :=
    ((hQwall_cpt.prod (isCompact_closedBall _ (1 + 2 * ε)) |>.image hmkT_c).image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono
        ((Set.image_mono (Set.prod_mono hQwall_sub_punc subset_rfl)).trans hd))).isClosed
  have hKseam_cl : IsClosed K_seam :=
    (((v0_isCompact_torusPunctured2D.of_isClosed_subset
      (v0_isCompact_torusPunctured2D.isClosed.inter (isClosed_le
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
        continuous_const)) fun _ h => h.1).prod (isCompact_closedBall _ 1) |>.image hmkT_c).image_of_continuousOn
      (((S1.t l).htor_cd j).continuousOn.mono (by
        rintro _ ⟨⟨q, v⟩, ⟨⟨hq, _⟩, hv⟩, rfl⟩
        exact hd ⟨(q, v), ⟨hq, mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hv])⟩, rfl⟩))).isClosed
  have hfw_disj_wall : Disjoint (fw '' parabLens2D) K_wall := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hqw, hv⟩, rfl⟩, hEq⟩
    have hw : r2bThetaAbsAlphaClamped θ.1 < α_s ∨ r2bThetaAbsAlphaClamped φ.1 < α_s := by
      rcases hqw with hq | hq
      · exact Or.inl (by dsimp only [α_mid] at hq; linarith)
      · exact Or.inr (by dsimp only [α_mid] at hq; linarith)
    exact hfw_noWall p hp θ φ v hw (by linarith [mem_closedBall_zero_iff.mp hv]) hEq.symm
  obtain ⟨δ_C0, hδC0, hδ_both⟩ := cdx24_exists_pos_dist_compact_closed
    (isCompact_parabLens2D.image_of_continuousOn hfw_c) (hKseam_cl.union hKwall_cl)
    (hfw_seam.union_right hfw_disj_wall)
  obtain ⟨B_pr, surf, hsurf_sm, hsurf_tr⟩ := r2b_torus_local_transv_cover
    ((S1.t l).htor_open j) ((S1.t l).htor_cd j) v0_isCompact_torusPunctured2D
    (fun q hq => hd ⟨(q, 0), ⟨hq, mem_closedBall_zero_iff.mpr (by simp; linarith)⟩, rfl⟩)
  obtain ⟨W_sm, τ, hW_sh, _, _, _, _, hW_surf, _, _, hW_band, hW_out, hW_c0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 P.continuous_r
      (c := 2 / 5) (L := 1 / 12) (by norm_num) (by norm_num) hcL (s24c_r1SlabClear_lipschitz η_fill)
      ((hKpref_cl).union hBdy_cl0) hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hPhi_disj_Kn hΦ_shell
      hfw_c hfw_b' hfw_d (fun p hp => hfw_s ⟨p, hp, rfl⟩) hδC0 (hTor_cl j)
      (fun p _ hth hQ => Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hth, rfl⟩ (hTor_sub_S1 j hQ))
      hsurf_sm Set.finite_empty (C_pr := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨hUf_open, hLens_Uf, hf_sm_cd⟩ := r2b_wCore_contMDiffOn W_sm
  have hW_disj_both : Disjoint (W_sm.wCore '' parabLens2D) (K_seam ∪ K_wall) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hy
    linarith [hW_c0 p hp, hδ_both (fw p) ⟨p, hp, rfl⟩ (W_sm.wCore p) hy, dist_comm (W_sm.wCore p) (fw p)]
  obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ := s24c_parTorus_trimmed_pushdown_twoWall
    ((S1.t l).htor_open j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j)
    hηQ0 hε0 (by linarith) (by dsimp only [α_mid]; linarith) hd hi hUf_open hLens_Uf hf_sm_cd
    (by rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hK; exact Set.disjoint_left.mp W_sm.disj_K ⟨_, hLens_Uf hp, rfl⟩ hK)
    (by rintro _ ⟨p, hp, rfl⟩; exact hW_sh _ ⟨_, hLens_Uf hp, rfl⟩ : W_sm.wCore '' parabLens2D ⊆ U_shell)
    (hNt_avoid.mono_right Set.subset_union_left) hNt_sh
    (fun θ φ hα hβ hq v hv => (hWallFree θ φ hα hβ hq v (by linarith)).2)
    (fun p hp θ φ v hα hv hEq => Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
      (Or.inr ⟨_, ⟨((θ, φ), v), ⟨hα, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩))
    (by rw [Set.disjoint_left]; rintro _ ⟨p, hpB, rfl⟩ hy
        exact Set.disjoint_left.mp hNt_avoid hy (Or.inr ⟨p, hpB, (hfw_b' p hpB).trans (r2b_wCore_bdry_eq W_sm hpB).symm⟩))
    (fun p hp θ φ v hq hQlt hEq => Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
      (Or.inl ⟨_, ⟨((θ, φ), v.1), ⟨⟨hq, by linarith⟩, v.2⟩, rfl⟩, hEq.symm⟩))
    (fun p hp θ φ hq hEq => by
      by_contra hle; push Not at hle
      exact Set.disjoint_left.mp hW_disj_both ⟨p, hp, rfl⟩
        (Or.inl ⟨_, ⟨((θ, φ), 0), ⟨⟨hq, by linarith⟩, mem_closedBall_self zero_le_one⟩, rfl⟩, hEq.symm⟩))
    (fun p hp θ φ hq hEq => by
      have hptau : p ∈ lensInnerMap W_sm.ε '' Metric.closedBall (0 : Euc 2) τ := by
        by_contra hnot
        have hQ : W_sm.wCore p ∈ G '' modelPuncturedTorus4D :=
          ⟨_, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, Set.mem_univ _⟩, rfl⟩, hEq.symm⟩
        by_cases hball : p ∈ lensInnerMap W_sm.ε '' Metric.ball (0 : Euc 2) (1 - W_sm.ε ^ 2 / 8)
        · exact hW_band p hball hnot hQ
        · have hct := W_sm.core_outer_eq_collarTwist p hp hball
          change W_sm.Ψ_W _ ∈ _ at hQ; rw [hct] at hQ
          exact Set.disjoint_left.mp hΦ_disj_S1 ⟨_, hW_out p hp hball, rfl⟩ (hTor_sub_S1 j hQ)
      exact hsurf_tr W_sm.wCore p (fun b u hu => hW_surf b p hptau u hu) θ φ hq)
    (fun θ φ hQ hα_gt hβ_gt => by
      have hqm : (θ, φ) ∈ torusPunctured2D := by show (1 / 16 : ℝ) ≤ _; linarith
      obtain ⟨γ, hγ0, hγ1, hγ_props⟩ := s24c_parTorus_punctured_square_path_to_seam hα₁0
        (by linarith) θ φ hqm hα_gt.le hβ_gt.le
      obtain ⟨ε₀, hε₀0, hD⟩ := cdx24_round1_str_torus_cap_path Qv hLift ownProbe S1 hS1_own l j sph_l
        γ (fun s => (hγ_props s).1) hγ1 hK_ext_cl hUshell_open hSph_avoid hSph_shell hK_ext_base hS1_shell
        (fun s v hmem => by
          have hmod : torusThickMap (γ s).1.1 (γ s).2.1 v.1 ∈ modelPuncturedTorus4D :=
            ⟨(γ s, v), ⟨(hγ_props s).1, Set.mem_univ _⟩, rfl⟩
          rw [hKext_eq] at hmem
          rcases hmem with hk | hb
          · exact Set.disjoint_left.mp hKavoid_tor ⟨_, hmod, rfl⟩ hk
          · exact (hWallFree (γ s).1 (γ s).2 (hγ_props s).2.1 (hγ_props s).2.2
              (hγ_props s).1 v.1 (by linarith [mem_closedBall_zero_iff.mp v.2])).2 hb)
      refine hLiftTor θ φ ε hε0 (by linarith) hqm
        (fun s hs1 hsle w => hd ⟨((θ, φ), s • w.1), ⟨hqm, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith),
            norm_eq_one_of_boundaryS1 w, mul_one]; linarith⟩, rfl⟩) hi
        (fun s hs1 hsle w => by
          have hns : ‖s • w.1‖ = s := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w, mul_one]
          have hmem : G (torusThickMap θ.1 φ.1 (s • w.1)) ∈ G '' (mkT '' ({q : BoundaryS1 × BoundaryS1 |
              1 / 16 + η_Q / 2 ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} ×ˢ
              Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
            ⟨_, ⟨((θ, φ), s • w.1), ⟨show 1 / 16 + η_Q / 2 ≤ _ by linarith,
              mem_closedBall_zero_iff.mpr (by rw [hns]; linarith)⟩, rfl⟩, rfl⟩
          exact ⟨fun hbad => hbad.elim
            (fun hkp => Set.disjoint_left.mp hNt_avoid hmem (Or.inl hkp))
            (fun hbB => (hWallFree θ φ hα_gt.le hβ_gt.le hqm (s • w.1) (by rw [hns]; linarith)).2 hbB),
            hNt_sh hmem⟩)
        ⟨ε₀, hε₀0, fun ε' hε'0 hε'le => by
          obtain ⟨D, hDb, hDd, hDs⟩ := hD ε' hε'0 hε'le
          exact ⟨D, fun w => by rw [hDb w, hγ0], hDd.mono_right hKpref_in_ext_S1, hDs⟩⟩)
  exact ⟨f', hf'_c, fun p hp => (hf'_b p hp).trans (r2b_wCore_bdry_eq W_sm hp), by rw [← hKpref_eq] at hf'_d; exact hf'_d, hf'_s⟩
end
#print axioms cdx24_round1_torus_finish_after_walls
end Poincare4DModern.Core
