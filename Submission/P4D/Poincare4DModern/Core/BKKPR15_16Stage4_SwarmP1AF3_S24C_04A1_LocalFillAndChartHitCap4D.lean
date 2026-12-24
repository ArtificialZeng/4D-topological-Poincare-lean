import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03A_Round1BudgetAndObstacles4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B1_Stage1BaseCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step C — Module 04A1: Radial `.localFill` 4-Ball Clearing & Generic Chart Hit Meridian Cap
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_04A1_LocalFillAndChartHitCap4D`)

Provides the two foundational Step-C primitives shared across all Round-1 cap-separation variants:

1. **`s24c_clear_localFill_ball_one`** & **`s24c_clear_localFill_puncture`**:
   Elementary radial 4-box pushout from the single center point `F (euc2ProdToEuc4 (u_c, 0))`
   (using the positively homogeneous box norm `R(u, v) = max (‖u - u_c‖ / δ_c) ‖v‖` and the
   linear ramp `σ(t) = 1 + ε + (ε / (1 + 2*ε)) * t`), simultaneously clearing BOTH the closed
   `.localFill` 4-ball `s24cPunctureClosedBall S1 l j` AND its contained `.localFill` torus
   `(S1.t l).torusMap j '' modelPuncturedTorus4D` (`fill.htor_sub`) whenever `f '' parabLens2D`
   misses the single center point `F (u_c, 0)`!
2. **`s24c_chart_hit_meridian_cap_trim`**:
   Chart- and sphere-generic generalization of compiled `R2B_05B1.r2b_stage1_hit_meridian_cap_trim`,
   working for ANY smooth 4D chart `(F, UF)` (raw `(S1.B.base l).F (S1.ρ l)` OR `S2B_03B`
   straightened `F_str l := F l ∘ Φ.toEquiv`) and ANY single `CInfFramedSphere` (including
   `S24CRound1SphereOne` and `Sub24FirstSphereFamily`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace unitInterval Classical

section GenericLocalFillAndHitCap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: `dist (euc2ProdToEuc4 (u₁, v₁)) (euc2ProdToEuc4 (u₂, v₂)) ≤ dist u₁ u₂ + dist v₁ v₂`. -/
lemma s24c_euc2Prod_dist_le (u₁ v₁ u₂ v₂ : Euc 2) :
    dist (euc2ProdToEuc4 (u₁, v₁)) (euc2ProdToEuc4 (u₂, v₂)) ≤ dist u₁ u₂ + dist v₁ v₂ := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u₁, v₁) - euc2ProdToEuc4 (u₂, v₂) =
      euc2ProdToEuc4 (u₁ - u₂, v₁ - v₂) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (u₁ - u₂, v₁ - v₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (euc2ProdToEuc4 (u₁ - u₂, v₁ - v₂)), norm_nonneg (u₁ - u₂),
    norm_nonneg (v₁ - v₂)]

/-- Helper: Euclidean-product compactness thickening containment inside an open set `U ⊆ Euc4`. -/
lemma s24c_exists_prod_thick_in_open
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) {U : Set Euc4} (hU_open : IsOpen U)
    (hsub : euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U) :
    ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      euc2ProdToEuc4 '' (Metric.cthickening δ A ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ U := by
  by_cases hAne : A.Nonempty
  · have hK_cpt : IsCompact (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
    obtain ⟨r₀, hr₀0, hr₀_sub⟩ := hK_cpt.exists_thickening_subset_open hU_open hsub
    refine ⟨r₀ / 4, r₀ / 8, by positivity, by positivity, ?_⟩
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨u₀, hu₀, hdu⟩ := hA_cpt.exists_infDist_eq_dist hAne u
    have hdu_le : dist u u₀ ≤ r₀ / 4 := by
      rw [← hdu]
      change (Metric.infEDist u A).toReal ≤ r₀ / 4
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (Metric.mem_cthickening_iff.mp hu)
    have hv_le : ‖v‖ ≤ 1 + 2 * (r₀ / 8) := mem_closedBall_zero_iff.mp hv
    let v₀ : Euc 2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
    have hv₀_mem : v₀ ∈ Metric.closedBall (0 : Euc 2) 1 := by
      dsimp only [v₀]; split_ifs with h1
      · exact mem_closedBall_zero_iff.mpr h1
      · push Not at h1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
          inv_mul_cancel₀ (by linarith)]
    have hdv_le : dist v v₀ ≤ 2 * (r₀ / 8) := by
      dsimp only [v₀]; split_ifs with h1
      · rw [dist_self]; positivity
      · push Not at h1
        have hv_pos : 0 < ‖v‖ := by linarith
        have hdiff : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by module
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by
          rw [sub_nonneg, inv_le_one₀ hv_pos]; exact h1.le), sub_mul, one_mul,
          inv_mul_cancel₀ hv_pos.ne']
        linarith
    refine hr₀_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (u₀, v₀), ⟨(u₀, v₀), ⟨hu₀, hv₀_mem⟩, rfl⟩, ?_⟩)
    exact (s24c_euc2Prod_dist_le u v u₀ v₀).trans_lt (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    simp [Metric.cthickening_empty]

/-- Smooth local diffeomorphism `F : UF → M` maps open subsets of `UF` to open subsets of `M`. -/
lemma s24c_isOpen_image_of_bij_fderiv
    {F : Euc4 → M} {UF W : Set Euc4}
    (hUF : IsOpen UF) (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hW : IsOpen W) (hW_sub : W ⊆ UF) :
    IsOpen (F '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzW, rfl⟩
  have hzUF : z ∈ UF := hW_sub hzW
  let e := chartAt Euc4 (F z)
  have hFz_src : F z ∈ e.source := mem_chart_source Euc4 (F z)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
  have hcd : ContDiffAt ℝ ∞ (e ∘ F) z := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFz_src)).comp z (hF_cd.contMDiffAt (hUF.mem_nhds hzUF)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z).toLinearMap (hF_bij z hzUF)).toContinuousLinearEquiv
  have hst : HasStrictFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) z := by
    have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z := by ext v; rfl
    rw [this]; exact hcd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hcd.toOpenPartialHomeomorph (e ∘ F) hst.hasFDerivAt (by simp)
  have hz_ph : z ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source hst.hasFDerivAt (by simp)
  let W' : Set Euc4 := W ∩ F ⁻¹' e.source ∩ ph.source
  have hW'_open : IsOpen W' :=
    ((hF_cd.continuousOn.mono hW_sub).isOpen_inter_preimage hW e.open_source).inter ph.open_source
  have hzW' : z ∈ W' := ⟨⟨hzW, hFz_src⟩, hz_ph⟩
  have hT_open : IsOpen (ph '' W') := by
    have hEq : ph '' W' = ph.target ∩ ph.symm ⁻¹' W' := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨ph.map_source hx.2, by simpa [ph.left_inv hx.2] using hx⟩
      · rintro ⟨hy, hsy⟩
        exact ⟨ph.symm y, hsy, ph.right_inv hy⟩
    rw [hEq]; exact ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW'_open
  let V_M : Set M := e.source ∩ e ⁻¹' (ph '' W')
  have hVM_open : IsOpen V_M := e.continuousOn.isOpen_inter_preimage e.open_source hT_open
  have hFz_VM : F z ∈ V_M := ⟨hFz_src, ⟨z, hzW', rfl⟩⟩
  refine Filter.mem_of_superset (hVM_open.mem_nhds hFz_VM) ?_
  rintro y ⟨hy_src, x, hxW', hph_eq⟩
  have heq : e (F x) = e y := hph_eq
  exact ⟨x, hxW'.1.1, e.injOn hxW'.1.2 hy_src heq⟩

/-- **Generic Radial 4-Box Clearing (`s24c_clear_localFill_ball_one`)**:
Given a smooth 4D chart `(F, UF)` injective on the closed 4-box
`B₀ = euc2ProdToEuc4 '' (closedBall u_c δ_c ×ˢ closedBall 0 1)` with `F '' B₀ ⊆ U_shell \ K_avoid`,
and ANY continuous map `f` on `parabLens2D` inside `U_shell \ K_avoid` whose boundary avoids
`F '' B₀` and whose image misses the single center point `F (euc2ProdToEuc4 (u_c, 0))`, pushes
`f` radially off `F '' B₀` inside a tiny enlarged box `B(1 + 2 * ε)` while fixing `parabLensBdry2D`
and preserving `U_shell \ K_avoid`! -/
theorem s24c_clear_localFill_ball_one
    {F : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {u_c : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c)
    (hB0_sub : euc2ProdToEuc4 '' (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hB0_inj : Set.InjOn F
      (euc2ProdToEuc4 '' (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hB0_avoid : Disjoint
      (F '' (euc2ProdToEuc4 '' (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1)))
      K_avoid)
    (hB0_shell : F '' (euc2ProdToEuc4 ''
      (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆ U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D)
      (F '' (euc2ProdToEuc4 '' (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1))))
    (hf_miss_center : F (euc2ProdToEuc4 (u_c, 0)) ∉ f '' parabLens2D) :
    ∃ (ε : ℝ) (f' : Euc 2 → M),
      0 < ε ∧
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_avoid ∪ F '' (euc2ProdToEuc4 ''
          (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      f' '' parabLens2D ⊆ f '' parabLens2D ∪
        F '' (euc2ProdToEuc4 ''
          (Metric.closedBall u_c ((1 + 2 * ε) * δ_c) ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) := by
  let B0 : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.closedBall u_c δ_c ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hB0_cpt : IsCompact B0 :=
    ((isCompact_closedBall u_c δ_c).prod (isCompact_closedBall (0 : Euc 2) 1)).image
      euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hB0_cpt hB0_sub hF_cd hF_bij hB0_inj
  have hbdry_sub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1]
    exact ⟨hq.1, by rcases hq.2 with h | h <;> linarith, by rcases hq.2 with h | h <;> linarith⟩
  have hbdry_cpt : IsCompact parabLensBdry2D := by
    have hp0 : Continuous (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hp1 : Continuous (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hcl : IsClosed parabLensBdry2D :=
      (isClosed_le hp0.abs continuous_const).inter
        ((isClosed_eq hp1 ((hp0.pow 2).sub continuous_const)).union
          (isClosed_eq hp1 (continuous_const.sub (hp0.pow 2))))
    exact isCompact_parabLens2D.of_isClosed_subset hcl hbdry_sub
  have hbdry_cl : IsClosed (f '' parabLensBdry2D) :=
    (hbdry_cpt.image_of_continuousOn (hf_cont.mono hbdry_sub)).isClosed
  let U_good : Set Euc4 :=
    Metric.thickening r_inj B0 ∩ F ⁻¹' (U_shell ∩ K_avoidᶜ ∩ (f '' parabLensBdry2D)ᶜ)
  have hUgood_open : IsOpen U_good :=
    (hF_cd.continuousOn.mono hrinj_sub).isOpen_inter_preimage Metric.isOpen_thickening
      ((hU_open.inter hK_cl.isOpen_compl).inter hbdry_cl.isOpen_compl)
  have hB0_Ugood : B0 ⊆ U_good := fun z hz =>
    ⟨Metric.self_subset_thickening hrinj0 B0 hz,
     ⟨hB0_shell ⟨z, hz, rfl⟩, Set.disjoint_left.mp hB0_avoid ⟨z, hz, rfl⟩⟩,
     fun hfb => Set.disjoint_left.mp hf_bdry_miss hfb ⟨z, hz, rfl⟩⟩
  obtain ⟨δ_th, ε_th, hδth0, hεth0, hTh_sub⟩ :=
    s24c_exists_prod_thick_in_open (isCompact_closedBall u_c δ_c) hUgood_open hB0_Ugood
  let ε : ℝ := min ε_th (δ_th / (2 * δ_c))
  have hε0 : 0 < ε := lt_min hεth0 (by positivity)
  have hε_le : ε ≤ ε_th := min_le_left _ _
  have h2εδ_le : 2 * ε * δ_c ≤ δ_th := by
    have h1 : ε ≤ δ_th / (2 * δ_c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  let R : Euc4 → ℝ := fun z =>
    max (‖euc4FstCLM z - u_c‖ / δ_c) ‖euc4SndCLM z‖
  have hR_cont : Continuous R :=
    (((euc4FstCLM.continuous.sub continuous_const).norm).div_const δ_c).max
      euc4SndCLM.continuous.norm
  have hR_nonneg : ∀ z, 0 ≤ R z := fun z => le_max_of_le_right (norm_nonneg _)
  have hR_eq_zero : ∀ z, R z = 0 ↔ z = euc2ProdToEuc4 (u_c, 0) := fun z => by
    constructor
    · intro h0
      have h1 : ‖euc4FstCLM z - u_c‖ / δ_c ≤ 0 := h0 ▸ le_max_left _ _
      have h2 : ‖euc4SndCLM z‖ ≤ 0 := h0 ▸ le_max_right _ _
      have hf0 : euc4FstCLM z = u_c := by
        have h1' : ‖euc4FstCLM z - u_c‖ ≤ 0 * δ_c := (div_le_iff₀ hδc0).mp h1
        rw [zero_mul] at h1'
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h1')
      have hs0 : euc4SndCLM z = 0 := norm_le_zero_iff.mp h2
      ext i; fin_cases i
      · exact congrArg (fun v : Euc 2 => v 0) hf0
      · exact congrArg (fun v : Euc 2 => v 1) hf0
      · exact congrArg (fun v : Euc 2 => v 0) hs0
      · exact congrArg (fun v : Euc 2 => v 1) hs0
    · rintro rfl
      simp [R, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  let B_big : Set Euc4 :=
    euc2ProdToEuc4 '' (Metric.closedBall u_c ((1 + 2 * ε) * δ_c) ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hBbig_iff : ∀ z : Euc4, z ∈ B_big ↔ R z ≤ 1 + 2 * ε := fun z => by
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      refine max_le ?_ ?_
      · rw [div_le_iff₀ hδc0]
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, Metric.mem_closedBall, dist_eq_norm] using hu
      · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff] using hv
    · intro hle
      refine ⟨(euc4FstCLM z, euc4SndCLM z), ⟨?_, ?_⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact (div_le_iff₀ hδc0).mp ((le_max_left _ _).trans hle)
      · exact mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hle)
  have hB0_iff : ∀ z : Euc4, z ∈ B0 ↔ R z ≤ 1 := fun z => by
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      refine max_le ?_ ?_
      · rw [div_le_iff₀ hδc0, one_mul]
        simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, Metric.mem_closedBall, dist_eq_norm] using hu
      · simpa [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, mem_closedBall_zero_iff] using hv
    · intro hle
      refine ⟨(euc4FstCLM z, euc4SndCLM z), ⟨?_, ?_⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have := (div_le_iff₀ hδc0).mp ((le_max_left _ _).trans hle); linarith
      · exact mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hle)
  have hBbig_sub_Ugood : B_big ⊆ U_good := by
    refine Set.Subset.trans ?_ hTh_sub
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨(u, v), ⟨?_, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have hdu : ‖u - u_c‖ ≤ δ_c + δ_th := by linarith
    by_cases h1 : ‖u - u_c‖ ≤ δ_c
    · exact Metric.self_subset_cthickening _ (by rwa [Metric.mem_closedBall, dist_eq_norm])
    · push Not at h1
      have hpos : 0 < ‖u - u_c‖ := lt_trans hδc0 h1
      let u0 : Euc 2 := u_c + (δ_c / ‖u - u_c‖) • (u - u_c)
      have hu0 : u0 ∈ Metric.closedBall u_c δ_c := by
        rw [Metric.mem_closedBall, dist_eq_norm]; dsimp only [u0]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hδc0.le hpos.le),
          div_mul_cancel₀ _ hpos.ne']
      have hdist : dist u u0 ≤ δ_th := by
        have hsub : u - u0 = (1 - δ_c / ‖u - u_c‖) • (u - u_c) := by dsimp only [u0]; module
        rw [dist_eq_norm, hsub, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hpos).mpr h1.le)),
          sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; linarith
      exact Metric.mem_cthickening_of_dist_le u u0 δ_th _ hu0 hdist
  have hBbig_cpt : IsCompact B_big :=
    ((isCompact_closedBall u_c ((1 + 2 * ε) * δ_c)).prod
      (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image euc2ProdToEuc4CLM.continuous
  have hBbig_inj : Set.InjOn F B_big := hrinj.mono (hBbig_sub_Ugood.trans Set.inter_subset_left)
  have hBbig_UF : B_big ⊆ UF := (hBbig_sub_Ugood.trans Set.inter_subset_left).trans hrinj_sub
  -- Compact-to-T2 homeomorphism `B_big ≃ₜ F '' B_big`.
  have : CompactSpace B_big := isCompact_iff_compactSpace.mp hBbig_cpt
  let fEq : B_big ≃ (F '' B_big) := Equiv.Set.imageOfInjOn F B_big hBbig_inj
  let eBox : B_big ≃ₜ (F '' B_big) :=
    Continuous.homeoOfEquivCompactToT2 (f := fEq)
      ((continuousOn_iff_continuous_domRestrict.mp (hF_cd.continuousOn.mono hBbig_UF)).subtype_mk
        fun z => ⟨z.1, z.2, rfl⟩)
  let invBox : M → Euc4 := fun y => if hy : y ∈ F '' B_big then (eBox.symm ⟨y, hy⟩).1 else 0
  have hinvBox_eq : ∀ z ∈ B_big, invBox (F z) = z := fun z hz => by
    dsimp only [invBox]; rw [dite_eq_left ⟨z, hz, rfl⟩]
    exact congrArg Subtype.val (eBox.symm_apply_apply ⟨z, hz⟩)
  have hinvBox_mem : ∀ y ∈ F '' B_big, invBox y ∈ B_big := fun y hy => by
    dsimp only [invBox]; rw [dite_eq_left hy]; exact (eBox.symm ⟨y, hy⟩).2
  have hinvBox_F : ∀ y ∈ F '' B_big, F (invBox y) = y := fun y hy => by
    rcases hy with ⟨z, hz, rfl⟩; rw [hinvBox_eq z hz]
  have hinvBox_cont : ContinuousOn invBox (F '' B_big) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp eBox.symm.continuous).congr fun ⟨y, hy⟩ => by
      change (eBox.symm ⟨y, hy⟩).1 = invBox y
      dsimp only [invBox]; rw [dite_eq_left hy]
  -- Smooth linear radial pushout `pushZ z` for `0 < R z ≤ 1 + 2 * ε`.
  let pushZ : Euc4 → Euc4 := fun z =>
    let t := R z
    let s := (1 + ε + (ε / (1 + 2 * ε)) * t) / t
    euc2ProdToEuc4 (u_c + s • (euc4FstCLM z - u_c), s • euc4SndCLM z)
  have hpushZ_R : ∀ z, 0 < R z → R (pushZ z) = 1 + ε + (ε / (1 + 2 * ε)) * R z := fun z ht => by
    let s := (1 + ε + (ε / (1 + 2 * ε)) * R z) / R z
    have hs_pos : 0 < s := div_pos (by positivity) ht
    have h1 : euc4FstCLM (pushZ z) = u_c + s • (euc4FstCLM z - u_c) := by
      dsimp only [pushZ, s, euc4FstCLM]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    have h2 : euc4SndCLM (pushZ z) = s • euc4SndCLM z := by
      dsimp only [pushZ, s, euc4SndCLM]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
    calc R (pushZ z)
        = max (‖s • (euc4FstCLM z - u_c)‖ / δ_c) ‖s • euc4SndCLM z‖ := by
            simp only [R, h1, h2, add_sub_cancel_left]
      _ = max (s * (‖euc4FstCLM z - u_c‖ / δ_c)) (s * ‖euc4SndCLM z‖) := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_div_assoc]
      _ = s * R z := (mul_max_of_nonneg _ _ hs_pos.le).symm
      _ = 1 + ε + (ε / (1 + 2 * ε)) * R z := div_mul_cancel₀ _ ht.ne'
  have hpushZ_eq_self : ∀ z, R z = 1 + 2 * ε → pushZ z = z := fun z ht => by
    dsimp only [pushZ]
    have hs1 : (1 + ε + (ε / (1 + 2 * ε)) * R z) / R z = 1 := by
      rw [ht]; field_simp [show (1 + 2 * ε : ℝ) ≠ 0 by linarith]; ring
    rw [hs1, one_smul, one_smul, add_sub_cancel]
    ext i; fin_cases i <;> rfl
  let f' : Euc 2 → M := fun p => if f p ∈ F '' B_big then F (pushZ (invBox (f p))) else f p
  have hR_pos_on : ∀ p ∈ parabLens2D, f p ∈ F '' B_big → 0 < R (invBox (f p)) := fun p hp hfb => by
    refine lt_of_le_of_ne (hR_nonneg _) (Ne.symm fun h0 => hf_miss_center ⟨p, hp, ?_⟩)
    have hz := (hR_eq_zero _).mp h0
    rw [← hz, hinvBox_F _ hfb]
  have hpush_mem : ∀ p ∈ parabLens2D, f p ∈ F '' B_big →
      pushZ (invBox (f p)) ∈ B_big ∧ 1 + ε < R (pushZ (invBox (f p))) := fun p hp hfb => by
    have ht0 := hR_pos_on p hp hfb
    have htle : R (invBox (f p)) ≤ 1 + 2 * ε := (hBbig_iff _).mp (hinvBox_mem _ hfb)
    rw [hBbig_iff, hpushZ_R _ ht0]
    have hmul : (ε / (1 + 2 * ε)) * R (invBox (f p)) ≤ ε := by
      have := mul_le_mul_of_nonneg_left htle (show 0 ≤ ε / (1 + 2 * ε) by positivity)
      rwa [div_mul_cancel₀ _ (show (1 + 2 * ε : ℝ) ≠ 0 by linarith)] at this
    exact ⟨by linarith, by nlinarith [show 0 < ε / (1 + 2 * ε) by positivity]⟩
  -- Continuity of `f'` via two closed sets covering `parabLens2D`.
  let B_int : Set Euc4 := {z : Euc4 | R z < 1 + 2 * ε}
  have hBint_open : IsOpen B_int := isOpen_lt hR_cont continuous_const
  have hBint_sub : B_int ⊆ B_big := fun z hz => (hBbig_iff z).mpr (le_of_lt hz)
  have hFBint_open : IsOpen (F '' B_int) :=
    s24c_isOpen_image_of_bij_fderiv hUF_open hF_cd hF_bij hBint_open (hBint_sub.trans hBbig_UF)
  have hFBbig_cl : IsClosed (F '' B_big) :=
    (hBbig_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hBbig_UF)).isClosed
  let S₁ : Set (Euc 2) := parabLens2D ∩ f ⁻¹' (F '' B_big)
  let S₂ : Set (Euc 2) := parabLens2D ∩ f ⁻¹' (F '' B_int)ᶜ
  have hS1_cl : IsClosed S₁ :=
    hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hFBbig_cl
  have hS2_cl : IsClosed S₂ :=
    hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hFBint_open.isClosed_compl
  have hcov : parabLens2D = S₁ ∪ S₂ := by
    ext p; constructor
    · intro hp; by_cases h : f p ∈ F '' B_big
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, fun hI => h (Set.image_mono hBint_sub hI)⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hf'_cont : ContinuousOn f' parabLens2D := by
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS1_cl hS2_cl
    · have hinv_f : ContinuousOn (fun p => invBox (f p)) S₁ :=
        hinvBox_cont.comp (hf_cont.mono Set.inter_subset_left) Set.inter_subset_right
      have hpush_f : ContinuousOn (fun p => pushZ (invBox (f p))) S₁ := by
        have ht_c : ContinuousOn (fun p => R (invBox (f p))) S₁ := hR_cont.comp_continuousOn hinv_f
        have hs_c : ContinuousOn
            (fun p => (1 + ε + (ε / (1 + 2 * ε)) * R (invBox (f p))) / R (invBox (f p))) S₁ :=
          (continuousOn_const.add (continuousOn_const.mul ht_c)).div ht_c
            fun p hp => (hR_pos_on p hp.1 hp.2).ne'
        exact euc2ProdToEuc4CLM.continuous.comp_continuousOn
          ((continuousOn_const.add
            (hs_c.smul ((euc4FstCLM.continuous.comp_continuousOn hinv_f).sub continuousOn_const))).prodMk
            (hs_c.smul (euc4SndCLM.continuous.comp_continuousOn hinv_f)))
      exact ((hF_cd.continuousOn.mono hBbig_UF).comp hpush_f
        fun p hp => (hpush_mem p hp.1 hp.2).1).congr fun p hp => by
          dsimp only [f']; rw [ite_eq_left (show f p ∈ F '' B_big from hp.2)]; rfl
    · exact (hf_cont.mono Set.inter_subset_left).congr fun p hp => by
        dsimp only [f']; split_ifs with hfb
        · have hz_mem : invBox (f p) ∈ B_big := hinvBox_mem _ hfb
          have hge : 1 + 2 * ε ≤ R (invBox (f p)) := by
            by_contra hlt; push Not at hlt
            exact hp.2 ⟨invBox (f p), hlt, hinvBox_F _ hfb⟩
          have heq : R (invBox (f p)) = 1 + 2 * ε := le_antisymm ((hBbig_iff _).mp hz_mem) hge
          rw [hpushZ_eq_self _ heq, hinvBox_F _ hfb]
        · rfl
  refine ⟨ε, f', hε0, hf'_cont, fun p hp => ?_, ?_, ?_, ?_⟩
  · dsimp only [f']; rw [ite_eq_right]; rintro ⟨z, hz, hEq⟩
    exact (hBbig_sub_Ugood hz).2.2 ⟨p, hp, hEq.symm⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hK | hB)
    · dsimp only [f'] at hK; split_ifs at hK with hfb
      · exact (hBbig_sub_Ugood (hpush_mem p hp hfb).1).2.1.2 hK
      · exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ hK
    · dsimp only [f'] at hB; split_ifs at hB with hfb
      · rcases hB with ⟨z0, hz0, hEq⟩
        have hz0_big : z0 ∈ B_big := (hBbig_iff z0).mpr (((hB0_iff z0).mp hz0).trans (by linarith))
        have hz_eq := hBbig_inj hz0_big (hpush_mem p hp hfb).1 hEq
        have h1 : R z0 ≤ 1 := (hB0_iff z0).mp hz0
        rw [hz_eq] at h1; linarith [(hpush_mem p hp hfb).2]
      · rcases hB with ⟨z0, hz0, hEq⟩
        exact hfb ⟨z0, (hBbig_iff z0).mpr (((hB0_iff z0).mp hz0).trans (by linarith)), hEq⟩
  · rintro _ ⟨p, hp, rfl⟩; dsimp only [f']; split_ifs with hfb
    · exact (hBbig_sub_Ugood (hpush_mem p hp hfb).1).2.1.1
    · exact hf_shell ⟨p, hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩; dsimp only [f']; split_ifs with hfb
    · exact Or.inr ⟨pushZ (invBox (f p)), (hpush_mem p hp hfb).1, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩

/-- Convenience specialization to a `.localFill` Stage-1 puncture `(l, j)`: simultaneously clears
BOTH `s24cPunctureClosedBall S1 l j` AND `(S1.t l).torusMap j '' modelPuncturedTorus4D`! -/
theorem s24c_clear_localFill_puncture
    [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (hloc : ¬ S1.isParTorus l j)
    (hB0_sub : euc2ProdToEuc4 ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
      (S1.B.base l).UF (S1.ρ l))
    (hB0_inj : Set.InjOn ((S1.B.base l).F (S1.ρ l))
      (euc2ProdToEuc4 ''
        (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hB0_avoid : Disjoint (s24cPunctureClosedBall S1 l j) K_avoid)
    (hB0_shell : s24cPunctureClosedBall S1 l j ⊆ U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D) (s24cPunctureClosedBall S1 l j))
    (hf_miss_center : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S1.C l).u j, 0)) ∉
      f '' parabLens2D) :
    ∃ (ε : ℝ) (f' : Euc 2 → M),
      0 < ε ∧
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D)
        (K_avoid ∪ s24cPunctureClosedBall S1 l j ∪
          (S1.t l).torusMap j '' modelPuncturedTorus4D) ∧
      f' '' parabLens2D ⊆ U_shell ∧
      f' '' parabLens2D ⊆ f '' parabLens2D ∪
        (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
          (Metric.closedBall ((S1.C l).u j) ((1 + 2 * ε) * (S1.δ l).1 j) ×ˢ
            Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) := by
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hBall_eq : (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
      (Metric.closedBall ((S1.C l).u j) ((S1.δ l).1 j) ×ˢ Metric.closedBall (0 : Euc 2) 1)) =
      s24cPunctureClosedBall S1 l j := by
    unfold s24cPunctureClosedBall; congr 1; ext z; constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hu
      have hu1 : ‖u‖ ≤ 1 := by
        have htri := norm_add_le (u - (S1.C l).u j) ((S1.C l).u j)
        rw [sub_add_cancel] at htri
        linarith [(S1.C l).size_in (S1.δ l) j]
      exact ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), hu, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1.1, p.2.1), ⟨by rwa [Metric.mem_closedBall, dist_eq_norm], p.2.2⟩, rfl⟩
  have htor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ s24cPunctureClosedBall S1 l j := by
    cases hk : S1.kind l j with
    | localFill _ fill hteq _ _ _ _ _ =>
      rw [hteq]; exact fill.htor_sub
    | parallelTorus =>
      exact False.elim (hloc (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
  obtain ⟨ε, f', hε0, hc, hb, hd, hs, hsub⟩ :=
    s24c_clear_localFill_ball_one hOK.1 hOK.2.1 hOK.2.2.1
      ((S1.C l).size_pos (S1.δ l) j) hB0_sub hB0_inj hK_cl hU_open
      (hBall_eq.symm ▸ hB0_avoid) (hBall_eq.symm ▸ hB0_shell)
      hf_cont hf_avoid hf_shell (hBall_eq.symm ▸ hf_bdry_miss) hf_miss_center
  rw [hBall_eq] at hd
  exact ⟨ε, f', hε0, hc, hb,
    Disjoint.union_right hd ((hd.mono_right Set.subset_union_right).mono_right htor_sub),
    hs, hsub⟩

set_option maxHeartbeats 1600000 in
/-- **Chart- and Sphere-Generic Trimmed Hit-Point Meridian Cap (`s24c_chart_hit_meridian_cap_trim`)**:
Generalizes `R2B_05B1.r2b_stage1_hit_meridian_cap_trim` to ANY smooth 4D chart `(F, UF)` (raw or
straightened via `S2B_03B`) and ANY single `CInfFramedSphere` hitting `F (A_ret × {0})` uniquely
and transversely at `x_hit ∈ interior A_in`! -/
theorem s24c_chart_hit_meridian_cap_trim
    {F : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {A_ret A_in : Set (Euc 2)}
    (hAret_cpt : IsCompact A_ret) (hAin_cpt : IsCompact A_in) (hAin_sub : A_in ⊆ A_ret)
    (hKret_sub : euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ UF)
    (hKret_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)))
    {K_obs : Set M} (S : CInfFramedSphere M K_obs) (u_hit : SphereS2) (x_hit : Euc 2)
    (hx_int_Ain : x_hit ∈ interior A_in)
    (hHit_eq : F (euc2ProdToEuc4 (x_hit, 0)) = S.core u_hit)
    (hHit_unique : ∀ (y : SphereS2) (u : Euc 2), u ∈ A_ret →
      S.core y = F (euc2ProdToEuc4 (u, 0)) → y = u_hit)
    (hHit_transv : IsManifoldTransverseAt 4
      (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D S u_hit) x_hit (sphereLocalCoord4D u_hit))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSph_avoid : Disjoint (Set.range S.core) K_avoid)
    (hSph_shell : Set.range S.core ⊆ U_shell)
    (hAin_avoid : Disjoint
      (F '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1))) K_avoid)
    (hAin_shell : F '' (euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆ U_shell)
    (hSph_miss_rim : Disjoint (Set.range S.core)
      (F '' (euc2ProdToEuc4 '' ((A_ret \ A_in) ×ˢ Metric.closedBall (0 : Euc 2) 1)))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_hit : C(ClosedD2, M),
          (∀ z : BoundaryS1, D_hit (boundaryS1ToD2 z) =
            F (euc2ProdToEuc4 (x_hit, (1 + ε) • z.1))) ∧
          Disjoint (Set.range D_hit)
            (K_avoid ∪ F '' (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1))) ∧
          Set.range D_hit ⊆ U_shell := by
  let K_ret : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKret_cpt : IsCompact K_ret :=
    (hAret_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKret_cpt hKret_sub hF_cd hF_bij hKret_inj
  let V_big : Set Euc4 := Metric.thickening r_inj K_ret
  have hVbig_open : IsOpen V_big := Metric.isOpen_thickening
  let U_good : Set Euc4 := V_big ∩ F ⁻¹' (U_shell ∩ K_avoidᶜ)
  have hUgood_open : IsOpen U_good :=
    (hF_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hVbig_open
      (hU_open.inter hK_cl.isOpen_compl)
  have hAin_sub_Ugood : euc2ProdToEuc4 '' (A_in ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_good := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(u, v), ⟨hAin_sub hu, hv⟩, rfl⟩,
      hAin_shell ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩,
      Set.disjoint_left.mp hAin_avoid ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩
  obtain ⟨δ_big, ε_1, hδbig0, hε10, hSupp_sub_Ugood⟩ :=
    s24c_exists_prod_thick_in_open hAin_cpt hUgood_open hAin_sub_Ugood
  let K_big : Set (Euc 2) := Metric.cthickening δ_big A_in
  have hKbig_cpt : IsCompact K_big := by
    obtain ⟨R_A, hRA⟩ := hAret_cpt.isBounded.subset_closedBall (0 : Euc 2)
    refine (isCompact_closedBall (0 : Euc 2) (R_A + δ_big)).of_isClosed_subset
      Metric.isClosed_cthickening fun u hu => ?_
    obtain ⟨u₀, hu₀, hdu⟩ := hAin_cpt.exists_infDist_eq_dist ⟨x_hit, interior_subset hx_int_Ain⟩ u
    have hdu_le : dist u u₀ ≤ δ_big := by
      rw [← hdu]; change (Metric.infEDist u A_in).toReal ≤ δ_big
      exact ENNReal.toReal_le_of_le_ofReal hδbig0.le (Metric.mem_cthickening_iff.mp hu)
    rw [mem_closedBall_zero_iff]
    calc ‖u‖ = ‖(u - u₀) + u₀‖ := by abel_nf
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ ≤ δ_big + R_A := add_le_add (by simpa [dist_eq_norm] using hdu_le)
          (mem_closedBall_zero_iff.mp (hRA (hAin_sub hu₀)))
      _ = R_A + δ_big := add_comm _ _
  have hAin_sub_int_Kbig : A_in ⊆ interior K_big :=
    (Metric.self_subset_thickening hδbig0 A_in).trans
      (interior_maximal (Metric.thickening_subset_cthickening δ_big A_in) Metric.isOpen_thickening)
  let z₀ : Euc4 := euc2ProdToEuc4 (x_hit, 0)
  have hx₀_ret : x_hit ∈ A_ret := hAin_sub (interior_subset hx_int_Ain)
  have hz₀_Kret : z₀ ∈ K_ret := ⟨(x_hit, 0), ⟨hx₀_ret, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hz₀_UF : z₀ ∈ UF := hKret_sub hz₀_Kret
  let β : Euc 2 → M := fun w => S.extMap (sphereReflectTo u_hit (sphereS2HemispherePlus w), 0)
  have hβ_core : ∀ w : Euc 2, β w = S.core
      ⟨sphereReflectTo u_hit (sphereS2HemispherePlus w),
        sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere w)⟩ := fun w =>
    S.extMap_eq ⟨_, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere w)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
  have hβ_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β :=
    S.contMDiff_extMap.comp
      (((contDiff_sphereReflectTo _).comp contDiff_sphereS2HemispherePlus).prodMk contDiff_const).contMDiff
  have hβ0 : β 0 = F z₀ := by
    rw [hβ_core 0, hHit_eq]; congr 1; apply Subtype.ext
    have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    exact (congrArg (sphereReflectTo u_hit) h0).trans (sphereReflectTo_northPole _)
  have hTr_ref : IsManifoldTransverseAt 4 (fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) β x_hit 0 :=
    r2b_local_hit_transverse_reflected S u_hit hHit_transv
  let e := chartAt Euc4 (F z₀)
  have hFz₀_src : F z₀ ∈ e.source := mem_chart_source Euc4 (F z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
  have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hFz₀_src)).comp z₀
      (hF_cd.contMDiffAt (hUF_open.mem_nhds hz₀_UF)))
  let LF : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z₀).toLinearMap (hF_bij z₀ hz₀_UF)).toContinuousLinearEquiv
  have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) z₀ := by ext v; rfl
    rw [this]; exact hfF_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
  have hβ_e_cd : ContDiffAt ℝ ∞ (e ∘ β) 0 := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hβ0.symm ▸ hFz₀_src))).comp 0 hβ_cd.contMDiffAt)
  let ψ : Euc 2 → Euc4 := fun w => ph.symm (e (β w))
  have hψ_cd : ContDiffAt ℝ ∞ ψ 0 :=
    (show ContDiffAt ℝ ∞ ph.symm (e (β 0)) by
      rw [hβ0]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp)).comp 0 hβ_e_cd
  have hψ0 : ψ 0 = z₀ := by dsimp only [ψ]; rw [hβ0]; exact ph.left_inv hz₀_ph
  let a : Euc 2 → Euc 2 := fun w => euc4FstCLM (ψ w)
  let b : Euc 2 → Euc 2 := fun w => euc4SndCLM (ψ w)
  have ha_cd : ContDiffAt ℝ ∞ a 0 := euc4FstCLM.contDiff.contDiffAt.comp 0 hψ_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hψ_cd
  have ha0 : a 0 = x_hit := by
    dsimp only [a]; rw [hψ0]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (x_hit, 0))).1 = x_hit
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hb0 : b 0 = 0 := by
    dsimp only [b]; rw [hψ0]
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (x_hit, 0))).2 = 0
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b 0
  have hL_bij : Function.Bijective L := by
    have hspan := hTr_ref hβ0.symm
    change LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) x_hit).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap = ⊤ at hspan
    have hfd_α : fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) x_hit =
        (LF : Euc4 →L[ℝ] Euc4).comp (euc2ProdToEuc4CLM.comp
          ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) :=
      (hLF_st.hasFDerivAt.comp x_hit
        (euc2ProdToEuc4CLM.hasFDerivAt.comp x_hit
          ((hasFDerivAt_id x_hit).prodMk (hasFDerivAt_const 0 x_hit)))).fderiv
    have hfd_β : fderiv ℝ (e ∘ β) 0 = (LF : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ ψ 0) := by
      have hev : (e ∘ β) =ᶠ[𝓝 (0 : Euc 2)] (e ∘ F) ∘ ψ := by
        filter_upwards [hβ_e_cd.continuousAt (ph.open_target.mem_nhds
          (show (e ∘ β) 0 ∈ ph.target by
            dsimp only [Function.comp_apply]; rw [hβ0]; exact ph.map_source hz₀_ph))] with w hw
        exact (ph.right_inv hw).symm
      rw [hev.fderiv_eq]
      have hLF_at : HasFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) (ψ 0) := by
        rw [hψ0]; exact hLF_st.hasFDerivAt
      exact (hLF_at.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hsurj : Function.Surjective L := fun y => by
      have hmem : LF (euc2ProdToEuc4 (0, y)) ∈
          LinearMap.range (fderiv ℝ (e ∘ fun u : Euc 2 => F (euc2ProdToEuc4 (u, 0))) x_hit).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ β) 0).toLinearMap := by rw [hspan]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, hadd⟩
      refine ⟨w, ?_⟩
      rw [hfd_α, hfd_β] at hadd
      have h2 := LF.injective ((map_add LF _ _).trans hadd)
      have hfd_b : L w = euc4SndCLM (fderiv ℝ ψ 0 w) := by
        change (fderiv ℝ (⇑euc4SndCLM ∘ ψ) 0) w = _
        rw [(euc4SndCLM.hasFDerivAt.comp 0 (hψ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]; rfl
      have h3 := congrArg euc4SndCLM h2
      have hu0 : (euc4ToEuc2Prod (euc2ProdToEuc4CLM (u, 0))).2 = 0 :=
        congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
      rw [hfd_b]
      simpa [map_add, euc4SndCLM, hu0, euc4ToEuc2Prod_euc2ProdToEuc4] using h3
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  obtain ⟨δ_x, hδx0, hδx_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x_hit hx_int_Ain
  let L_inv : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
  have hcL0 : 0 < c_L := by positivity
  have hcL_ge : ∀ z : BoundaryS1, c_L ≤ ‖L z.1‖ := fun z => by
    have h1 : 1 = ‖L_inv.symm (L z.1)‖ := by
      have h0 : L_inv.symm (L z.1) = z.1 := L_inv.symm_apply_apply z.1
      rw [h0, norm_eq_one_of_boundaryS1 z]
    have h2 : ‖L_inv.symm (L z.1)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L z.1‖ := by
      have hle : ‖L_inv.symm (L z.1)‖ ≤ ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L z.1‖ :=
        (L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L z.1)
      nlinarith [norm_nonneg (L z.1)]
    rw [← h1] at h2; dsimp only [c_L]; rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [mul_comm (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) ‖L z.1‖]
  obtain ⟨r_o, hro0, hro⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO)
      (show 0 < c_L / 2 by positivity))
  have hβ_pull_ev : ∀ᶠ w in 𝓝 (0 : Euc 2),
      a w ∈ Metric.ball x_hit δ_x ∧ ‖b w‖ ≤ 1 / 2 ∧
      β w ∈ e.source ∧ e (β w) ∈ ph.target ∧ β w = F (euc2ProdToEuc4 (a w, b w)) := by
    have h1 := ha_cd.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [ha0]; exact Metric.mem_ball_self hδx0))
    have h2 : ∀ᶠ w in 𝓝 (0 : Euc 2), ‖b w‖ < 1 / 2 :=
      hb_cd.continuousAt.norm ((isOpen_lt continuous_id continuous_const).mem_nhds
        (show ‖b 0‖ < (1 / 2 : ℝ) by rw [hb0, norm_zero]; norm_num))
    have h3a := hβ_e_cd.continuousAt (ph.open_target.mem_nhds
      (by dsimp only [Function.comp_apply]; rw [hβ0]; exact ph.map_source hz₀_ph))
    have h3d : ∀ᶠ w in 𝓝 (0 : Euc 2), F (ψ w) ∈ e.source :=
      ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hψ0.symm ▸ hz₀_UF))).comp hψ_cd.continuousAt)
        (e.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hψ0]; exact hFz₀_src))
    have h4 := hβ_cd.continuous.continuousAt (e.open_source.mem_nhds (by rw [hβ0]; exact hFz₀_src))
    filter_upwards [h1, h2, h3a, h3d, h4] with w hw1 hw2 hw3a hw3d hw4
    have hsplit : euc2ProdToEuc4 (a w, b w) = ψ w := euc2ProdToEuc4_euc4ToEuc2Prod (ψ w)
    exact ⟨hw1, hw2.le, hw4, hw3a, by rw [hsplit]; exact e.injOn hw4 hw3d (ph.right_inv hw3a).symm⟩
  obtain ⟨r_p, hrp0, hrp⟩ := Metric.eventually_nhds_iff.mp hβ_pull_ev
  let r_exit : ℝ := min (r_o / 2) (r_p / 2)
  have hrexit0 : 0 < r_exit := lt_min (half_pos hro0) (half_pos hrp0)
  have hrexit_o : ∀ z : BoundaryS1, ‖b (r_exit • z.1) - L (r_exit • z.1)‖ ≤ (c_L / 2) * r_exit := fun z => by
    have hz_n : ‖r_exit • z.1‖ = r_exit := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have h := hro (show dist (r_exit • z.1) 0 < r_o by
      rw [dist_zero_right, hz_n]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hro0))
    rwa [hb0, sub_zero, sub_zero, hz_n] at h
  have hrexit_p : ∀ z : BoundaryS1, a (r_exit • z.1) ∈ Metric.ball x_hit δ_x ∧
      ‖b (r_exit • z.1)‖ ≤ 1 / 2 ∧
      β (r_exit • z.1) = F (euc2ProdToEuc4 (a (r_exit • z.1), b (r_exit • z.1))) := fun z => by
    have hz_n : ‖r_exit • z.1‖ = r_exit := by
      rw [norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    have h := hrp (show dist (r_exit • z.1) 0 < r_p by
      rw [dist_zero_right, hz_n]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrp0))
    exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  have hb_line_ge : ∀ (t : ℝ) (z : BoundaryS1), 0 ≤ t → t ≤ 1 →
      (c_L / 2) * r_exit ≤ ‖(1 - t) • b (r_exit • z.1) + t • L (r_exit • z.1)‖ := fun t z ht0 ht1 => by
    have hL_ge : c_L * r_exit ≤ ‖L (r_exit • z.1)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hrexit0.le]; nlinarith [hcL_ge z]
    have htri := norm_sub_norm_le (L (r_exit • z.1)) (-((1 - t) • (b (r_exit • z.1) - L (r_exit • z.1))))
    rw [sub_neg_eq_add, norm_neg,
      show L (r_exit • z.1) + (1 - t) • (b (r_exit • z.1) - L (r_exit • z.1)) =
        (1 - t) • b (r_exit • z.1) + t • L (r_exit • z.1) by module] at htri
    have h2 : ‖(1 - t) • (b (r_exit • z.1) - L (r_exit • z.1))‖ ≤ (c_L / 2) * r_exit := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [hrexit_o z, norm_nonneg (b (r_exit • z.1) - L (r_exit • z.1))]
    linarith
  let capMap : C(ClosedD2, M) := S.core.comp (puncturedSphereCap u_hit hrexit0)
  let C_cap : Set M := Set.range capMap
  have hCcap_cpt : IsCompact C_cap := isCompact_range capMap.continuous
  have hCcap_sub_sph : C_cap ⊆ Set.range S.core := by
    rintro _ ⟨w, rfl⟩; exact ⟨puncturedSphereCap u_hit hrexit0 w, rfl⟩
  have hCcap_disj_core : Disjoint C_cap (F '' (euc2ProdToEuc4 '' (A_ret ×ˢ ({0} : Set (Euc 2))))) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩, hEq⟩
    cases hv0; exact puncturedSphereCap_avoids_pole u_hit hrexit0 w (hHit_unique _ u hu hEq.symm)
  have hCore_cpt : IsCompact (euc2ProdToEuc4 '' (A_ret ×ˢ ({0} : Set (Euc 2)))) :=
    (hAret_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hOffC_open : IsOpen (V_big ∩ F ⁻¹' C_capᶜ) :=
    (hF_cd.continuousOn.mono hr_inj_sub).isOpen_inter_preimage hVbig_open hCcap_cpt.isClosed.isOpen_compl
  obtain ⟨r_c, hrc0, hrc_sub⟩ := hCore_cpt.exists_thickening_subset_open hOffC_open (by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv0⟩, rfl⟩; cases hv0
    exact ⟨Metric.self_subset_thickening hr_inj0 K_ret ⟨(u, 0), ⟨hu, mem_closedBall_self zero_le_one⟩, rfl⟩,
      fun hC => Set.disjoint_left.mp hCcap_disj_core hC ⟨_, ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, rfl⟩⟩)
  let c_min : ℝ := min 1 (min (r_c / 2) ((c_L / 2) * r_exit))
  have hcmin0 : 0 < c_min := lt_min zero_lt_one (lt_min (half_pos hrc0) (by positivity))
  have hcmin1 : c_min ≤ 1 := min_le_left _ _
  have hcmin_rc : c_min < r_c := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hrc0)
  have hcmin_exit : c_min ≤ (c_L / 2) * r_exit := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε_1, hε10, fun ε hε0 hε_le => ?_⟩
  let K_supp : Set Euc4 := euc2ProdToEuc4 '' (K_big ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKsupp_sub_Ugood : K_supp ⊆ U_good := by
    refine Set.Subset.trans ?_ hSupp_sub_Ugood
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩
  have hKsupp_sub_Vbig : K_supp ⊆ V_big := hKsupp_sub_Ugood.trans Set.inter_subset_left
  obtain ⟨Ψ, scale, hΨ_cont, hscale_cont, hΨ_out, hΨ_in, _, hΨ_all, hΨ_push⟩ :=
    s32c_radial_push_handle_chart hUF_open hVbig_open hr_inj_sub hF_cd hF_bij hr_inj
      hAin_cpt.isClosed hKbig_cpt hAin_sub_int_Kbig hcmin0 hcmin1 hε0 hKsupp_sub_Vbig
  have hΨ_cap_good : ∀ y ∈ C_cap, Ψ y ∉ K_avoid ∧ Ψ y ∉ F '' K_ret ∧ Ψ y ∈ U_shell := by
    intro y hyC
    have hy_notK := Set.disjoint_left.mp hSph_avoid (hCcap_sub_sph hyC)
    have hy_U := hSph_shell (hCcap_sub_sph hyC)
    by_cases hyS : y ∈ F '' K_supp
    · rcases hΨ_in y hyS with ⟨z', hz'S, hEq'⟩
      have hz'U := hKsupp_sub_Ugood hz'S
      refine ⟨by rw [← hEq']; exact hz'U.2.2, fun hRet => ?_, by rw [← hEq']; exact hz'U.2.1⟩
      rcases hyS with ⟨_, ⟨⟨u, v⟩, ⟨hu_big, hv_le⟩, rfl⟩, hy_eq⟩
      rcases hRet with ⟨_, ⟨⟨u', v'⟩, ⟨hu'_ret, hv'_le⟩, rfl⟩, hret_eq⟩
      have hv_norm := mem_closedBall_zero_iff.mp hv_le
      have hv'_norm := mem_closedBall_zero_iff.mp hv'_le
      obtain ⟨hsc1, _, hΨ_uv⟩ := hΨ_all u hu_big v hv_norm
      rw [← hy_eq, hΨ_uv] at hret_eq
      have hle_lim : scale u v * ‖v‖ ≤ 1 + 2 * ε := by
        by_cases hv_lt : ‖v‖ < 1 + 2 * ε
        · exact ((hΨ_all u hu_big v hv_norm).2.1 hv_lt).le
        · have hv_eq : ‖v‖ = 1 + 2 * ε := le_antisymm hv_norm (not_lt.mp hv_lt)
          have hseq : Tendsto (fun n : ℕ => scale u (((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v) *
              ‖((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v‖) atTop (𝓝 (scale u v * ‖v‖)) := by
            have hc1 : Tendsto (fun n : ℕ => (1 : ℝ) - (n + 2 : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            rw [sub_zero] at hc1
            have hv_t : Tendsto (fun n : ℕ => ((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v) atTop (𝓝 v) := by
              simpa [one_smul] using hc1.smul_const v
            exact ((hscale_cont.tendsto (u, v)).comp (tendsto_const_nhds.prodMk_nhds hv_t)).mul hv_t.norm
          refine le_of_tendsto hseq (Filter.Eventually.of_forall fun n => ?_)
          have hpos_f : 0 < (1 : ℝ) - (n + 2 : ℝ)⁻¹ := by
            have := inv_lt_one_of_one_lt₀ (show (1 : ℝ) < (n + 2 : ℝ) by exact_mod_cast (by omega : 1 < n + 2)); linarith
          have hlt_f : (1 : ℝ) - (n + 2 : ℝ)⁻¹ < 1 := by
            have := inv_pos.mpr (show (0 : ℝ) < (n + 2 : ℝ) by positivity); linarith
          have hvn_lt : ‖((1 : ℝ) - (n + 2 : ℝ)⁻¹) • v‖ < 1 + 2 * ε := by
            rw [norm_smul, Real.norm_of_nonneg hpos_f.le, hv_eq]; nlinarith
          exact ((hΨ_all u hu_big _ hvn_lt.le).2.1 hvn_lt).le
      have hz_sc_V : euc2ProdToEuc4 (u, scale u v • v) ∈ V_big :=
        hKsupp_sub_Vbig ⟨(u, scale u v • v), ⟨hu_big, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith)]; exact hle_lim⟩, rfl⟩
      have hEq_z := hr_inj (Metric.self_subset_thickening hr_inj0 K_ret ⟨(u', v'), ⟨hu'_ret, hv'_le⟩, rfl⟩)
        hz_sc_V hret_eq
      have hu_eq : u' = u := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq_z
      have hv_eq : v' = scale u v • v := by
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hEq_z
      have hu_ret : u ∈ A_ret := hu_eq ▸ hu'_ret
      have hv_le1 : ‖v‖ ≤ 1 := by
        have h1 : ‖scale u v • v‖ ≤ 1 := hv_eq ▸ hv'_norm
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1; nlinarith [norm_nonneg v]
      have hu_Ain : u ∈ A_in := by
        by_contra hnot
        exact Set.disjoint_left.mp hSph_miss_rim (hCcap_sub_sph hyC)
          ⟨_, ⟨(u, v), ⟨⟨hu_ret, hnot⟩, mem_closedBall_zero_iff.mpr hv_le1⟩, rfl⟩, hy_eq⟩
      have hv_ge : c_min ≤ ‖v‖ := by
        by_contra hlt; push Not at hlt
        exact (hrc_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu_ret, rfl⟩, rfl⟩,
          (s24c_euc2Prod_dist_le u v u 0).trans_lt (by rw [dist_self, zero_add, dist_zero_right]; linarith)⟩)).2
            (hy_eq.symm ▸ hyC)
      obtain ⟨_, hge_eps, _, _⟩ := hΨ_push u hu_Ain v hv_ge (hv_le1.trans (by linarith))
      have h1 : scale u v * ‖v‖ ≤ 1 := by
        have : ‖scale u v • v‖ ≤ 1 := hv_eq ▸ hv'_norm
        rwa [norm_smul, Real.norm_of_nonneg (by linarith)] at this
      linarith
    · rw [hΨ_out y hyS]
      refine ⟨hy_notK, fun ⟨_, ⟨⟨u, v⟩, ⟨hu_ret, hv_le⟩, rfl⟩, hEq⟩ => ?_, hy_U⟩
      by_cases hu_Ain : u ∈ A_in
      · exact hyS ⟨_, ⟨(u, v), ⟨Metric.self_subset_cthickening A_in hu_Ain,
          Metric.closedBall_subset_closedBall (by linarith) hv_le⟩, rfl⟩, hEq⟩
      · exact Set.disjoint_left.mp hSph_miss_rim (hCcap_sub_sph hyC)
          ⟨_, ⟨(u, v), ⟨⟨hu_ret, hu_Ain⟩, hv_le⟩, rfl⟩, hEq⟩
  let D_push : C(ClosedD2, M) := ⟨Ψ ∘ capMap, hΨ_cont.comp capMap.continuous⟩
  have hDpush_bdy : ∀ z : BoundaryS1, D_push (boundaryS1ToD2 z) =
      F (euc2ProdToEuc4 (a (r_exit • z.1),
        scale (a (r_exit • z.1)) (b (r_exit • z.1)) • b (r_exit • z.1))) := fun z => by
    have hpt : S.core (puncturedSphereCap u_hit hrexit0 (boundaryS1ToD2 z)) = β (r_exit • z.1) := by
      rw [hβ_core]; congr 1; apply Subtype.ext; exact puncturedSphereCap_boundary _ hrexit0 z
    change Ψ (S.core (puncturedSphereCap u_hit hrexit0 (boundaryS1ToD2 z))) = _
    rw [hpt, (hrexit_p z).2.2]
    exact (hΨ_push _ (interior_subset (hδx_sub (hrexit_p z).1)) _
      (hcmin_exit.trans (by simpa using hb_line_ge 0 z le_rfl zero_le_one))
      ((hrexit_p z).2.1.trans (by linarith))).2.2.2
  have hCol_good : ∀ (u v : Euc 2), u ∈ Metric.ball x_hit δ_x → 1 + ε ≤ ‖v‖ → ‖v‖ < 1 + 2 * ε →
      euc2ProdToEuc4 (u, v) ∈ UF ∧ F (euc2ProdToEuc4 (u, v)) ∉ K_avoid ∧
      F (euc2ProdToEuc4 (u, v)) ∉ F '' K_ret ∧ F (euc2ProdToEuc4 (u, v)) ∈ U_shell := fun u v hu hlo hhi => by
    have hzU := hKsupp_sub_Ugood ⟨(u, v), ⟨Metric.self_subset_cthickening A_in
      (interior_subset (hδx_sub hu)), mem_closedBall_zero_iff.mpr hhi.le⟩, rfl⟩
    refine ⟨hr_inj_sub hzU.1, hzU.2.2, fun ⟨_, ⟨⟨u', v'⟩, ⟨hu'_ret, hv'_le⟩, rfl⟩, hEq⟩ => ?_, hzU.2.1⟩
    have hz_eq := hr_inj (Metric.self_subset_thickening hr_inj0 K_ret ⟨(u', v'), ⟨hu'_ret, hv'_le⟩, rfl⟩)
      hzU.1 hEq
    have hv_eq : v' = v := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hz_eq
    linarith [hv_eq ▸ mem_closedBall_zero_iff.mp hv'_le]
  have hψ_ball_c : ContinuousOn ψ (Metric.ball (0 : Euc 2) r_p) :=
    ph.continuousOn_symm.comp
      (e.continuousOn.comp hβ_cd.continuous.continuousOn fun w hw =>
        (hrp (by simpa [Metric.mem_ball] using hw)).2.2.1)
      fun w hw => (hrp (by simpa [Metric.mem_ball] using hw)).2.2.2.1
  have hrz_mem : ∀ z : BoundaryS1, r_exit • z.1 ∈ Metric.ball (0 : Euc 2) r_p := fun z => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrp0)
  have hrz_c : Continuous (fun z : BoundaryS1 => r_exit • z.1) := continuous_subtype_val.const_smul r_exit
  have ha_bdy_c : Continuous (fun z : BoundaryS1 => a (r_exit • z.1)) :=
    (euc4FstCLM.continuous.comp_continuousOn hψ_ball_c).comp_continuous hrz_c hrz_mem
  have hb_bdy_c : Continuous (fun z : BoundaryS1 => b (r_exit • z.1)) :=
    (euc4SndCLM.continuous.comp_continuousOn hψ_ball_c).comp_continuous hrz_c hrz_mem
  have hb_pos : ∀ z : BoundaryS1, 0 < ‖b (r_exit • z.1)‖ := fun z => by
    have h := hb_line_ge 0 z le_rfl zero_le_one
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h
    exact lt_of_lt_of_le (by positivity) h
  have hsc_bds : ∀ z : BoundaryS1,
      1 + ε ≤ scale (a (r_exit • z.1)) (b (r_exit • z.1)) * ‖b (r_exit • z.1)‖ ∧
      scale (a (r_exit • z.1)) (b (r_exit • z.1)) * ‖b (r_exit • z.1)‖ < 1 + 2 * ε := fun z => by
    have hp := hΨ_push _ (interior_subset (hδx_sub (hrexit_p z).1)) _
      (hcmin_exit.trans (by simpa using hb_line_ge 0 z le_rfl zero_le_one))
      ((hrexit_p z).2.1.trans (by linarith))
    exact ⟨hp.2.1, hp.2.2.1⟩
  let uH1 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • x_hit + (p.1 : ℝ) • a (r_exit • p.2.1)
  let rH1 : unitInterval × BoundaryS1 → ℝ := fun p =>
    (1 - (p.1 : ℝ)) * (1 + ε) +
      (p.1 : ℝ) * (scale (a (r_exit • p.2.1)) (b (r_exit • p.2.1)) * ‖b (r_exit • p.2.1)‖)
  let vH1 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (rH1 p / ‖b (r_exit • p.2.1)‖) • b (r_exit • p.2.1)
  have hH1_good : ∀ p : unitInterval × BoundaryS1,
      uH1 p ∈ Metric.ball x_hit δ_x ∧ 1 + ε ≤ ‖vH1 p‖ ∧ ‖vH1 p‖ < 1 + 2 * ε := fun p => by
    have hu_b : uH1 p ∈ Metric.ball x_hit δ_x := by
      rw [Metric.mem_ball, dist_eq_norm,
        show uH1 p - x_hit = (p.1 : ℝ) • (a (r_exit • p.2.1) - x_hit) by dsimp only [uH1]; module,
        norm_smul, Real.norm_of_nonneg p.1.2.1]
      have hd : ‖a (r_exit • p.2.1) - x_hit‖ < δ_x := by
        simpa [Metric.mem_ball, dist_eq_norm] using (hrexit_p p.2).1
      nlinarith [p.1.2.2, norm_nonneg (a (r_exit • p.2.1) - x_hit)]
    have hr_lo : 1 + ε ≤ rH1 p := by dsimp only [rH1]; nlinarith [p.1.2.1, p.1.2.2, (hsc_bds p.2).1]
    have hr_hi : rH1 p < 1 + 2 * ε := by
      dsimp only [rH1]
      by_cases hp0 : (p.1 : ℝ) = 0
      · rw [hp0]; linarith
      · nlinarith [lt_of_le_of_ne p.1.2.1 (Ne.symm hp0), p.1.2.2, (hsc_bds p.2).2]
    have hvn : ‖vH1 p‖ = rH1 p := by
      dsimp only [vH1]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (hb_pos p.2).le),
        div_mul_cancel₀ _ (hb_pos p.2).ne']
    exact ⟨hu_b, by rw [hvn]; exact hr_lo, by rw [hvn]; exact hr_hi⟩
  let H1 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (uH1 p, vH1 p)),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
           ((continuous_subtype_val.comp continuous_fst).smul (ha_bdy_c.comp continuous_snd))).prodMk
          (((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
              ((continuous_subtype_val.comp continuous_fst).mul
                ((hscale_cont.comp ((ha_bdy_c.comp continuous_snd).prodMk (hb_bdy_c.comp continuous_snd))).mul
                  (hb_bdy_c.comp continuous_snd).norm))).div
            (hb_bdy_c.comp continuous_snd).norm fun p => (hb_pos p.2).ne').smul
            (hb_bdy_c.comp continuous_snd))))
       fun p => (hCol_good _ _ (hH1_good p).1 (hH1_good p).2.1 (hH1_good p).2.2).1⟩
  let wH2 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (p.1 : ℝ) • b (r_exit • p.2.1) + (1 - (p.1 : ℝ)) • L (r_exit • p.2.1)
  have hwH2_pos : ∀ p : unitInterval × BoundaryS1, 0 < ‖wH2 p‖ := fun p => by
    have h := hb_line_ge (1 - (p.1 : ℝ)) p.2 (by linarith [p.1.2.2]) (by linarith [p.1.2.1])
    rw [show (1 - (1 - (p.1 : ℝ))) • b (r_exit • p.2.1) + (1 - (p.1 : ℝ)) • L (r_exit • p.2.1) =
      wH2 p by dsimp only [wH2]; module] at h
    exact lt_of_lt_of_le (by positivity) h
  let vH2 : unitInterval × BoundaryS1 → Euc 2 := fun p => ((1 + ε) / ‖wH2 p‖) • wH2 p
  have hvH2_norm : ∀ p : unitInterval × BoundaryS1, ‖vH2 p‖ = 1 + ε := fun p => by
    dsimp only [vH2]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (hwH2_pos p).le),
      div_mul_cancel₀ _ (hwH2_pos p).ne']
  have hwH2_c : Continuous wH2 :=
    ((continuous_subtype_val.comp continuous_fst).smul (hb_bdy_c.comp continuous_snd)).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (L.continuous.comp (hrz_c.comp continuous_snd)))
  let H2 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (x_hit, vH2 p)),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
         ((continuous_const.div hwH2_c.norm fun p => (hwH2_pos p).ne').smul hwH2_c)))
       fun p => (hCol_good _ _ (Metric.mem_ball_self hδx0) (by rw [hvH2_norm])
         (by rw [hvH2_norm]; linarith)).1⟩
  obtain ⟨sgn, H_gl, hHgl0, hHgl1⟩ := r2b_gl2_circle_homotopy L hL_bij
  let H3 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (x_hit, (1 + ε) • (H_gl p : Euc 2))),
     hF_cd.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
         ((continuous_subtype_val.comp H_gl.continuous).const_smul (1 + ε))))
       fun p => (hCol_good _ _ (Metric.mem_ball_self hδx0)
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)).1⟩
  obtain ⟨H32, hH32_0, hH32_1, hH32_sub⟩ := r2b_homotopy_trans H3 H2 fun z => by
    change F (euc2ProdToEuc4 (x_hit, (1 + ε) • (H_gl (1, z) : Euc 2))) = F (euc2ProdToEuc4 (x_hit, vH2 (0, z)))
    congr 2; rw [hHgl1 z]; dsimp only [vH2, wH2]
    simp only [Set.Icc.coe_zero, zero_smul, sub_zero, one_smul, zero_add, map_smul,
      norm_smul, Real.norm_of_nonneg hrexit0.le]
    rw [smul_smul, smul_smul]
    congr 1; field_simp [hrexit0.ne', (norm_pos_iff.mpr fun h0 : L z.1 = 0 => by
      have := hcL_ge z; rw [h0, norm_zero] at this; linarith).ne']
  obtain ⟨Htot, hHtot_0, hHtot_1, hHtot_sub⟩ := r2b_homotopy_trans H32 H1 fun z =>
    (hH32_1 z).trans (by
      change F (euc2ProdToEuc4 (x_hit, vH2 (1, z))) = F (euc2ProdToEuc4 (uH1 (0, z), vH1 (0, z)))
      congr 2; apply Prod.ext <;> simp [uH1, vH2, wH2, vH1, rH1])
  let γ_tgt : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (x_hit, (1 + ε) • (if sgn then z else r2bReflS1 z).1)),
     (H3.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => by
       change F (euc2ProdToEuc4 (x_hit, (1 + ε) • (H_gl (0, z) : Euc 2))) = _; rw [hHgl0 z]⟩
  obtain ⟨D_raw, hDraw_bdy, hDraw_sub⟩ :=
    SwarmV5.swarm_glue_disc_and_boundary_homotopy D_push γ_tgt Htot
      (fun z => (hHtot_0 z).trans (by
        rw [hH32_0 z]
        change F (euc2ProdToEuc4 (x_hit, (1 + ε) • (H_gl (0, z) : Euc 2))) = _
        rw [hHgl0 z]; rfl))
      (fun z => (hHtot_1 z).trans (by
        rw [hDpush_bdy z]
        change F (euc2ProdToEuc4 (uH1 (1, z), vH1 (1, z))) = _
        congr 2; apply Prod.ext <;> simp [uH1, vH1, rH1, mul_div_cancel_right₀ _ (hb_pos z).ne']))
  have hHtot_good : ∀ y ∈ Set.range Htot, y ∉ K_avoid ∧ y ∉ F '' K_ret ∧ y ∈ U_shell := by
    intro y hy; rcases hHtot_sub hy with h32 | ⟨p, rfl⟩
    · rcases hH32_sub h32 with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have hg := hCol_good x_hit ((1 + ε) • (H_gl p : Euc 2)) (Metric.mem_ball_self hδx0)
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one])
          (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
        exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
      · have hg := hCol_good x_hit (vH2 p) (Metric.mem_ball_self hδx0)
          (by rw [hvH2_norm]) (by rw [hvH2_norm]; linarith)
        exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
    · have hg := hCol_good (uH1 p) (vH1 p) (hH1_good p).1 (hH1_good p).2.1 (hH1_good p).2.2
      exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2⟩
  have hDraw_good : Disjoint (Set.range D_raw) (K_avoid ∪ F '' K_ret) ∧ Set.range D_raw ⊆ U_shell := by
    constructor
    · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hKR
      rcases hDraw_sub w with ⟨w', hw'⟩ | hH
      · have hg := hΨ_cap_good (capMap w') ⟨w', rfl⟩; rw [← hw'] at hKR; exact hKR.elim hg.1 hg.2.1
      · have hg := hHtot_good _ hH; exact hKR.elim hg.1 hg.2.1
    · rintro _ ⟨w, rfl⟩
      rcases hDraw_sub w with ⟨w', hw'⟩ | hH
      · rw [← hw']; exact (hΨ_cap_good (capMap w') ⟨w', rfl⟩).2.2
      · exact (hHtot_good _ hH).2.2
  cases sgn
  · let reflC : C(ClosedD2, ClosedD2) := ⟨r2bReflD2, r2bReflD2_continuous⟩
    refine ⟨D_raw.comp reflC, fun z => ?_,
      hDraw_good.1.mono_left (by rintro _ ⟨w, rfl⟩; exact ⟨reflC w, rfl⟩),
      (show Set.range (D_raw.comp reflC) ⊆ Set.range D_raw by rintro _ ⟨w, rfl⟩; exact ⟨reflC w, rfl⟩).trans
        hDraw_good.2⟩
    change D_raw (r2bReflD2 (boundaryS1ToD2 z)) = _
    rw [r2bReflD2_boundary z, hDraw_bdy (r2bReflS1 z)]; simp [γ_tgt]
  · refine ⟨D_raw, fun z => by simpa [γ_tgt] using hDraw_bdy z, hDraw_good.1, hDraw_good.2⟩

end GenericLocalFillAndHitCap

#print axioms s24c_clear_localFill_ball_one
#print axioms s24c_clear_localFill_puncture
#print axioms s24c_chart_hit_meridian_cap_trim

end Poincare4DModern.Core
