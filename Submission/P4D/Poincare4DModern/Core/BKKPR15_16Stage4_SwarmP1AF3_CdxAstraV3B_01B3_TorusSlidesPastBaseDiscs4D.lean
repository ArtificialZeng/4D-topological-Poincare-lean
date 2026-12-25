import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01A_LocalBaseSlides4D

set_option maxSynthPendingDepth 3

noncomputable section

/-!
# Meridian transport from a puncture seam or a clear torus along clear base paths

The selected seam has an open neighborhood of good base coordinates. Shrinking
the seam strip into that neighborhood permits the open-base path to continue the
meridian to the specified anchor.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff InnerProductSpace Classical

open private bdyV2_punctureCenter_norm_le bdyV2_punctureCenter_dist_ge bdyV2_euc2Prod_normal_dist bdyV2_torusThickMap_normal_dist_le bdyV2StageAret bdyV2StageAret_props bdyV2_stage_basePt_not_torus from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_05C_Stage2FullCaps4D
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

theorem cdxAstraV3B_seamBaseSlide_of_clear_paths
    [SecondCountableTopology M]
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (e_rad : BoundaryS1)
    {u_anc : Euc 2}
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    {Good : Set (Euc 2)} (hGood : IsOpen Good)
    (hBody : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus, u ∈ Good → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_avoid)
    (hPath : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus, u ∈ Good →
      ∃ α : C(unitInterval, Euc 2), α 0 = u ∧ α 1 = u_anc ∧
        ∀ t, α t ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧ α t ∈ Good)
    (hSgood : punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1 ∈ Good)
    (hSeam : ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4
      (punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1, v.1)) ∉ K_avoid) :
    let u_s : Euc 2 := punctureCenter st.toThickened.genus j₂ + punctureRadius st.toThickened.genus • e_rad.1
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.baseMap (euc2ProdToEuc4 (u_s, (1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u_anc, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  intro u_s
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  have her : ‖e_rad.1‖ = 1 := norm_eq_one_of_boundaryS1 e_rad
  -- Geometry along the radial segment `u_t = c j₂ + (ρ + t) • e_rad` for `0 ≤ t ≤ ρ`:
  have hSeg_geom : ∀ t : ℝ, 0 ≤ t → t ≤ ρ →
      let u_t := c j₂ + (ρ + t) • e_rad.1
      ‖u_t‖ < 1 ∧ ‖u_t - c j₂‖ = ρ + t ∧ ∀ j₃ : Fin g, j₃ ≠ j₂ → ρ < ‖u_t - c j₃‖ := fun t ht0 htle => by
    have hnorm : ‖c j₂ + (ρ + t) • e_rad.1‖ < 1 := by
      calc ‖c j₂ + (ρ + t) • e_rad.1‖ ≤ ‖c j₂‖ + ‖(ρ + t) • e_rad.1‖ := norm_add_le _ _
        _ = ‖c j₂‖ + (ρ + t) := by rw [norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one]
        _ ≤ (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * ρ := by linarith [bdyV2_punctureCenter_norm_le st.genus_pos j₂]
        _ = 1 / 8 := by
            have hgp := st.genus_pos; have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
            change (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * (1 / (16 * (g : ℝ))) = 1 / 8
            field_simp [hg'.ne']; ring
        _ < 1 := by norm_num
    have hd_self : ‖(c j₂ + (ρ + t) • e_rad.1) - c j₂‖ = ρ + t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one]
    refine ⟨hnorm, hd_self, fun j₃ hne => ?_⟩
    have hgap := bdyV2_punctureCenter_dist_ge st.genus_pos hne.symm
    have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + t) • e_rad.1))
    rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + t) • e_rad.1 = (c j₂ + (ρ + t) • e_rad.1) - c j₃ by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), her, mul_one] at htri
    linarith
  obtain ⟨rad, hrad, hrad_sub⟩ := Metric.isOpen_iff.mp hGood u_s hSgood
  let depth := min ρ (rad / 2)
  have hdepth : 0 < depth := lt_min hρ0 (half_pos hrad)
  have hraysafe (t : ℝ) (ht : 0 ≤ t) (hlt : t ≤ depth) : u_s + t • e_rad.1 ∈ Good := by
    apply hrad_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht, her, mul_one]
    linarith [hlt.trans (min_le_right ρ (rad / 2))]
  -- 1. Seam radial strip avoiding `st.torusMap j₂ '' modelPuncturedTorus4D`:
  obtain ⟨t₀, ε_str, ht0_pos, ht0_depth, hεstr0, hStrip⟩ :=
    bdyV2_seam_radial_strip_avoids_torus st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
      st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
      st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
      (st.torus_subset_dom j₂) (st.injOn_torus j₂) hρ0 her (seamParam := st.seamParam j₂)
      (fun α v => by
        let pat : attachingRegion := ⟨(boundaryS1ToD2 α, v), α.2⟩
        have hpb : punctureSeamMap g st.genus_pos j₂ pat ∈ puncturedDiscBase g st.genus_pos :=
          punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ (by
            change ‖(c j₂ + ρ • α.1) - c j₂‖ = ρ
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le,
              norm_eq_one_of_boundaryS1, mul_one])
        exact ⟨st.base_subset_dom ⟨_, hpb, rfl⟩, st.seam_glue j₂ pat⟩)
      hdepth
      (fun t ht0 htle v => by
        obtain ⟨hn, hds, hfo⟩ := hSeg_geom t ht0.le (htle.trans (min_le_left _ _))
        let p : StandardHandle := (⟨c j₂ + (ρ + t) • e_rad.1, mem_closedBall_zero_iff.mpr hn.le⟩, v)
        have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
          by_cases h : j₃ = j₂
          · subst h; change ρ ≤ ‖(c j₃ + (ρ + t) • e_rad.1) - c j₃‖; linarith [hds]
          · exact (hfo j₃ h).le
        exact ⟨st.base_subset_dom ⟨p, hpb, rfl⟩,
          bdyV2_stage_basePt_not_torus st hpb j₂ (by change ρ < _; linarith [hds])⟩)
  have ht0_le : t₀ ≤ ρ := ht0_depth.trans (min_le_left _ _)
  -- 2. Compact strip avoids `K_avoid ∪ ⋃ j₃ ≠ j₂, torusMap j₃`, stays in `U_shell`, injective on `baseMap`:
  have hPB_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g st.genus_pos) :=
    (isCompact_puncturedDiscBase _ _).image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_inj, hrinj0, _, hrinj⟩ := r2b_injOn_open_nhds_of_compact
    st.isOpen_baseOpenDom hPB_cpt st.base_subset_dom
    st.contMDiffOn_baseMap st.bij_fderiv_baseMap st.injOn_base
  let K_othTor : Set M := ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKoth_cl : IsClosed K_othTor := isClosed_iUnion_of_finite fun j₃ =>
    isClosed_iUnion_of_finite fun _ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
  let U_E : Set Euc4 := st.baseOpenDom ∩ st.baseMap ⁻¹' (U_shell ∩ K_avoidᶜ ∩ K_othTorᶜ)
  have hUE_open : IsOpen U_E := st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage
    st.isOpen_baseOpenDom ((hU_open.inter hK_cl.isOpen_compl).inter hKoth_cl.isOpen_compl)
  let φ : Set.Icc (0 : ℝ) t₀ × ClosedD2 → Euc4 := fun q => euc2ProdToEuc4 (u_s + q.1.1 • e_rad.1, q.2.1)
  have hφ_c : Continuous φ := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hpt_eq : ∀ t : ℝ, u_s + t • e_rad.1 = c j₂ + (ρ + t) • e_rad.1 := fun t => by
    show (c j₂ + ρ • e_rad.1) + t • e_rad.1 = c j₂ + (ρ + t) • e_rad.1
    rw [add_smul, add_assoc]
  have hSub : φ '' Set.univ ⊆ U_E := by
    rintro _ ⟨⟨⟨t, ht0, htle⟩, v⟩, _, rfl⟩
    obtain ⟨hn, hds, hfo⟩ := hSeg_geom t ht0 (htle.trans ht0_le)
    let p : StandardHandle := (⟨u_s + t • e_rad.1, mem_closedBall_zero_iff.mpr (by rw [hpt_eq]; exact hn.le)⟩, v)
    have hpb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
      change ρ ≤ ‖(u_s + t • e_rad.1) - c j₃‖; rw [hpt_eq]
      by_cases h : j₃ = j₂
      · subst h; linarith [hds]
      · exact (hfo j₃ h).le
    have hth : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hpb, rfl⟩, rfl⟩
    refine ⟨st.base_subset_dom ⟨p, hpb, rfl⟩, ⟨⟨hSt_shell hth,
      ?_⟩, ?_⟩⟩
    · rcases eq_or_lt_of_le ht0 with he | htpos
      · subst t; change st.baseMap (euc2ProdToEuc4 (u_s + (0 : ℝ) • e_rad.1,v.1)) ∉ _
        simpa only [zero_smul, add_zero] using hSeam v
      · refine hBody _ ⟨?_, ?_⟩ (hraysafe _ ht0 (htle.trans ht0_depth)) v
        · rw [hpt_eq]; exact hn
        · intro k; rw [hpt_eq]; by_cases h : k = j₂
          · subst k; linarith [hds]
          · exact hfo _ h
    · intro hm; rcases Set.mem_iUnion.mp hm with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
      exact bdyV2_stage_basePt_not_torus st hpb j₃
        (by change ρ < ‖(u_s + t • e_rad.1) - c j₃‖; rw [hpt_eq]; exact hfo j₃ hne) hmt
  have : CompactSpace (Set.Icc (0 : ℝ) t₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨r_u, hru0, hru_sub⟩ := (isCompact_univ.image hφ_c).exists_thickening_subset_open hUE_open hSub
  -- 3. Open-base slide from `u_out = u_s + t₀ • e_rad` to `u_anc`:
  obtain ⟨hn_out, hds_out, hfo_out⟩ := hSeg_geom t₀ ht0_pos.le ht0_le
  have hopenOut : u_s + t₀ • e_rad.1 ∈ cdxAstraV3BOpenBase g := by
    refine ⟨by rw [hpt_eq]; exact hn_out, ?_⟩
    intro j₃; rw [hpt_eq]; by_cases h : j₃ = j₂
    · subst j₃; linarith
    · exact hfo_out _ h
  obtain ⟨α, hα0, hα1, hα⟩ := hPath _ hopenOut (hraysafe _ ht0_pos.le ht0_depth)
  obtain ⟨r_b, hrb0, hBase⟩ := cdxAstraV3B_baseSlide_of_clearRims st α hα0 hα1
    (fun t => (hα t).1) hK_cl hU_open hSt_shell
    (fun t z => hBody _ (hα t).1 (hα t).2 (boundaryS1ToD2 z))
  refine ⟨min (min ε_str (r_u / 2)) (min (r_inj / 2) r_b),
    lt_min (lt_min hεstr0 (half_pos hru0)) (lt_min (half_pos hrinj0) hrb0), fun r hr0 hrle => ?_⟩
  have hr_str : r ≤ ε_str := hrle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_u : r ≤ r_u / 2 := hrle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_inj : r ≤ r_inj / 2 := hrle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_b : r ≤ r_b := hrle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_UE : ∀ (s : unitInterval) (z : BoundaryS1),
      euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, (1 + r) • z.1) ∈ U_E := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr
      ⟨φ (⟨(s : ℝ) * t₀, mul_nonneg s.2.1 ht0_pos.le, mul_le_of_le_one_left ht0_pos.le s.2.2⟩,
        boundaryS1ToD2 z), ⟨_, trivial, rfl⟩, by
        change dist (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, (1 + r) • z.1))
          (euc2ProdToEuc4 (u_s + ((s : ℝ) * t₀) • e_rad.1, z.1)) < r_u
        rw [bdyV2_euc2Prod_normal_dist _ z hr0]; linarith⟩)
  let H_rad : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.baseMap (euc2ProdToEuc4 (u_s + ((q.1 : ℝ) * t₀) • e_rad.1, (1 + r) • q.2.1)),
     st.contMDiffOn_baseMap.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul continuous_const).smul
           continuous_const)).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UE q.1 q.2).1⟩
  obtain ⟨H_b, hHb0, hHb1, hHb_av, hHb_sh⟩ := hBase r hr0 hr_b
  have hgl : ∀ z : BoundaryS1, H_rad (1, z) = H_b (0, z) := fun z => by
    rw [hHb0 z]; change st.baseMap (euc2ProdToEuc4 (u_s + (((1 : unitInterval) : ℝ) * t₀) • e_rad.1, _)) = _
    simp
  let H := bdyV2ConcatHomotopy H_rad H_b hgl
  obtain ⟨hH0, hH1, hH_mem⟩ := bdyV2ConcatHomotopy_props H_rad H_b hgl
  refine ⟨H, fun z => by rw [hH0 z]; change st.baseMap (euc2ProdToEuc4 (u_s + (((0 : unitInterval) : ℝ) * t₀) • e_rad.1, _)) = _; simp, fun z => (hH1 z).trans (hHb1 z), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
    rcases hH_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hm
      rcases hm with hK | hTh
      · exact (hmem_UE τ z).2.1.2 hK
      · rw [st.thickening_eq] at hTh
        rcases hTh with ⟨_, ⟨q, hq_pb, rfl⟩, hqe⟩ | htor
        · have ht0' : 0 ≤ (τ : ℝ) * t₀ := mul_nonneg τ.2.1 ht0_pos.le
          have htle' : (τ : ℝ) * t₀ ≤ t₀ := mul_le_of_le_one_left ht0_pos.le τ.2.2
          obtain ⟨hn', hds', hfo'⟩ := hSeg_geom ((τ : ℝ) * t₀) ht0' (htle'.trans ht0_le)
          let p₀ : StandardHandle :=
            (⟨u_s + ((τ : ℝ) * t₀) • e_rad.1, mem_closedBall_zero_iff.mpr (by rw [hpt_eq]; exact hn'.le)⟩,
             boundaryS1ToD2 z)
          have hp₀_pb : p₀ ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
            change ρ ≤ ‖(u_s + ((τ : ℝ) * t₀) • e_rad.1) - c j₃‖; rw [hpt_eq]
            by_cases h : j₃ = j₂
            · subst h; linarith [hds']
            · exact (hfo' j₃ h).le
          have hEq := hrinj
            (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀, ⟨p₀, hp₀_pb, rfl⟩, by
              change dist (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, (1 + r) • z.1))
                (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, z.1)) < r_inj
              rw [bdyV2_euc2Prod_normal_dist _ z hr0]; linarith⟩)
            (Metric.self_subset_thickening hrinj0 _ ⟨q, hq_pb, rfl⟩) hqe.symm
          have h2 := congrArg (fun w => ‖(euc4ToEuc2Prod w).2‖) hEq
          simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h2
          linarith [mem_closedBall_zero_iff.mp q.2.2]
        · rcases Set.mem_iUnion.mp htor with ⟨j₃, hj₃⟩
          by_cases h : j₃ = j₂
          · rw [h] at hj₃
            change st.baseMap (euc2ProdToEuc4 (u_s + ((τ : ℝ) * t₀) • e_rad.1, (1 + r) • z.1)) ∈ _ at hj₃
            exact (hStrip ((τ : ℝ) * t₀) (mul_nonneg τ.2.1 ht0_pos.le)
              (mul_le_of_le_one_left ht0_pos.le τ.2.2) r hr0 hr_str z).2 hj₃
          · exact (hmem_UE τ z).2.2 (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩)
    · dsimp only at hτ; rw [← hτ] at hm; exact Set.disjoint_left.mp hHb_av ⟨(τ, z), rfl⟩ hm
  · rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hH_mem s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ]; exact (hmem_UE τ z).2.1.1
    · dsimp only at hτ; rw [← hτ]; exact hHb_sh ⟨(τ, z), rfl⟩

/-- **Generic Torus-to-Base Slide** on any `SmoothModelSurfaceStage4D` from ANY point
`(θ₀, φ₀) ∈ torusPunctured2D` on `st.torusMap j₂` to an open-base anchor `u_anc`,
avoiding `K_avoid ∪ st.toThickened.thickening` inside `U_shell` for all small `0 < r ≤ r₀`. -/
theorem cdxAstraV3B_torusSlide_of_clear_paths
    [SecondCountableTopology M]
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {u_anc : Euc 2}
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hSt_shell : st.toThickened.thickening ⊆ U_shell)
    {Good : Set (Euc 2)} (hGood : IsOpen Good)
    (hBody : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus, u ∈ Good → ∀ v : ClosedD2,
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_avoid)
    (hPath : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus, u ∈ Good →
      ∃ α : C(unitInterval, Euc 2), α 0 = u ∧ α 1 = u_anc ∧
        ∀ t, α t ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧ α t ∈ Good)
    (hSgood : ∀ e : BoundaryS1, punctureCenter st.toThickened.genus j₂ +
      punctureRadius st.toThickened.genus • e.1 ∈ Good)
    (hTor_clear : Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_avoid) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r) • z.1))) ∧
          (∀ z : BoundaryS1, H (1, z) = st.baseMap (euc2ProdToEuc4 (u_anc, (1 + r) • z.1))) ∧
          Disjoint (Set.range H) (K_avoid ∪ st.toThickened.thickening) ∧
          Set.range H ⊆ U_shell := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  let e_rad : BoundaryS1 := (st.seamParam j₂).symm ⟨γ 1, hγ1⟩
  have hse_eq : (st.seamParam j₂ e_rad).1 = γ 1 := congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply _)
  let u_s : Euc 2 := c j₂ + ρ • e_rad.1
  obtain ⟨hAret_cpt, hAret_eq⟩ := bdyV2StageAret_props g st.genus_pos
  have hF_dom : euc2ProdToEuc4 '' (bdyV2StageAret g ×ˢ ClosedD2) ⊆ st.baseOpenDom :=
    hAret_eq ▸ st.base_subset_dom
  have hF_inj : Set.InjOn st.baseMap (euc2ProdToEuc4 '' (bdyV2StageAret g ×ˢ ClosedD2)) :=
    hAret_eq ▸ st.injOn_base
  have hseam_in_A : ∀ z : BoundaryS1, c j₂ + ρ • z.1 ∈ bdyV2StageAret g := fun z => by
    have hd : ‖(c j₂ + ρ • z.1) - c j₂‖ = ρ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one]
    refine ⟨(punctureBall_norm_lt_quarter st.genus_pos j₂ hd.le).le.trans (by norm_num), fun j₃ => ?_⟩
    by_cases h : j₃ = j₂
    · subst h; exact hd.ge
    · have hgap := bdyV2_punctureCenter_dist_ge st.genus_pos (Ne.symm h)
      have htri := norm_sub_norm_le (c j₂ - c j₃) (-(ρ • z.1))
      rw [sub_neg_eq_add, show (c j₂ - c j₃) + ρ • z.1 = (c j₂ + ρ • z.1) - c j₃ by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_one_of_boundaryS1, mul_one] at htri
      linarith
  have hseam_glue_v : ∀ (z : BoundaryS1) (v : Euc 2), ‖v‖ ≤ 1 →
      st.baseMap (euc2ProdToEuc4 (c j₂ + ρ • z.1, v)) =
        st.torusMap j₂ (torusThickMap (st.seamParam j₂ z).1.1.1 (st.seamParam j₂ z).1.2.1 v) :=
    fun z v hv => st.seam_glue j₂ ⟨(boundaryS1ToD2 z, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z.2⟩
  -- 1. Torus normal shell avoids entire base thickening:
  obtain ⟨ε_nb, hεnb0, hNB⟩ := s32c_torus_normal_shell_avoids_base
    st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
    st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
    st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
    hAret_cpt hF_dom hF_inj (st.torus_subset_dom j₂) (st.injOn_torus j₂) (st.seamParam j₂)
    hρ0 (fun _ hu => hu.2 j₂) hseam_in_A hseam_glue_v
    (by
      rw [hAret_eq, st.base_inter_torus j₂]
      rintro _ ⟨_, ⟨p, hps, rfl⟩, rfl⟩
      have hpb := punctureSeam_subset_puncturedDiscBase st.genus_pos j₂ hps
      exact ⟨euc2ProdToEuc4 (p.1.1, p.2.1),
        ⟨(p.1.1, p.2.1), ⟨⟨⟨mem_closedBall_zero_iff.mp p.1.2, hpb⟩, hps⟩, p.2.2⟩, rfl⟩, rfl⟩)
    (fun z => ⟨ρ, hρ0, fun t ht0 htle => by
      have hz1 : ‖z.1‖ = 1 := norm_eq_one_of_boundaryS1 z
      refine ⟨?_, fun j₃ => ?_⟩
      · calc ‖c j₂ + (ρ + t) • z.1‖ ≤ ‖c j₂‖ + ‖(ρ + t) • z.1‖ := norm_add_le _ _
          _ = ‖c j₂‖ + (ρ + t) := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]
          _ ≤ (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * ρ := by linarith [bdyV2_punctureCenter_norm_le st.genus_pos j₂]
          _ = 1 / 8 := by
              have hgp := st.genus_pos; have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
              change (1 / 8 - 1 / (8 * (g : ℝ))) + 2 * (1 / (16 * (g : ℝ))) = 1 / 8
              field_simp [hg'.ne']; ring
          _ ≤ 1 := by norm_num
      · by_cases h : j₃ = j₂
        · subst h; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one]; linarith
        · have hgap := bdyV2_punctureCenter_dist_ge st.genus_pos (Ne.symm h)
          have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + t) • z.1))
          rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + t) • z.1 = (c j₂ + (ρ + t) • z.1) - c j₃ by abel,
            norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), hz1, mul_one] at htri
          linarith⟩)
  -- 2. Injective collar + open avoidance for `st.torusMap j₂` against `K_avoid ∪ K_othTor`:
  obtain ⟨r_G, hrG0, _, hrG_inj⟩ := r2b_injOn_open_nhds_of_compact
    (st.isOpen_torusOpenDom j₂) s32c_isCompact_modelPuncturedTorus4D (st.torus_subset_dom j₂)
    (st.contMDiffOn_torusMap j₂) (st.bij_fderiv_torusMap j₂) (st.injOn_torus j₂)
  let K_othTor : Set M := ⋃ (j₃ : Fin g) (_ : j₃ ≠ j₂), st.torusMap j₃ '' modelPuncturedTorus4D
  have hKoth_cl : IsClosed K_othTor := isClosed_iUnion_of_finite fun j₃ =>
    isClosed_iUnion_of_finite fun _ =>
      (s32c_isCompact_modelPuncturedTorus4D.image_of_continuousOn
        ((st.contMDiffOn_torusMap j₃).continuousOn.mono (st.torus_subset_dom j₃))).isClosed
  let U_G : Set Euc4 := st.torusOpenDom j₂ ∩ st.torusMap j₂ ⁻¹' (U_shell ∩ (K_avoid ∪ K_othTor)ᶜ)
  have hUG_open : IsOpen U_G := (st.contMDiffOn_torusMap j₂).continuousOn.isOpen_inter_preimage
    (st.isOpen_torusOpenDom j₂) (hU_open.inter (hK_cl.union hKoth_cl).isOpen_compl)
  have hMod_sub_UG : modelPuncturedTorus4D ⊆ U_G := fun z hz => by
    have hth : st.torusMap j₂ z ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩)
    refine ⟨st.torus_subset_dom j₂ hz, hSt_shell hth, fun hm => hm.elim
      (Set.disjoint_left.mp hTor_clear ⟨z, hz, rfl⟩) fun ho => ?_⟩
    rcases Set.mem_iUnion.mp ho with ⟨j₃, hj₃⟩; rcases Set.mem_iUnion.mp hj₃ with ⟨hne, hmt⟩
    exact Set.disjoint_left.mp (st.torus_pw_disjoint hne.symm) ⟨z, hz, rfl⟩ hmt
  obtain ⟨r_u, hru0, hru_sub⟩ := s32c_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    hUG_open hMod_sub_UG
  -- 3. Seam normal-fiber homotopy `H₂`:
  have hmatch : ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u_s, v.1)) =
      st.torusMap j₂ (torusThickMap (γ 1).1.1 (γ 1).2.1 v.1) := fun v => by
    rw [hseam_glue_v e_rad v.1 (mem_closedBall_zero_iff.mp v.2), hse_eq]
  obtain ⟨ε_nh, hεnh0, hNH⟩ := bdyV2_seam_normal_homotopy_clear
    st.isOpen_baseOpenDom (st.isOpen_torusOpenDom j₂)
    st.contMDiffOn_baseMap (st.contMDiffOn_torusMap j₂)
    st.bij_fderiv_baseMap (st.bij_fderiv_torusMap j₂)
    hAret_cpt hF_dom hF_inj (st.torus_subset_dom j₂) (st.injOn_torus j₂)
    hγ1 (hseam_in_A e_rad) hmatch (hK_cl.union hKoth_cl) hU_open
    (fun w => by
      change st.baseMap (euc2ProdToEuc4 (u_s, (boundaryS1ToD2 w).1)) ∉ _ ∧
        st.baseMap (euc2ProdToEuc4 (u_s, (boundaryS1ToD2 w).1)) ∈ _
      rw [hmatch (boundaryS1ToD2 w)]
      have hm := hMod_sub_UG ⟨(γ 1, boundaryS1ToD2 w), ⟨hγ_mem 1, trivial⟩, rfl⟩
      exact ⟨hm.2.2, hm.2.1⟩)
  -- 4. Base-side seam slide `H₃₄`:
  obtain ⟨ε_sb, hεsb0, hSB⟩ := cdxAstraV3B_seamBaseSlide_of_clear_paths st j₂ e_rad
    hK_cl hU_open hSt_shell hGood hBody hPath (hSgood e_rad)
    (fun v => by
      change st.baseMap (euc2ProdToEuc4 (u_s,v.1)) ∉ _
      rw [hmatch]
      exact Set.disjoint_left.mp hTor_clear ⟨_, ⟨(γ 1,v), ⟨hγ_mem 1,trivial⟩,rfl⟩,rfl⟩)
  refine ⟨min (1 : ℝ) (min (min ε_nb (min r_G r_u)) (min ε_nh ε_sb)),
    lt_min zero_lt_one (lt_min (lt_min hεnb0 (lt_min hrG0 hru0)) (lt_min hεnh0 hεsb0)), fun r hr0 hrle => ?_⟩
  have hr_one : r ≤ 1 := hrle.trans (min_le_left _ _)
  have hrle' := hrle.trans (min_le_right _ _)
  have hr_nb : r ≤ ε_nb := hrle'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_G : r ≤ r_G := hrle'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_u : r ≤ r_u := hrle'.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_nh : r ≤ ε_nh := hrle'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_sb : r ≤ ε_sb := hrle'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem_UG : ∀ (s : unitInterval) (z : BoundaryS1),
      torusThickMap (γ s).1.1 (γ s).2.1 ((1 + r) • z.1) ∈ U_G := fun s z =>
    hru_sub (Metric.mem_thickening_iff.mpr
      ⟨torusThickMap (γ s).1.1 (γ s).2.1 z.1, ⟨(γ s, boundaryS1ToD2 z), ⟨hγ_mem s, trivial⟩, rfl⟩,
       lt_of_le_of_lt (bdyV2_torusThickMap_normal_dist_le (γ s).1 (γ s).2 z hr0) (by linarith)⟩)
  let H₁ : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => st.torusMap j₂ (torusThickMap (γ q.1).1.1 (γ q.1).2.1 ((1 + r) • q.2.1)),
     (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst))))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + r))))
       fun q => (hmem_UG q.1 q.2).1⟩
  obtain ⟨H₂, hH20, hH21, hH2_av, hH2_sh⟩ := hNH r hr0 hr_nh
  obtain ⟨H₃, hH30, hH31, hH3_av, hH3_sh⟩ := hSB r hr0 hr_sb
  let H₁₂ := bdyV2ConcatHomotopy H₁ H₂ (fun z => (hH20 z).symm)
  obtain ⟨h12_0, h12_1, h12_m⟩ := bdyV2ConcatHomotopy_props H₁ H₂ (fun z => (hH20 z).symm)
  let H := bdyV2ConcatHomotopy H₁₂ H₃ (fun z => (h12_1 z).trans ((hH21 z).trans (hH30 z).symm))
  obtain ⟨hH0, hH1, hH_m⟩ := bdyV2ConcatHomotopy_props H₁₂ H₃
    (fun z => (h12_1 z).trans ((hH21 z).trans (hH30 z).symm))
  refine ⟨H, fun z => (hH0 z).trans ((h12_0 z).trans
    (congrArg (fun q : BoundaryS1 × BoundaryS1 =>
      st.torusMap j₂ (torusThickMap q.1.1 q.2.1 ((1 + r) • z.1))) hγ0)),
    fun z => (hH1 z).trans (hH31 z), ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨⟨s, z⟩, rfl⟩ hm
    rcases hH_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ] at hm
      rcases h12_m τ z with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
      · dsimp only at hσ; rw [← hσ] at hm
        rcases hm with hK | hTh
        · exact (hmem_UG σ z).2.2 (Or.inl hK)
        · rw [st.thickening_eq] at hTh
          rcases hTh with hB | hT
          · rw [← hAret_eq] at hB; exact (hNB (γ σ) (hγ_mem σ) z r hr0 hr_nb).2 hB
          · rcases Set.mem_iUnion.mp hT with ⟨j₃, hj₃⟩
            by_cases h : j₃ = j₂
            · subst h; rcases hj₃ with ⟨w, hw, hwe⟩
              have hEq := hrG_inj
                (Metric.mem_thickening_iff.mpr ⟨torusThickMap (γ σ).1.1 (γ σ).2.1 z.1,
                  ⟨(γ σ, boundaryS1ToD2 z), ⟨hγ_mem σ, trivial⟩, rfl⟩,
                  lt_of_le_of_lt (bdyV2_torusThickMap_normal_dist_le (γ σ).1 (γ σ).2 z hr0) (by linarith)⟩)
                (Metric.self_subset_thickening hrG0 _ hw) hwe.symm
              rcases hw with ⟨⟨q', v'⟩, _, rfl⟩
              have hgt : ∀ i : Fin 2, -4 < ((1 + r) • z.1) i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le ((1 + r) • z.1) i)
                rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at h1
                linarith [(abs_le.mp h1).1, hr_one]
              have hgt' : ∀ i : Fin 2, -4 < v'.1 i := fun i => by
                have h1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 i).trans
                  (mem_closedBall_zero_iff.mp v'.2)
                linarith [(abs_le.mp h1).1]
              have hU1 := (r2bTorusUnpack_torusThickMap (θ := (γ σ).1) (φ := (γ σ).2) (hgt 0) (hgt 1)).2.1
              have hU2 := (r2bTorusUnpack_torusThickMap (θ := q'.1) (φ := q'.2) (hgt' 0) (hgt' 1)).2.1
              have hv := congrArg (fun a => ‖r2bTorusUnpackV a‖) hEq
              rw [hU1, hU2, norm_smul, Real.norm_of_nonneg (by linarith),
                norm_eq_one_of_boundaryS1, mul_one] at hv
              linarith [mem_closedBall_zero_iff.mp v'.2]
            · exact (hmem_UG σ z).2.2 (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩))
      · dsimp only at hσ; rw [← hσ] at hm
        refine Set.disjoint_left.mp hH2_av ⟨(σ, z), rfl⟩ ?_
        rcases hm with hK | hTh
        · exact Or.inl (Or.inl (Or.inl hK))
        · rw [st.thickening_eq] at hTh
          rcases hTh with hB | hT
          · rw [← hAret_eq] at hB; exact Or.inl (Or.inr hB)
          · rcases Set.mem_iUnion.mp hT with ⟨j₃, hj₃⟩
            by_cases h : j₃ = j₂
            · subst h; exact Or.inr hj₃
            · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₃, Set.mem_iUnion.mpr ⟨h, hj₃⟩⟩)))
    · dsimp only at hτ; rw [← hτ] at hm; exact Set.disjoint_left.mp hH3_av ⟨(τ, z), rfl⟩ hm
  · rintro _ ⟨⟨s, z⟩, rfl⟩
    rcases hH_m s z with ⟨τ, _, hτ⟩ | ⟨τ, _, hτ⟩
    · dsimp only at hτ; rw [← hτ]
      rcases h12_m τ z with ⟨σ, _, hσ⟩ | ⟨σ, _, hσ⟩
      · dsimp only at hσ; rw [← hσ]; exact (hmem_UG σ z).2.1
      · dsimp only at hσ; rw [← hσ]; exact hH2_sh ⟨(σ, z), rfl⟩
    · dsimp only at hτ; rw [← hτ]; exact hH3_sh ⟨(τ, z), rfl⟩

#print axioms cdxAstraV3B_seamBaseSlide_of_clear_paths
#print axioms cdxAstraV3B_torusSlide_of_clear_paths

end Poincare4DModern.Core
