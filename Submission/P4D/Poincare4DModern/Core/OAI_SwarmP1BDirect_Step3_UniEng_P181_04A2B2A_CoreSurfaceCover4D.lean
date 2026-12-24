import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_02A_CoreAvoidKeptGA4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03A_SwapAndExtCollarStage4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03B_CollarAndPatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 04A2B2A:
# Core-Surface Coverage & Thin-Torus Inner-Band Inclusions
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_04A2B2A_CoreSurfaceCover4D`)

Provides the three exact coverage lemmas needed by `04A2B2_ResolveSingleR3Outlet4D`:
1. **`p1bStep3_uniEng_oaiStage_covers_oaiImage`**:
   For ANY `p1bStep3_oaiStage_to_smoothModelSurface` lift `S` of `r : FramedSurface` (Stage 4 `S₄`),
   proves `Φ '' r.image ⊆ S.toThickened.coreSurface ∪ Φ '' (r.attachingBoundary.chart '' ({1 - ρ_base ≤ ‖z‖ ≤ 1} ×ˢ {0}))`.
2. **`p1bStep3_uniEng_extCollarStage_covers_oaiImage`**:
   For ANY `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` lift `S` of `r : FramedSurface` (Stage 5 `S₅`),
   proves `Φ '' r.image ⊆ S.toThickened.coreSurface ∪ Φ '' (r.attachingBoundary.chart '' ({1 - ρ_base ≤ ‖z‖ ≤ 1} ×ˢ {0}))`.
3. **`p1bStep3_uniEng_outlet_innerBand_mem_thinTorus`**:
   For ANY `Close3AStageThinOf S_orig S_cur ρ_tot` matching `p1bStep3_oaiTorusPinchedMapSigned (2π ρ_tor) ρ_tor sgn`
   (arbitrary `|sgn| = 1`), proves that `{1 - ρ_tot * ρ_tor ≤ ‖z‖ ≤ 1} × {0}` along `r.chart (r.sites.outletChart p_site f 1 (z, 0))`
   lies inside `S_cur.torusMap (j.cast _) '' modelPuncturedTorus4D ⊆ S_cur.toThickened.thickening`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section CoreSurfaceCover

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma u04A2B2A_coreSurface_diff_bdry_sub_intSet
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    S.toThickened.coreSurface \ Set.range b.map ⊆ S.toThickened.intSet := by
  intro y ⟨hyC, hynb⟩
  rw [S.coreSurface_eq] at hyC
  rw [S.intSet_eq]
  rcases hyC with ⟨_, ⟨p, ⟨hp_pb, hp2⟩, rfl⟩, rfl⟩ | htor
  · have hp1_lt : ‖(p.1 : Euc2)‖ < 1 := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) fun h1 => hynb ?_
      let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
      exact ⟨pa, (S.agrees_b pa).symm⟩
    have hp2_lt : ‖(p.2 : Euc2)‖ < 1 := by rw [hp2, norm_zero]; exact zero_lt_one
    by_cases hall : ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖
    · exact Or.inl (Or.inl ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr hp1_lt,
        mem_ball_zero_iff.mpr hp2_lt⟩, hall⟩, rfl⟩, rfl⟩)
    · push Not at hall
      obtain ⟨j, hj_le⟩ := hall
      have hj_eq : ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖ =
          punctureRadius S.toThickened.genus := le_antisymm hj_le (hp_pb j)
      exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 p,
        ⟨p, ⟨hj_eq, mem_ball_zero_iff.mpr hp2_lt⟩, rfl⟩, rfl⟩)
  · rcases mem_iUnion.mp htor with ⟨j, _, ⟨⟨θ, φ⟩, hq, rfl⟩, rfl⟩
    by_cases hgt : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θ.1 φ.1 0,
        ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩),
          ⟨hgt, mem_ball_zero_iff.mpr (by rw [norm_zero]; exact zero_lt_one)⟩, rfl⟩, rfl⟩))
    · have heq : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 = 1 / 16 :=
        le_antisymm (not_lt.mp hgt) hq
      let q_bdy : torusPuncturedBdry := ⟨(θ, φ), heq⟩
      let s_bdy : BoundaryS1 := (S.seamParam j).symm q_bdy
      let pa : attachingRegion := ⟨(boundaryS1ToD2 s_bdy, ⟨0, mem_closedBall_self zero_le_one⟩), s_bdy.2⟩
      have hglue := S.seam_glue j pa
      have hseam_apply : (S.seamParam j ⟨pa.1.1.1, pa.2⟩).1 = (θ, φ) := by
        have h1 : (⟨pa.1.1.1, pa.2⟩ : BoundaryS1) = s_bdy := Subtype.ext rfl
        rw [h1]; exact congrArg Subtype.val ((S.seamParam j).apply_symm_apply q_bdy)
      have hth_eq : (S.seamParam j ⟨pa.1.1.1, pa.2⟩).1.1.1 = θ.1 :=
        congrArg (fun x : BoundaryS1 × BoundaryS1 => x.1.1) hseam_apply
      have hph_eq : (S.seamParam j ⟨pa.1.1.1, pa.2⟩).1.2.1 = φ.1 :=
        congrArg (fun x : BoundaryS1 × BoundaryS1 => x.2.1) hseam_apply
      rw [hth_eq, hph_eq] at hglue
      refine Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j pa),
        ⟨punctureSeamMap S.toThickened.genus S.genus_pos j pa, ⟨?_, ?_⟩, rfl⟩, hglue⟩)
      · change ‖(punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • pa.1.1.1) -
            punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos S.genus_pos).le,
          mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      · exact mem_ball_zero_iff.mpr (by change ‖(0 : Euc2)‖ < 1; rw [norm_zero]; exact zero_lt_one)

private lemma u04A2B2A_circle_joinedIn {c : ℂ} {r : ℝ} (hr0 : 0 ≤ r) {z₁ z₂ : ℂ}
    (hz₁ : ‖z₁ - c‖ = r) (hz₂ : ‖z₂ - c‖ = r) :
    JoinedIn (Metric.sphere c r) z₁ z₂ := by
  have hS : IsPathConnected (Metric.sphere c r) := by
    let f : ℝ → ℂ := fun t => c + (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    have hf_cont : Continuous f := by fun_prop
    have hf_rng : Set.range f = Metric.sphere c r := by
      ext w; constructor
      · rintro ⟨t, rfl⟩
        rw [mem_sphere_iff_norm]; dsimp only [f]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      · intro hw
        rw [mem_sphere_iff_norm] at hw
        by_cases h0 : r = 0
        · refine ⟨0, ?_⟩
          have hw0 : w - c = 0 := norm_eq_zero.mp (hw.trans h0)
          dsimp only [f]; rw [h0]; simp [sub_eq_zero.mp hw0]
        · refine ⟨Complex.arg (w - c), ?_⟩
          dsimp only [f]
          have hpol := Complex.norm_mul_exp_arg_mul_I (w - c)
          rw [hw] at hpol
          rw [mul_comm Complex.I, hpol, add_sub_cancel]
    have hpc := isPathConnected_univ.image' hf_cont.continuousOn
    rwa [Set.image_univ, hf_rng] at hpc
  exact hS.joinedIn z₁ (mem_sphere_iff_norm.mpr hz₁) z₂ (mem_sphere_iff_norm.mpr hz₂)

private lemma u04A2B2A_puncturedOpenDisk_isPreconnected {g : ℕ} {R R_0 : ℝ}
    {c : Fin g → ℂ} {ρ : Fin g → ℝ}
    (hρ0 : ∀ i, 0 < ρ i)
    (hR0_pos : 0 < R_0) (hR0_lt : R_0 < R)
    (hR0_in : ∀ i, ‖c i‖ + ρ i < R_0)
    (hpw : Pairwise fun i j : Fin g => ρ i + ρ j < ‖c i - c j‖) :
    IsPreconnected (Metric.ball (0 : ℂ) R \ ⋃ i : Fin g, Metric.ball (c i) (ρ i)) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) R \ ⋃ i : Fin g, Metric.ball (c i) (ρ i)
  let R_m : ℝ := (R_0 + R) / 2
  have hRm_gt : R_0 < R_m := by dsimp [R_m]; linarith
  have hRm_lt : R_m < R := by dsimp [R_m]; linarith
  have hRm_pos : 0 < R_m := by linarith
  have hS_sub : Metric.sphere (0 : ℂ) R_m ⊆ U := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨mem_ball_zero_iff.mpr (by rw [hz]; exact hRm_lt), ?_⟩
    simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
    intro i; have h1 := norm_sub_norm_le z (c i); linarith [hR0_in i]
  have hSph_sub : ∀ i : Fin g, Metric.sphere (c i) (ρ i) ⊆ U := by
    intro i z hz
    rw [mem_sphere_iff_norm] at hz
    refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
    · calc ‖z‖ = ‖c i + (z - c i)‖ := by rw [add_sub_cancel]
        _ ≤ ‖c i‖ + ‖z - c i‖ := norm_add_le _ _
        _ = ‖c i‖ + ρ i := by rw [hz]
        _ < R := (hR0_in i).trans hR0_lt
    · simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      intro j
      by_cases hij : i = j
      · rw [← hij, hz]
      · have hgap := hpw hij
        have h2 : ‖c i - c j‖ ≤ ‖z - c i‖ + ‖z - c j‖ := by
          calc ‖c i - c j‖ = ‖(z - c j) - (z - c i)‖ := by congr 1; ring
            _ ≤ ‖z - c j‖ + ‖z - c i‖ := norm_sub_le _ _
            _ = ‖z - c i‖ + ‖z - c j‖ := add_comm _ _
        linarith
  let z₀ : ℂ := (R_m : ℂ)
  have hz₀_sph : z₀ ∈ Metric.sphere (0 : ℂ) R_m := by
    rw [mem_sphere_zero_iff_norm]; simp [z₀, abs_of_pos hRm_pos]
  have hJoin_ann : ∀ z ∈ U, R_0 ≤ ‖z‖ → JoinedIn U z z₀ := by
    intro z hz hge
    have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR0_pos hge
    let w : ℂ := (R_m / ‖z‖ : ℝ) • z
    have hw_norm : ‖w‖ = R_m := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (div_pos hRm_pos hz_pos).le, div_mul_cancel₀ _ hz_pos.ne']
    have hseg : JoinedIn U z w := by
      refine ⟨{ toFun := fun t => ((1 - (t : ℝ)) + (t : ℝ) * (R_m / ‖z‖)) • z
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp [w] }, fun t => ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hc_pos : 0 < (1 - (t : ℝ)) + (t : ℝ) * (R_m / ‖z‖) := by
        by_cases htz : (t : ℝ) = 0
        · rw [htz]; norm_num
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm htz)
          nlinarith [div_pos hRm_pos hz_pos]
      have hn : ‖((1 - (t : ℝ)) + (t : ℝ) * (R_m / ‖z‖)) • z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R_m := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le, add_mul, mul_assoc, div_mul_cancel₀ _ hz_pos.ne']
      have hlt_R : (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R_m < R := by
        have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz.1
        by_cases htz : (t : ℝ) = 0
        · rw [htz]; linarith
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm htz)
          nlinarith
      have hge_R0 : R_0 ≤ (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * R_m := by nlinarith
      dsimp only [Path.coe_mk_mk]
      refine ⟨mem_ball_zero_iff.mpr (by rw [hn]; exact hlt_R), ?_⟩
      simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
      intro i
      have htri := norm_sub_norm_le (((1 - (t : ℝ)) + (t : ℝ) * (R_m / ‖z‖)) • z) (c i)
      rw [hn] at htri; linarith [hR0_in i]
    have hcirc : JoinedIn U w z₀ :=
      (u04A2B2A_circle_joinedIn hRm_pos.le (by simpa using hw_norm)
        (by simp [z₀, abs_of_pos hRm_pos])).mono hS_sub
    exact hseg.trans hcirc
  let remCnt : ℂ → ℕ := fun z => (Finset.univ.filter fun i : Fin g => z.re < (c i).re + ρ i).card
  have hJoin_all : ∀ n : ℕ, ∀ z ∈ U, remCnt z ≤ n → JoinedIn U z z₀ := by
    intro n
    induction n with
    | zero =>
      intro z hz hcard
      have hnone : ∀ i : Fin g, (c i).re + ρ i ≤ z.re := by
        intro i; by_contra hlt; push Not at hlt
        have hpos : 0 < remCnt z := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
        omega
      by_cases hge : R_0 ≤ ‖z‖
      · exact hJoin_ann z hz hge
      · push Not at hge
        let t_ex : ℝ := R_m - z.re
        have htex_pos : 0 < t_ex := by
          have := (abs_le.mp (Complex.abs_re_le_norm z)).2; dsimp [t_ex]; linarith
        have hnorm_ex : R_m ≤ ‖z + (t_ex : ℂ)‖ := by
          have hre : (z + (t_ex : ℂ)).re = R_m := by simp [t_ex]
          have := (abs_le.mp (Complex.abs_re_le_norm (z + (t_ex : ℂ)))).2; linarith
        have hcont : Continuous (fun t : ℝ => ‖z + (t : ℂ)‖) := by fun_prop
        obtain ⟨t_hit, ⟨ht_lo, _⟩, ht_eq⟩ :=
          intermediate_value_Icc htex_pos.le hcont.continuousOn
            ⟨by simp only [Complex.ofReal_zero, add_zero]; linarith, hnorm_ex⟩
        dsimp only at ht_eq
        have hseg : JoinedIn U z (z + (t_hit : ℂ)) := by
          refine ⟨{ toFun := fun s => z + (((s : ℝ) * t_hit : ℝ) : ℂ)
                    continuous_toFun := by fun_prop
                    source' := by simp
                    target' := by simp }, fun s => ?_⟩
          have hs0 : 0 ≤ (s : ℝ) := s.2.1
          have hs1 : (s : ℝ) ≤ 1 := s.2.2
          have hcvx : z + (((s : ℝ) * t_hit : ℝ) : ℂ) = (1 - (s : ℝ)) • z + (s : ℝ) • (z + (t_hit : ℂ)) := by
            simp only [Complex.real_smul]; push_cast; ring
          have hn_lt : ‖z + (((s : ℝ) * t_hit : ℝ) : ℂ)‖ < R := by
            rw [hcvx]
            calc ‖(1 - (s : ℝ)) • z + (s : ℝ) • (z + (t_hit : ℂ))‖
                ≤ ‖(1 - (s : ℝ)) • z‖ + ‖(s : ℝ) • (z + (t_hit : ℂ))‖ := norm_add_le _ _
              _ = (1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * R_m := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg hs0, ht_eq]
              _ < R := by nlinarith
          dsimp only [Path.coe_mk_mk]
          refine ⟨mem_ball_zero_iff.mpr hn_lt, ?_⟩
          simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
          intro i
          have hre_le : ρ i ≤ (z + (((s : ℝ) * t_hit : ℝ) : ℂ) - c i).re := by
            have h1 := hnone i
            have hst : 0 ≤ (s : ℝ) * t_hit := mul_nonneg hs0 ht_lo
            simp; linarith
          exact hre_le.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        exact hseg.trans (hJoin_ann _ (hS_sub (mem_sphere_zero_iff_norm.mpr ht_eq)) (by rw [ht_eq]; exact hRm_gt.le))
    | succ m ih =>
      intro z hz hcard
      by_cases hge : R_0 ≤ ‖z‖
      · exact hJoin_ann z hz hge
      · push Not at hge
        let t_ex : ℝ := R_m - z.re
        have htex_pos : 0 < t_ex := by
          have := (abs_le.mp (Complex.abs_re_le_norm z)).2; dsimp [t_ex]; linarith
        have hnorm_ex : R_m ≤ ‖z + (t_ex : ℂ)‖ := by
          have hre : (z + (t_ex : ℂ)).re = R_m := by simp [t_ex]
          have := (abs_le.mp (Complex.abs_re_le_norm (z + (t_ex : ℂ)))).2; linarith
        have hcont : Continuous (fun t : ℝ => ‖z + (t : ℂ)‖) := by fun_prop
        obtain ⟨t_hit, ⟨ht_lo, _⟩, ht_eq⟩ :=
          intermediate_value_Icc htex_pos.le hcont.continuousOn
            ⟨by simp only [Complex.ofReal_zero, add_zero]; linarith, hnorm_ex⟩
        dsimp only at ht_eq
        let HitT : Set ℝ :=
          {t ∈ Set.Icc (0 : ℝ) t_hit | ∃ i : Fin g, z.re < (c i).re + ρ i ∧ ‖z + (t : ℂ) - c i‖ ≤ ρ i}
        by_cases hHit_ne : HitT.Nonempty
        · have hHit_cl : IsClosed HitT := by
            have heq : HitT = Set.Icc 0 t_hit ∩
                ⋃ (i : Fin g) (_ : z.re < (c i).re + ρ i), {t : ℝ | ‖z + (t : ℂ) - c i‖ ≤ ρ i} := by
              ext t; simp [HitT]
            rw [heq]
            exact isClosed_Icc.inter (isClosed_iUnion_of_finite fun i =>
              isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) continuous_const)
          have hHit_cpt : IsCompact HitT := isCompact_Icc.of_isClosed_subset hHit_cl fun _ h => h.1
          obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hHit_cpt.exists_isMinOn hHit_ne continuousOn_id
          obtain ⟨i₀, hi₀_re, hi₀_le⟩ := ht₁_mem.2
          have hi₀_eq : ‖z + (t₁ : ℂ) - c i₀‖ = ρ i₀ := by
            refine le_antisymm hi₀_le ?_
            by_cases ht10 : t₁ = 0
            · rw [ht10]; simp only [Complex.ofReal_zero, add_zero]
              have hnot := hz.2; simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt] at hnot
              exact hnot i₀
            · have ht1_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (Ne.symm ht10)
              by_contra hlt; push Not at hlt
              have hopen : IsOpen {t : ℝ | ‖z + (t : ℂ) - c i₀‖ < ρ i₀} :=
                isOpen_lt (by fun_prop) continuous_const
              obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp hopen t₁ hlt
              let t' := max 0 (t₁ - δ / 2)
              have ht'_lt : t' < t₁ := max_lt ht1_pos (by linarith)
              have ht'_mem : t' ∈ HitT := ⟨⟨le_max_left _ _, ht'_lt.le.trans ht₁_mem.1.2⟩,
                ⟨i₀, hi₀_re, le_of_lt (hδ_sub (by
                  rw [mem_ball, Real.dist_eq, abs_lt]
                  constructor
                  · have : t₁ - δ / 2 ≤ t' := le_max_right _ _; linarith
                  · linarith))⟩⟩
              exact not_le_of_gt ht'_lt (ht₁_min ht'_mem)
          have hseg1 : JoinedIn U z (z + (t₁ : ℂ)) := by
            refine ⟨{ toFun := fun s => z + (((s : ℝ) * t₁ : ℝ) : ℂ)
                      continuous_toFun := by fun_prop
                      source' := by simp
                      target' := by simp }, fun s => ?_⟩
            have hs0 : 0 ≤ (s : ℝ) := s.2.1
            have hs1 : (s : ℝ) ≤ 1 := s.2.2
            have hst_le : (s : ℝ) * t₁ ≤ t_hit := by nlinarith [ht₁_mem.1.1, ht₁_mem.1.2]
            have hst_nn : 0 ≤ (s : ℝ) * t₁ := mul_nonneg hs0 ht₁_mem.1.1
            have hn_lt : ‖z + (((s : ℝ) * t₁ : ℝ) : ℂ)‖ < R := by
              by_cases hth0 : t_hit = 0
              · have hst0 : (s : ℝ) * t₁ = 0 := le_antisymm (hst_le.trans hth0.le) hst_nn
                rw [hst0]; simpa using hz.1
              · have hth_pos : 0 < t_hit := lt_of_le_of_ne ht_lo (Ne.symm hth0)
                let α : ℝ := ((s : ℝ) * t₁) / t_hit
                have hα0 : 0 ≤ α := div_nonneg hst_nn hth_pos.le
                have hα1 : α ≤ 1 := (div_le_one hth_pos).mpr hst_le
                have hcvx : z + (((s : ℝ) * t₁ : ℝ) : ℂ) = (1 - α) • z + α • (z + (t_hit : ℂ)) := by
                  simp only [Complex.real_smul, α]
                  have hne : (t_hit : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hth_pos.ne'
                  push_cast; field_simp [hne]; ring
                rw [hcvx]
                calc ‖(1 - α) • z + α • (z + (t_hit : ℂ))‖
                    ≤ ‖(1 - α) • z‖ + ‖α • (z + (t_hit : ℂ))‖ := norm_add_le _ _
                  _ = (1 - α) * ‖z‖ + α * R_m := by
                      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                        Real.norm_of_nonneg hα0, ht_eq]
                  _ < R := by nlinarith
            dsimp only [Path.coe_mk_mk]
            refine ⟨mem_ball_zero_iff.mpr hn_lt, ?_⟩
            simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
            intro i
            by_cases hi_re : z.re < (c i).re + ρ i
            · by_cases hs_eq : (s : ℝ) * t₁ = t₁
              · rw [hs_eq]
                by_cases hii : i = i₀
                · rw [hii, hi₀_eq]
                · have hgap := hpw hii
                  have h2 : ‖c i - c i₀‖ ≤ ‖z + (t₁ : ℂ) - c i‖ + ‖z + (t₁ : ℂ) - c i₀‖ := by
                    calc ‖c i - c i₀‖ = ‖(z + (t₁ : ℂ) - c i₀) - (z + (t₁ : ℂ) - c i)‖ := by congr 1; ring
                      _ ≤ ‖z + (t₁ : ℂ) - c i₀‖ + ‖z + (t₁ : ℂ) - c i‖ := norm_sub_le _ _
                      _ = ‖z + (t₁ : ℂ) - c i‖ + ‖z + (t₁ : ℂ) - c i₀‖ := add_comm _ _
                  linarith [hi₀_eq]
              · have hlt : (s : ℝ) * t₁ < t₁ := lt_of_le_of_ne (by nlinarith [ht₁_mem.1.1]) hs_eq
                by_contra hlt_i; push Not at hlt_i
                exact not_le_of_gt hlt (ht₁_min ⟨⟨hst_nn, hst_le⟩, ⟨i, hi_re, hlt_i.le⟩⟩)
            · push Not at hi_re
              have hre_le : ρ i ≤ (z + (((s : ℝ) * t₁ : ℝ) : ℂ) - c i).re := by simp; linarith
              exact hre_le.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
          let z' : ℂ := c i₀ + (ρ i₀ : ℂ)
          have hz'_sph : ‖z' - c i₀‖ = ρ i₀ := by
            dsimp [z']; rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (hρ0 i₀).le]
          have hcirc : JoinedIn U (z + (t₁ : ℂ)) z' :=
            (u04A2B2A_circle_joinedIn (hρ0 i₀).le hi₀_eq hz'_sph).mono (hSph_sub i₀)
          have hz'_re : z.re < z'.re := by simpa [z'] using hi₀_re
          have hcard' : remCnt z' ≤ m := by
            have hss : Finset.univ.filter (fun i : Fin g => z'.re < (c i).re + ρ i) ⊂
                Finset.univ.filter (fun i : Fin g => z.re < (c i).re + ρ i) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
                  lt_trans hz'_re (Finset.mem_filter.mp hi).2⟩, fun hEq => ?_⟩
              have hi0_in : i₀ ∈ Finset.univ.filter (fun i : Fin g => z.re < (c i).re + ρ i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_re⟩
              rw [← hEq] at hi0_in
              have hlt := (Finset.mem_filter.mp hi0_in).2
              simp [z'] at hlt
            have := Finset.card_lt_card hss
            dsimp [remCnt] at hcard ⊢; omega
          exact (hseg1.trans hcirc).trans (ih z' (hSph_sub i₀ (mem_sphere_iff_norm.mpr hz'_sph)) hcard')
        · have hseg : JoinedIn U z (z + (t_hit : ℂ)) := by
            refine ⟨{ toFun := fun s => z + (((s : ℝ) * t_hit : ℝ) : ℂ)
                      continuous_toFun := by fun_prop
                      source' := by simp
                      target' := by simp }, fun s => ?_⟩
            have hs0 : 0 ≤ (s : ℝ) := s.2.1
            have hs1 : (s : ℝ) ≤ 1 := s.2.2
            have hcvx : z + (((s : ℝ) * t_hit : ℝ) : ℂ) = (1 - (s : ℝ)) • z + (s : ℝ) • (z + (t_hit : ℂ)) := by
              simp only [Complex.real_smul]; push_cast; ring
            have hn_lt : ‖z + (((s : ℝ) * t_hit : ℝ) : ℂ)‖ < R := by
              rw [hcvx]
              calc ‖(1 - (s : ℝ)) • z + (s : ℝ) • (z + (t_hit : ℂ))‖
                  ≤ ‖(1 - (s : ℝ)) • z‖ + ‖(s : ℝ) • (z + (t_hit : ℂ))‖ := norm_add_le _ _
                _ = (1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * R_m := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                      Real.norm_of_nonneg hs0, ht_eq]
                _ < R := by nlinarith
            dsimp only [Path.coe_mk_mk]
            refine ⟨mem_ball_zero_iff.mpr hn_lt, ?_⟩
            simp only [mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
            intro i
            by_cases hi_re : z.re < (c i).re + ρ i
            · by_contra hlt; push Not at hlt
              exact hHit_ne ⟨(s : ℝ) * t_hit, ⟨⟨mul_nonneg hs0 ht_lo, by nlinarith⟩, ⟨i, hi_re, hlt.le⟩⟩⟩
            · push Not at hi_re
              have hre_le : ρ i ≤ (z + (((s : ℝ) * t_hit : ℝ) : ℂ) - c i).re := by
                have hst : 0 ≤ (s : ℝ) * t_hit := mul_nonneg hs0 ht_lo
                simp; linarith
              exact hre_le.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
          exact hseg.trans (hJoin_ann _ (hS_sub (mem_sphere_zero_iff_norm.mpr ht_eq)) (by rw [ht_eq]; exact hRm_gt.le))
  exact (isPathConnected_iff.mpr ⟨⟨z₀, hS_sub hz₀_sph⟩, fun x hx y hy =>
    (hJoin_all g x hx (by dsimp [remCnt]; exact (Finset.card_filter_le _ _).trans (by simp))).trans
      (hJoin_all g y hy (by dsimp [remCnt]; exact (Finset.card_filter_le _ _).trans (by simp))).symm⟩).isConnected.isPreconnected

private lemma u04A2B2A_torusPunctured2D_isPreconnected :
    IsPreconnected torusPunctured2D := by
  have hrot_cont : Continuous (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have heq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])
  have hS1_pc : IsPathConnected (Set.univ : Set BoundaryS1) := by
    let f : ℝ → BoundaryS1 := fun t => ⟨rotAngle2D t torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hf_cont : Continuous f := Continuous.subtype_mk hrot_cont _
    have hf_surj : Set.range f = Set.univ := by
      ext ⟨u, hu⟩; simp only [mem_range, mem_univ, iff_true]
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      let z : ℂ := euc2ToComplex_A9 u
      have hz1 : ‖z‖ = 1 := by dsimp [z]; rw [LinearIsometryEquiv.norm_map, hu1]
      refine ⟨Complex.arg z, Subtype.ext ?_⟩
      have hpol := Complex.norm_mul_exp_arg_mul_I z
      rw [hz1, Complex.ofReal_one, one_mul] at hpol
      ext i; fin_cases i
      · have hre := congrArg Complex.re hpol
        simpa [f, rotAngle2D, torusBaseE0, z, euc2ToComplex_A9, toComplex, Complex.exp_mul_I,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re] using hre
      · have him := congrArg Complex.im hpol
        simpa [f, rotAngle2D, torusBaseE0, z, euc2ToComplex_A9, toComplex, Complex.exp_mul_I,
          Complex.cos_ofReal_re, Complex.sin_ofReal_re] using him
    have hpc := isPathConnected_univ.image' hf_cont.continuousOn
    rwa [Set.image_univ, hf_surj] at hpc
  let anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  have hanti_sq : ‖anti.1 - torusBaseE0‖ ^ 2 = 4 := by
    rw [euc2_norm_sq_expand]
    simp [anti, torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hbase_mem : (anti, anti) ∈ torusPunctured2D := by
    change (1 / 16 : ℝ) ≤ ‖anti.1 - torusBaseE0‖ ^ 2 + ‖anti.1 - torusBaseE0‖ ^ 2
    rw [hanti_sq]; norm_num
  have hjoin : ∀ p ∈ torusPunctured2D, JoinedIn torusPunctured2D p (anti, anti) := by
    rintro ⟨θ, φ⟩ hp
    change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 at hp
    have hjoin_snd : ∀ (a b₁ b₂ : BoundaryS1), (1 / 16 : ℝ) ≤ ‖a.1 - torusBaseE0‖ ^ 2 →
        JoinedIn torusPunctured2D (a, b₁) (a, b₂) := fun a b₁ b₂ ha => by
      obtain ⟨γ, hγ⟩ := hS1_pc.joinedIn b₁ (mem_univ _) b₂ (mem_univ _)
      refine ⟨{ toFun := fun t => (a, γ t)
                continuous_toFun := continuous_const.prodMk γ.continuous
                source' := by simp
                target' := by simp }, fun t => ?_⟩
      change (1 / 16 : ℝ) ≤ ‖a.1 - torusBaseE0‖ ^ 2 + ‖(γ t).1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖(γ t).1 - torusBaseE0‖]
    have hjoin_fst : ∀ (a₁ a₂ b : BoundaryS1), (1 / 16 : ℝ) ≤ ‖b.1 - torusBaseE0‖ ^ 2 →
        JoinedIn torusPunctured2D (a₁, b) (a₂, b) := fun a₁ a₂ b hb => by
      obtain ⟨γ, hγ⟩ := hS1_pc.joinedIn a₁ (mem_univ _) a₂ (mem_univ _)
      refine ⟨{ toFun := fun t => (γ t, b)
                continuous_toFun := γ.continuous.prodMk continuous_const
                source' := by simp
                target' := by simp }, fun t => ?_⟩
      change (1 / 16 : ℝ) ≤ ‖(γ t).1 - torusBaseE0‖ ^ 2 + ‖b.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖(γ t).1 - torusBaseE0‖]
    by_cases hθ : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2
    · exact (hjoin_snd θ φ anti hθ).trans (hjoin_fst θ anti anti (by rw [hanti_sq]; norm_num))
    · by_cases hφ : (1 / 16 : ℝ) ≤ ‖φ.1 - torusBaseE0‖ ^ 2
      · exact (hjoin_fst θ anti φ hφ).trans (hjoin_snd anti φ anti (by rw [hanti_sq]; norm_num))
      · have hinc : ∀ u : BoundaryS1, ∃ γ : Path u anti, ∀ t : unitInterval,
            ‖u.1 - torusBaseE0‖ ^ 2 ≤ ‖(γ t).1 - torusBaseE0‖ ^ 2 := by
          intro u
          have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
          let z : ℂ := euc2ToComplex_A9 u.1
          have hz1 : ‖z‖ = 1 := by dsimp [z]; rw [LinearIsometryEquiv.norm_map, hu1]
          let α₀ : ℝ := Complex.arg z
          have hα_lo : -Real.pi < α₀ := Complex.neg_pi_lt_arg z
          have hα_hi : α₀ ≤ Real.pi := Complex.arg_le_pi z
          let α₁ : ℝ := if 0 ≤ α₀ then Real.pi else -Real.pi
          let ang : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * α₀ + (t : ℝ) * α₁
          have hcos_eq : ∀ u' : BoundaryS1, ‖u'.1 - torusBaseE0‖ ^ 2 = 2 - 2 * u'.1 0 := fun u' => by
            rw [euc2_norm_sq_expand]
            have h1 : (u'.1 0) ^ 2 + (u'.1 1) ^ 2 = 1 := by
              rw [← euc2_norm_sq_expand, mem_sphere_zero_iff_norm.mp u'.2, one_pow]
            simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
            nlinarith
          have hu_eq : rotAngle2D α₀ torusBaseE0 = u.1 := by
            have hpol := Complex.norm_mul_exp_arg_mul_I z
            rw [hz1, Complex.ofReal_one, one_mul] at hpol
            ext i; fin_cases i
            · have hre := congrArg Complex.re hpol
              simpa [rotAngle2D, torusBaseE0, α₀, z, euc2ToComplex_A9, toComplex, Complex.exp_mul_I,
                Complex.cos_ofReal_re, Complex.sin_ofReal_re] using hre
            · have him := congrArg Complex.im hpol
              simpa [rotAngle2D, torusBaseE0, α₀, z, euc2ToComplex_A9, toComplex, Complex.exp_mul_I,
                Complex.cos_ofReal_re, Complex.sin_ofReal_re] using him
          have hanti_rot : rotAngle2D α₁ torusBaseE0 = torusAntiE0 := by
            dsimp only [α₁]; split_ifs <;>
              (ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_pi, Real.sin_pi])
          refine ⟨{ toFun := fun t => ⟨rotAngle2D (ang t) torusBaseE0,
                      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
                    continuous_toFun := Continuous.subtype_mk (hrot_cont.comp (by fun_prop)) _
                    source' := Subtype.ext (by simp [ang, hu_eq])
                    target' := Subtype.ext (by simp [ang, hanti_rot, anti]) }, fun t => ?_⟩
          rw [hcos_eq u, hcos_eq]
          have hrot0 : (rotAngle2D (ang t) torusBaseE0) 0 = Real.cos (ang t) := by simp [rotAngle2D, torusBaseE0]
          have hu0 : u.1 0 = Real.cos α₀ := by rw [← hu_eq]; simp [rotAngle2D, torusBaseE0]
          dsimp only [Path.coe_mk_mk]; rw [hrot0, hu0]
          have hcos_le : Real.cos (ang t) ≤ Real.cos α₀ := by
            dsimp only [ang, α₁]; split_ifs with h0
            · have hle1 : α₀ ≤ (1 - (t : ℝ)) * α₀ + (t : ℝ) * Real.pi := by nlinarith [t.2.1, t.2.2]
              have hle2 : (1 - (t : ℝ)) * α₀ + (t : ℝ) * Real.pi ≤ Real.pi := by nlinarith [t.2.1, t.2.2]
              exact Real.strictAntiOn_cos.antitoneOn ⟨h0, hα_hi⟩ ⟨by linarith [hle1], hle2⟩ hle1
            · push Not at h0
              rw [← Real.cos_neg ((1 - (t : ℝ)) * α₀ + (t : ℝ) * (-Real.pi)), ← Real.cos_neg α₀]
              have hle1 : -α₀ ≤ -((1 - (t : ℝ)) * α₀ + (t : ℝ) * (-Real.pi)) := by nlinarith [t.2.1, t.2.2]
              have hle2 : -((1 - (t : ℝ)) * α₀ + (t : ℝ) * (-Real.pi)) ≤ Real.pi := by nlinarith [t.2.1, t.2.2]
              exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle2⟩ hle1
          linarith
        obtain ⟨γ, hγ⟩ := hinc θ
        have hstep1 : JoinedIn torusPunctured2D (θ, φ) (anti, φ) :=
          ⟨{ toFun := fun t => (γ t, φ)
             continuous_toFun := γ.continuous.prodMk continuous_const
             source' := by simp
             target' := by simp }, fun t => by
            change (1 / 16 : ℝ) ≤ ‖(γ t).1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
            linarith [hγ t]⟩
        exact hstep1.trans (hjoin_snd anti φ anti (by rw [hanti_sq]; norm_num))
  exact (isPathConnected_iff.mpr ⟨⟨(anti, anti), hbase_mem⟩,
    fun x hx y hy => (hjoin x hx).trans (hjoin y hy).symm⟩).isConnected.isPreconnected

private lemma u04A2B2A_oaiPuncturedSurface_isPreconnected
    (r : FramedSurface) {η ρ_base : ℝ} (_hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hρ0 : 0 < ρ_base) (hρ_η : ρ_base < η / 2) :
    IsPreconnected
      (r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
        ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) := by
  classical
  let C := r.sites
  let _ : Fintype C.sites := C.finite.fintype
  let g := Fintype.card C.sites
  let e : Fin g ≃ C.sites := (Fintype.equivFin C.sites).symm
  let U_pl : Set ℂ := Metric.ball (0 : ℂ) (1 - ρ_base) \ ⋃ i : Fin g, Metric.ball (e i).1.center (e i).1.radius
  have hUpl_eq : C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base) = U_pl := by
    ext z; constructor
    · rintro ⟨⟨_, hrem⟩, hz_b⟩
      refine ⟨hz_b, ?_⟩
      rw [mem_iUnion]; rintro ⟨i, hi⟩
      rw [HandleSites.puncturedPlane, C.remainingPlane_iff] at hrem
      have hnot := hrem (e i).1 (e i).2
      have hinv : (e i).1.inverse.parametrize z = ((e i).1.radius⁻¹ : ℝ) • (z - (e i).1.center) := by
        change (-((e i).1.radius⁻¹)) • (e i).1.center + (e i).1.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      apply hnot
      rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (e i).1.radius_pos.le),
        ← div_eq_inv_mul, div_lt_one (e i).1.radius_pos]
      simpa [mem_ball, dist_eq_norm] using hi
    · rintro ⟨hz_b, hnot⟩
      have hz_lt : ‖z‖ < 1 - ρ_base := mem_ball_zero_iff.mp hz_b
      refine ⟨⟨mem_closedUnitDisk_iff.mpr (by linarith), ?_⟩, hz_b⟩
      rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
      intro p hp hmem
      apply hnot; rw [mem_iUnion]; refine ⟨e.symm ⟨p, hp⟩, ?_⟩
      rw [Equiv.apply_symm_apply, mem_ball, dist_eq_norm]
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-(p.radius⁻¹)) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_lt_one p.radius_pos] at hmem
      exact hmem
  have hUpl_pc : IsPreconnected U_pl := by
    refine u04A2B2A_puncturedOpenDisk_isPreconnected (R := 1 - ρ_base) (R_0 := 1 - η)
      (fun i => (e i).1.radius_pos) (by linarith) (by linarith)
      (fun i => by linarith [hη_sites (e i).1 (e i).2, (e i).1.radius_pos]) ?_
    intro i j hij
    have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
    have hdisj := C.disjoint (e i).2 (e j).2 hne
    by_contra hle; push Not at hle
    let t : ℝ := (e i).1.radius / ((e i).1.radius + (e j).1.radius)
    have ht_den : 0 < (e i).1.radius + (e j).1.radius := add_pos (e i).1.radius_pos (e j).1.radius_pos
    let z_m : ℂ := (1 - t) • (e i).1.center + t • (e j).1.center
    have hzm_i : z_m ∈ (e i).1.doubleDisk := by
      rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem]
      have hinv : (e i).1.inverse.parametrize z_m = ((e i).1.radius⁻¹ : ℝ) • (z_m - (e i).1.center) := by
        change (-((e i).1.radius⁻¹)) • (e i).1.center + (e i).1.radius⁻¹ • z_m = _; rw [neg_smul, smul_sub]; abel
      have hdiff : z_m - (e i).1.center = t • ((e j).1.center - (e i).1.center) := by
        dsimp only [z_m]; simp only [Complex.real_smul]; push_cast; ring
      rw [hinv, hdiff, smul_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (e i).1.radius_pos.le)
        (div_nonneg (e i).1.radius_pos.le ht_den.le)), norm_sub_rev]
      have hprod : (e i).1.radius⁻¹ * t = ((e i).1.radius + (e j).1.radius)⁻¹ := by
        dsimp [t]; field_simp [(e i).1.radius_pos.ne', ht_den.ne']
      rw [hprod, ← div_eq_inv_mul, div_le_iff₀ ht_den]; linarith
    have hzm_j : z_m ∈ (e j).1.doubleDisk := by
      rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem]
      have hinv : (e j).1.inverse.parametrize z_m = ((e j).1.radius⁻¹ : ℝ) • (z_m - (e j).1.center) := by
        change (-((e j).1.radius⁻¹)) • (e j).1.center + (e j).1.radius⁻¹ • z_m = _; rw [neg_smul, smul_sub]; abel
      have hdiff : z_m - (e j).1.center = (1 - t) • ((e i).1.center - (e j).1.center) := by
        dsimp only [z_m]; simp only [Complex.real_smul]; push_cast; ring
      have h1mt : 1 - t = (e j).1.radius / ((e i).1.radius + (e j).1.radius) := by
        dsimp [t]; field_simp [ht_den.ne']; ring
      rw [hinv, hdiff, smul_smul, h1mt, norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (e j).1.radius_pos.le)
        (div_nonneg (e j).1.radius_pos.le ht_den.le))]
      have hprod : (e j).1.radius⁻¹ * ((e j).1.radius / ((e i).1.radius + (e j).1.radius)) =
          ((e i).1.radius + (e j).1.radius)⁻¹ := by
        field_simp [(e j).1.radius_pos.ne', ht_den.ne']
      rw [hprod, ← div_eq_inv_mul, div_le_iff₀ ht_den]; linarith
    exact Set.disjoint_left.mp hdisj hzm_i hzm_j
  have hpl_sub_src : C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base) ⊆ C.planeChartSource := fun z hz =>
    C.puncturedDisk_subset_chart hz.1
  have hPl_pc : IsPreconnected (C.planeInclusion '' (C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base))) := by
    rw [hUpl_eq]
    exact hUpl_pc.image C.planeInclusion (C.diffeoOn_planeInclusion.cont.mono (hUpl_eq ▸ hpl_sub_src))
  have hPtor_pc : IsPreconnected puncturedTorus := by
    have hcont_tb : Continuous oaiTorusBridge_A9 := by
      have h1 : Continuous oaiCircleBridge_A9 :=
        continuous_iff_continuousAt.mpr fun u => (oaiCircleBridge_A9_localDiffeoAt u).smoothAt.continuousAt
      exact (unitCircleEquivBoundaryS1_A9.continuous.comp (h1.comp continuous_fst)).prodMk
        (unitCircleEquivBoundaryS1_A9.continuous.comp (h1.comp continuous_snd))
    let h_tor : twoTorus ≃ₜ BoundaryS1 × BoundaryS1 :=
      hcont_tb.homeoOfEquivCompactToT2 (f := Equiv.ofBijective oaiTorusBridge_A9 oaiTorusBridge_A9_bijective)
    have heq : puncturedTorus = h_tor.symm '' torusPunctured2D := by
      ext t; simp only [mem_image]; constructor
      · intro ht; exact ⟨h_tor t, (oaiTorusBridge_A9_mem_puncturedTorus_iff t).mp ht, h_tor.symm_apply_apply t⟩
      · rintro ⟨q, hq, rfl⟩
        exact (oaiTorusBridge_A9_mem_puncturedTorus_iff _).mpr (by
          change h_tor (h_tor.symm q) ∈ torusPunctured2D; rwa [h_tor.apply_symm_apply])
    rw [heq]
    exact u04A2B2A_torusPunctured2D_isPreconnected.image _ h_tor.symm.continuous.continuousOn
  have hTor_pc : ∀ p ∈ C.sites, IsPreconnected (C.torusInclusion p '' puncturedTorus) := fun p hp =>
    hPtor_pc.image (C.torusInclusion p) ((C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart)
  have hTor_meet : ∀ p ∈ C.sites,
      (C.planeInclusion '' (C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∩
        C.torusInclusion p '' puncturedTorus).Nonempty := fun p hp => by
    let z₁ : ℂ := p.parametrize 1
    have h1_u : (1 : ℂ) ∈ unitCircleSet := by simp [mem_unitCircleSet]
    have hz1_norm : ‖z₁‖ < 1 - ρ_base := by
      have h1 : ‖z₁‖ ≤ ‖p.center‖ + p.radius := by
        dsimp [z₁, ScaledDisk.parametrize]
        calc ‖p.center + p.radius • (1 : ℂ)‖ ≤ ‖p.center‖ + ‖p.radius • (1 : ℂ)‖ := norm_add_le _ _
          _ = ‖p.center‖ + p.radius := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le, norm_one, mul_one]
      linarith [hη_sites p hp, p.radius_pos]
    have hinv_z1 : p.inverse.parametrize z₁ = 1 := by
      change (-(p.radius⁻¹)) • p.center + p.radius⁻¹ • (p.center + p.radius • (1 : ℂ)) = 1
      rw [smul_add, neg_smul, smul_smul, inv_mul_cancel₀ p.radius_pos.ne', one_smul]; abel
    have hz1_pd : z₁ ∈ C.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr (by linarith), ?_⟩
      rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
      intro q hq hmem
      by_cases hqp : q = p
      · subst hqp; rw [hinv_z1, mem_ball_zero_iff, norm_one] at hmem; exact lt_irrefl _ hmem
      · have hdd_p : z₁ ∈ p.doubleDisk := by
          rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem, hinv_z1, norm_one]; norm_num
        have hdd_q : z₁ ∈ q.doubleDisk := by
          rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem]
          rw [mem_ball_zero_iff] at hmem; linarith
        exact Set.disjoint_left.mp (C.disjoint hp hq (Ne.symm hqp)) hdd_p hdd_q
    have hseam := C.seam_identification hp (unitCircle_subset_openSeamAnnulus h1_u)
    refine ⟨C.planeInclusion z₁, ⟨z₁, ⟨hz1_pd, mem_ball_zero_iff.mpr hz1_norm⟩, rfl⟩,
      ⟨diskInTorus (sphereInversion 1), diskInTorus_mem_of_circle (by simp [sphereInversion]), hseam.symm⟩⟩
  have hS_ne : (C.planeInclusion '' (C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base))).Nonempty := by
    by_cases hne : C.sites.Nonempty
    · obtain ⟨p, hp⟩ := hne; exact (hTor_meet p hp).mono inter_subset_left
    · refine ⟨C.planeInclusion 0, ⟨0, ⟨⟨mem_closedUnitDisk_iff.mpr (by simp), ?_⟩,
        mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩, rfl⟩⟩
      rw [HandleSites.puncturedPlane, C.remainingPlane_iff]; intro p hp _; exact hne ⟨p, hp⟩
  let A_pl : Set C.ambientSurface := C.planeInclusion '' (C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base))
  obtain ⟨x₀, hx₀⟩ := hS_ne
  let fam : Set (Set C.ambientSurface) :=
    insert A_pl ((fun p : C.sites => A_pl ∪ C.torusInclusion p.1 '' puncturedTorus) '' Set.univ)
  have hcov_eq : A_pl ∪ (⋃ p ∈ C.sites, C.torusInclusion p '' puncturedTorus) = ⋃₀ fam := by
    ext x; constructor
    · rintro (hx | hx)
      · exact mem_sUnion.mpr ⟨A_pl, Or.inl rfl, hx⟩
      · rcases mem_iUnion₂.mp hx with ⟨p, hp, hx'⟩
        exact mem_sUnion.mpr ⟨A_pl ∪ C.torusInclusion p '' puncturedTorus, Or.inr ⟨⟨p, hp⟩, mem_univ _, rfl⟩, Or.inr hx'⟩
    · rintro ⟨T, (rfl | ⟨p, -, rfl⟩), hxT⟩
      · exact Or.inl hxT
      · rcases hxT with hxA | hxT; exact Or.inl hxA; exact Or.inr (mem_biUnion p.2 hxT)
  rw [hcov_eq]
  refine isPreconnected_sUnion x₀ fam (fun T hT => ?_) (fun T hT => ?_)
  · rcases hT with rfl | ⟨p, -, rfl⟩
    · exact hx₀
    · exact Or.inl hx₀
  · rcases hT with rfl | ⟨p, -, rfl⟩
    · exact hPl_pc
    · obtain ⟨y, hy1, hy2⟩ := hTor_meet p.1 p.2
      exact hPl_pc.union y hy1 hy2 (hTor_pc p.1 p.2)

/-- Abstract clopen-connectedness core: if `S.toThickened` avoids `range b.map` on `S0_M`,
meets `S0_M` on `coreSurface`, and has `thickening ∩ S0_M ⊆ coreSurface`, then
`Φ '' r.image ⊆ S.toThickened.coreSurface ∪ outer_band`! -/
private lemma u04A2B2A_stage_covers_oaiImage_core
    {K : Set M} (r : FramedSurface) {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_cont : ContinuousOn Φ W) (hr_W : r.image ⊆ W)
    {η ρ_base : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hρ0 : 0 < ρ_base) (hρ_η : ρ_base < η / 2)
    {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (hb_disj_S0M : Disjoint (Set.range b.map)
      (Φ '' (r.parametrization ''
        (r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
          ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus))))
    (hThick_inter_core : S.toThickened.thickening ∩
      (Φ '' (r.parametrization ''
        (r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
          ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus))) ⊆
      S.toThickened.coreSurface)
    (hCore_meet_S0M : (S.toThickened.coreSurface ∩
      (Φ '' (r.parametrization ''
        (r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
          ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus)))).Nonempty) :
    Φ '' r.image ⊆
      S.toThickened.coreSurface ∪
        Φ '' (r.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
  let S0_surf : Set r.sites.ambientSurface :=
    r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
      ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus
  let S0_M : Set M := Φ '' (r.parametrization '' S0_surf)
  have hS0_sub : S0_surf ⊆ r.sites.surface :=
    union_subset (fun _ ⟨z, hz, hEq⟩ => hEq ▸ r.sites.plane_mem_surface hz.1)
      (iUnion₂_subset fun p hp => fun _ ⟨t, ht, hEq⟩ => hEq ▸ r.sites.torus_mem_surface hp t ht)
  have hS0M_pc : IsPreconnected S0_M :=
    ((u04A2B2A_oaiPuncturedSurface_isPreconnected r hη0 hη1 hη_sites hρ0 hρ_η).image
      r.parametrization (r.embeddingOn_parametrization.cont.mono hS0_sub)).image Φ
      (hΦ_cont.mono fun _ ⟨s, hs, hEq⟩ => hr_W ⟨s, hS0_sub hs, hEq⟩)
  have hS0M_sub_core : S0_M ⊆ S.toThickened.coreSurface := by
    by_contra hnot
    rw [not_subset] at hnot
    obtain ⟨y_out, hy_out_S0, hy_out_nC⟩ := hnot
    have hcov : S0_M ⊆ S.toThickened.intSet ∪ S.toThickened.coreSurfaceᶜ := fun y hy => by
      by_cases hyC : y ∈ S.toThickened.coreSurface
      · exact Or.inl (u04A2B2A_coreSurface_diff_bdry_sub_intSet S ⟨hyC, fun hb => Set.disjoint_left.mp hb_disj_S0M hb hy⟩)
      · exact Or.inr hyC
    have hne1 : (S0_M ∩ S.toThickened.intSet).Nonempty := by
      obtain ⟨y, hyC, hyS0⟩ := hCore_meet_S0M
      exact ⟨y, hyS0, u04A2B2A_coreSurface_diff_bdry_sub_intSet S ⟨hyC, fun hb => Set.disjoint_left.mp hb_disj_S0M hb hyS0⟩⟩
    obtain ⟨y, hyS0, hyInt, hynC⟩ :=
      hS0M_pc S.toThickened.intSet S.toThickened.coreSurfaceᶜ
        S.toThickened.isOpen_intSet S.toThickened.isCompact_coreSurface.isClosed.isOpen_compl
        hcov hne1 ⟨y_out, hy_out_S0, hy_out_nC⟩
    exact hynC (hThick_inter_core ⟨S.toThickened.intSet_subset hyInt, hyS0⟩)
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rcases r.sites.mem_surface_iff.mp hs with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
  · by_cases hlt : ‖z‖ < 1 - ρ_base
    · exact Or.inl (hS0M_sub_core ⟨_, ⟨_, Or.inl ⟨z, ⟨hz_pd, mem_ball_zero_iff.mpr hlt⟩, rfl⟩, rfl⟩, rfl⟩)
    · right
      refine ⟨r.attachingBoundary.chart (z, 0), ⟨(z, 0), ⟨⟨not_lt.mp hlt, mem_closedUnitDisk_iff.mp hz_pd.1⟩, rfl⟩, rfl⟩, ?_⟩
      rw [r.attachingBoundary_eq]; rfl
  · exact Or.inl (hS0M_sub_core ⟨_, ⟨_, Or.inr (mem_biUnion hp ⟨t, ht, rfl⟩), rfl⟩, rfl⟩)

/-- **Core-Surface Coverage for `p1bStep3_oaiStage_to_smoothModelSurface` (Stage 4 `S₄`)**. -/
theorem p1bStep3_uniEng_oaiStage_covers_oaiImage
    {K : Set M} (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_cont : ContinuousOn Φ W) (hΦ_inj : InjOn Φ W) (hr_W : r.image ⊆ W)
    {e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r.sites.ambientSurface} {ρ_tube : ℝ}
    (he_eq : ⇑e_r = r.chart) (hU_sub : r.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W)
    {η ρ_base sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hρ0 : 0 < ρ_base) (hρ_η : ρ_base < η / 32) (hρ_tube : 2 * ρ_base < ρ_tube)
    (hsgn : |sgn| = 1)
    {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    {TW : Euc4 → Euc4}
    (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
    (hb_eq : ∀ p : attachingRegion,
      b.map p = Φ (r.attachingBoundary.chart
        (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1)))))
    (hBase_desc : ∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      ∃ u' : ClosedD2,
        (∀ q ∈ r.sites.sites, q.radius ≤ ‖euc2ToComplex_A9 u'.1 - q.center‖) ∧
        S.baseMap (handleToEuc4 p) =
          Φ (r.chart (r.sites.thickenedBase
            (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', p.2)))))))
    (hTor_desc : ∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ∃ (s_t : r.sites.sites) (t : twoTorus),
        t ∈ puncturedTorus ∧
        let v := torusThickInvV z
        let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
        ‖w‖ ≤ ρ_base / 4 ∧
        S.torusMap j z = Φ (r.chart (r.sites.torusInclusion s_t.1 t, w))) :
    Φ '' r.image ⊆
      S.toThickened.coreSurface ∪
        Φ '' (r.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
  have hsgn_ne : sgn ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn
  have hρt_pos : 0 < ρ_tube := by linarith
  let S0_surf : Set r.sites.ambientSurface :=
    r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
      ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus
  have hS0_sub : S0_surf ⊆ r.sites.surface :=
    union_subset (fun _ ⟨z, hz, hEq⟩ => hEq ▸ r.sites.plane_mem_surface hz.1)
      (iUnion₂_subset fun p hp => fun _ ⟨t, ht, hEq⟩ => hEq ▸ r.sites.torus_mem_surface hp t ht)
  refine u04A2B2A_stage_covers_oaiImage_core r hΦ_cont hr_W hη0 hη1 hη_sites hρ0 (by linarith) S ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro y ⟨pa, rfl⟩ ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    let z_tw : Euc4 := TW (handleToEuc4 pa.1)
    let u_tw : Euc2 := (euc4ToEuc2Prod z_tw).1
    let v_tw : Euc2 := (euc4ToEuc2Prod z_tw).2
    have hp1 : ‖u_tw‖ = 1 := by dsimp [u_tw, z_tw]; rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp pa.2
    have hp2 : ‖v_tw‖ ≤ 1 := by dsimp [v_tw, z_tw]; rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp pa.1.2.2
    let q := p1bStep3_polarCollarMap η ρ_base sgn z_tw
    have hq_outer : q = ((1 - ρ_base * Real.cos (v_tw 1 / 8)) • euc2ToComplex_A9 u_tw,
        ⟨(ρ_base / 8) * v_tw 0, sgn * (ρ_base * Real.sin (v_tw 1 / 8))⟩) := by
      dsimp only [q]
      rw [p1bStep3_polarCollarMap_eq_outer (by change 1 - η / 2 < ‖u_tw‖; rw [hp1]; linarith)]
      have hchi : p1bStep3_collarChi η ‖u_tw‖ = 1 := p1bStep3_collarChi_one hη0 (by rw [hp1]; linarith)
      dsimp only [p1bStep3_radNorm2D]
      have hchi' : p1bStep3_collarChi η ‖(euc4ToEuc2Prod z_tw).1‖ = 1 := hchi
      have hp1' : ‖(euc4ToEuc2Prod z_tw).1‖ = 1 := hp1
      rw [hchi', hp1']
      refine Prod.ext (by dsimp only [u_tw, v_tw]; congr 1; ring)
        (Complex.ext (by dsimp only [v_tw]) (by dsimp only [v_tw]; ring))
    have hv1_le : |v_tw 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v_tw 1).trans hp2
    have hcos_ge : 1 / 2 ≤ Real.cos (v_tw 1 / 8) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := v_tw 1 / 8)
      have hv2 : (v_tw 1) ^ 2 ≤ 1 := by rw [← sq_abs (v_tw 1)]; nlinarith [abs_nonneg (v_tw 1)]
      nlinarith
    have hcos_le : Real.cos (v_tw 1 / 8) ≤ 1 := Real.cos_le_one _
    have hq1_norm : ‖q.1‖ = 1 - ρ_base * Real.cos (v_tw 1 / 8) := by
      rw [hq_outer, norm_smul, Real.norm_of_nonneg (by nlinarith), LinearIsometryEquiv.norm_map, hp1, mul_one]
    have hq2_norm : ‖q.2‖ ≤ 2 * ρ_base := fplus_polarCollarMap_snd_norm_le hρ0 hsgn hp2
    have hq_pd : q.1 ∈ r.sites.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr (by rw [hq1_norm]; nlinarith), ?_⟩
      rw [HandleSites.puncturedPlane, r.sites.remainingPlane_iff]
      intro p hp hmem
      have hinv : p.inverse.parametrize q.1 = (p.radius⁻¹ : ℝ) • (q.1 - p.center) := by
        change (-(p.radius⁻¹)) • p.center + p.radius⁻¹ • q.1 = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_lt_one p.radius_pos] at hmem
      have h3 := norm_sub_norm_le q.1 p.center; rw [hq1_norm] at h3
      nlinarith [hη_sites p hp, p.radius_pos]
    have hsrc1 := htube_sub (show (r.sites.planeInclusion q.1, q.2) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by linarith)⟩)
    have hsrc2 := htube_sub (show (s, (0 : ℂ)) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (hS0_sub hs), mem_ball_self hρt_pos⟩)
    have hbe := hb_eq pa; rw [r.attachingBoundary_eq] at hbe
    have hch := hΦ_inj hsrc1.2 hsrc2.2 (hbe.symm.trans hEq.symm)
    have hpair := e_r.injOn hsrc1.1 hsrc2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
    have hs_eq : r.sites.planeInclusion q.1 = s := congrArg Prod.fst hpair
    have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
    have hv_zero : v_tw = 0 := by
      by_contra hne
      exact fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hp2 hne hq2_zero
    have hq1_exact : ‖q.1‖ = 1 - ρ_base := by
      rw [hq1_norm, show v_tw 1 = 0 by rw [hv_zero]; rfl, zero_div, Real.cos_zero, mul_one]
    rcases hs with ⟨z, ⟨hz_pd, hz_b⟩, rfl⟩ | htor_s
    · have hz_eq := (r.sites.diffeoOn_planeInclusion.injOn
        (r.sites.puncturedDisk_subset_chart hq_pd) (r.sites.puncturedDisk_subset_chart hz_pd)) hs_eq
      rw [← hz_eq] at hz_b; linarith [mem_ball_zero_iff.mp hz_b, hq1_exact]
    · rcases mem_iUnion₂.mp htor_s with ⟨p, hp, ⟨t, ht, rfl⟩⟩
      obtain ⟨x, hx_u, hx_base, _⟩ := r.sites.exists_circle_coordinates hp hq_pd.2 ht hs_eq
      have h1 : ‖q.1‖ ≤ ‖p.center‖ + p.radius := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖p.center + p.radius • x‖ ≤ ‖p.center‖ + ‖p.radius • x‖ := norm_add_le _ _
          _ = ‖p.center‖ + p.radius := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le, mem_unitCircleSet.mp hx_u, mul_one]
      linarith [hη_sites p hp, p.radius_pos, hq1_exact]
  · rintro y ⟨hyTh, _, ⟨s, hs, rfl⟩, hEq⟩
    have hsrc_s := htube_sub (show (s, (0 : ℂ)) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (hS0_sub hs), mem_ball_self hρt_pos⟩)
    rw [S.thickening_eq] at hyTh; rw [S.coreSurface_eq]
    rcases hyTh with ⟨_, ⟨p, hp_pb, rfl⟩, hby⟩ | htor
    · obtain ⟨u', hu'_rad, hbase_eq⟩ := hBase_desc p hp_pb
      let z_tw := TW (handleToEuc4 (u', p.2))
      let q := p1bStep3_polarCollarMap η ρ_base sgn z_tw
      have hv_eq : (euc4ToEuc2Prod z_tw).2 = p.2.1 := by
        dsimp [z_tw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hv_le : ‖(euc4ToEuc2Prod z_tw).2‖ ≤ 1 := by rw [hv_eq]; exact mem_closedBall_zero_iff.mp p.2.2
      have hq_w : ‖q.2‖ ≤ 2 * ρ_base := fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le
      have hq_pd : q.1 ∈ r.sites.puncturedDisk := by
        have hu_norm : ‖(euc4ToEuc2Prod z_tw).1‖ = ‖u'.1‖ := by
          dsimp [z_tw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hu_le1 : ‖u'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
        by_cases hle : ‖u'.1‖ ≤ 1 - η / 2
        · have htw_id : z_tw = handleToEuc4 (u', p.2) :=
            hTW_id (handleToEuc4 (u', p.2)) (by simpa [handleToEuc4] using hle)
          have hq1_eq : q.1 = euc2ToComplex_A9 u'.1 := by
            dsimp [q]; rw [htw_id, p1bStep3_polarCollarMap_eq_inner (by simpa [handleToEuc4] using hle)]
            simp [handleToEuc4]
          rw [hq1_eq]
          refine ⟨mem_closedUnitDisk_iff.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hu_le1), ?_⟩
          rw [HandleSites.puncturedPlane, r.sites.remainingPlane_iff]
          intro sp hsp hmem
          have hinv : sp.inverse.parametrize (euc2ToComplex_A9 u'.1) = (sp.radius⁻¹ : ℝ) • (euc2ToComplex_A9 u'.1 - sp.center) := by
            change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • euc2ToComplex_A9 u'.1 = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
            ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
          linarith [hu'_rad sp hsp]
        · push Not at hle
          have hgt : 1 - η / 2 < ‖(euc4ToEuc2Prod z_tw).1‖ := by linarith
          have hv1_le : |(euc4ToEuc2Prod z_tw).2 1| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z_tw).2 1).trans hv_le
          have hcos_ge : 1 / 2 ≤ Real.cos ((euc4ToEuc2Prod z_tw).2 1 / 8) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod z_tw).2 1 / 8)
            have hv2 : ((euc4ToEuc2Prod z_tw).2 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z_tw).2 1)]
            nlinarith
          have hcos_le : Real.cos ((euc4ToEuc2Prod z_tw).2 1 / 8) ≤ 1 := Real.cos_le_one _
          have hchi_mem := p1bStep3_collarChi_mem_Icc η ‖(euc4ToEuc2Prod z_tw).1‖
          rw [hu_norm] at hchi_mem
          have hprod_nn : 0 ≤ ρ_base * p1bStep3_collarChi η ‖u'.1‖ * Real.cos ((euc4ToEuc2Prod z_tw).2 1 / 8) :=
            mul_nonneg (mul_nonneg hρ0.le hchi_mem.1) (by linarith)
          have hprod_le : ρ_base * p1bStep3_collarChi η ‖u'.1‖ * Real.cos ((euc4ToEuc2Prod z_tw).2 1 / 8) ≤ ρ_base := by
            calc ρ_base * p1bStep3_collarChi η ‖u'.1‖ * Real.cos ((euc4ToEuc2Prod z_tw).2 1 / 8)
                ≤ ρ_base * p1bStep3_collarChi η ‖u'.1‖ * 1 :=
                  mul_le_mul_of_nonneg_left hcos_le (mul_nonneg hρ0.le hchi_mem.1)
              _ = ρ_base * p1bStep3_collarChi η ‖u'.1‖ := mul_one _
              _ ≤ ρ_base * 1 := mul_le_mul_of_nonneg_left hchi_mem.2 hρ0.le
              _ = ρ_base := mul_one _
          have hq1_norm : ‖q.1‖ = ‖u'.1‖ - ρ_base * p1bStep3_collarChi η ‖u'.1‖ * Real.cos ((euc4ToEuc2Prod z_tw).2 1 / 8) := by
            dsimp [q]; rw [p1bStep3_polarCollarMap_eq_outer hgt]; dsimp only [p1bStep3_radNorm2D]
            rw [hu_norm, norm_smul, LinearIsometryEquiv.norm_map, hu_norm,
              Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
              div_mul_cancel₀ _ (by linarith)]
          refine ⟨mem_closedUnitDisk_iff.mpr (by rw [hq1_norm]; linarith), ?_⟩
          rw [HandleSites.puncturedPlane, r.sites.remainingPlane_iff]
          intro sp hsp hmem
          have hinv : sp.inverse.parametrize q.1 = (sp.radius⁻¹ : ℝ) • (q.1 - sp.center) := by
            change (-(sp.radius⁻¹)) • sp.center + sp.radius⁻¹ • q.1 = _; rw [neg_smul, smul_sub]; abel
          rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr sp.radius_pos.le),
            ← div_eq_inv_mul, div_lt_one sp.radius_pos] at hmem
          have h3 := norm_sub_norm_le q.1 sp.center; rw [hq1_norm] at h3
          linarith [hη_sites sp hsp, sp.radius_pos]
      have hsrc_q := htube_sub (show (r.sites.planeInclusion q.1, q.2) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
        ⟨hU_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by linarith)⟩)
      have hch := hΦ_inj hsrc_q.2 hsrc_s.2 (hbase_eq.symm.trans (hby.trans hEq.symm))
      have hpair := e_r.injOn hsrc_q.1 hsrc_s.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
      have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
      have hv0 : (p.2 : Euc2) = 0 := by
        by_contra hne
        exact fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hv_le (hv_eq.symm ▸ hne) hq2_zero
      exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_pb, hv0⟩, rfl⟩, hby⟩
    · rcases mem_iUnion.mp htor with ⟨j, z, hz_mpt, hzy⟩
      obtain ⟨s_t, t, ht_pt, hw_le, htor_eq⟩ := hTor_desc j z hz_mpt
      let w : ℂ := ⟨(ρ_base / 8) * (torusThickInvV z) 0, sgn * ((ρ_base / 8) * (torusThickInvV z) 1)⟩
      have hsrc_w := htube_sub (show (r.sites.torusInclusion s_t.1 t, w) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
        ⟨hU_sub (r.sites.torus_mem_surface s_t.2 t ht_pt), mem_ball_zero_iff.mpr (by dsimp only [w]; linarith)⟩)
      have hch := hΦ_inj hsrc_w.2 hsrc_s.2 (htor_eq.symm.trans (hzy.trans hEq.symm))
      have hpair := e_r.injOn hsrc_w.1 hsrc_s.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
      have hw0 : w = 0 := congrArg Prod.snd hpair
      rcases hz_mpt with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq_pt, -⟩, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hv_zero : v.1 = 0 := by
        have hre : (ρ_base / 8) * (v.1 0) = 0 := by
          have := congrArg Complex.re hw0; dsimp only [w] at this; rwa [hinv.2.2] at this
        have him : sgn * ((ρ_base / 8) * (v.1 1)) = 0 := by
          have := congrArg Complex.im hw0; dsimp only [w] at this; rwa [hinv.2.2] at this
        have hρ8 : (ρ_base / 8 : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i
        · exact (mul_eq_zero.mp hre).resolve_left hρ8
        · exact (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hsgn_ne)).resolve_left hρ8
      dsimp only at hzy; rw [hv_zero] at hzy
      exact Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hq_pt, rfl⟩, hzy⟩)
  · let j0 : Fin S.toThickened.genus := ⟨0, S.genus_pos⟩
    let anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    have hq_pt : (anti, anti) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
      have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
        rw [euc2_norm_sq_expand]; simp [torusAntiE0, torusBaseE0]; norm_num
      linarith
    let z0 : Euc4 := torusThickMap anti.1 anti.1 0
    have hz0_mpt : z0 ∈ modelPuncturedTorus4D :=
      ⟨((anti, anti), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq_pt, trivial⟩, rfl⟩
    obtain ⟨s_t, t, ht_pt, _, htor_eq⟩ := hTor_desc j0 z0 hz0_mpt
    have hinv := torusThickInv_leftInverse norm_torusAntiE0 norm_torusAntiE0 (by rw [norm_zero]; exact zero_le_one)
    have hw0 : (⟨(ρ_base / 8) * (torusThickInvV z0) 0, sgn * ((ρ_base / 8) * (torusThickInvV z0) 1)⟩ : ℂ) = 0 := by
      dsimp only [z0, anti]; rw [hinv.2.2]; apply Complex.ext <;> simp
    rw [hw0] at htor_eq
    refine ⟨S.torusMap j0 z0, ?_, ?_⟩
    · rw [S.coreSurface_eq]; exact Or.inr (mem_iUnion.mpr ⟨j0, z0, ⟨(anti, anti), hq_pt, rfl⟩, rfl⟩)
    · rw [htor_eq]
      exact ⟨r.parametrization (r.sites.torusInclusion s_t.1 t),
        ⟨r.sites.torusInclusion s_t.1 t, Or.inr (mem_biUnion s_t.2 ⟨t, ht_pt, rfl⟩), rfl⟩, rfl⟩

/-- **Core-Surface Coverage for `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` (Stage 5 `S₅`)**. -/
theorem p1bStep3_uniEng_extCollarStage_covers_oaiImage
    {K : Set M} (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_cont : ContinuousOn Φ W) (hΦ_inj : InjOn Φ W) (hr_W : r.image ⊆ W)
    {e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r.sites.ambientSurface} {ρ_tube : ℝ}
    (he_eq : ⇑e_r = r.chart) (hU_sub : r.sites.surface ⊆ U_surf)
    (htube_sub : U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube ⊆ e_r.source ∩ r.chart ⁻¹' W)
    {η δ ρ_base Λ sgn : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hδ0 : 0 < δ) (hδ_η : δ ≤ η / 8)
    (hρ0 : 0 < ρ_base) (hρ_η : ρ_base < η / 32) (hρ_tube : 2 * ρ_base < ρ_tube)
    (hΛ0 : 0 < Λ) (hΛ2 : Λ ≤ 1 / 2) (hsgn : |sgn| = 1)
    {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    {TW : Euc4 → Euc4}
    (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hb_eq : ∀ p : attachingRegion,
      b.map p = Φ (r.attachingBoundary.chart
        (p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 p.1)))))
    (hBase_desc : ∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      ∃ u' : ClosedD2, euc2ToComplex_A9 u'.1 ∈ r.sites.planeChartSource ∧
        let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
        q.1 ∈ r.sites.puncturedDisk ∧ ‖q.2‖ ≤ 2 * ρ_base ∧
        S.baseMap (handleToEuc4 p) = Φ (r.chart (r.sites.thickenedBase q)))
    (hTor_desc : ∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ∃ (s_t : r.sites.sites) (t : twoTorus),
        t ∈ puncturedTorus ∧
        let v := torusThickInvV z
        let w : ℂ := ⟨(ρ_base / 8) * v 0, sgn * ((ρ_base / 8) * v 1)⟩
        ‖w‖ ≤ ρ_base / 4 ∧
        S.torusMap j z = Φ (r.chart (r.sites.torusInclusion s_t.1 t, w))) :
    Φ '' r.image ⊆
      S.toThickened.coreSurface ∪
        Φ '' (r.attachingBoundary.chart '' ({z : ℂ | 1 - ρ_base ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
  have hsgn_ne : sgn ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsgn; norm_num at hsgn
  have hρt_pos : 0 < ρ_tube := by linarith
  have hδ8 : δ ≤ 1 / 8 := by linarith
  let S0_surf : Set r.sites.ambientSurface :=
    r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
      ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus
  have hS0_sub : S0_surf ⊆ r.sites.surface :=
    union_subset (fun _ ⟨z, hz, hEq⟩ => hEq ▸ r.sites.plane_mem_surface hz.1)
      (iUnion₂_subset fun p hp => fun _ ⟨t, ht, hEq⟩ => hEq ▸ r.sites.torus_mem_surface hp t ht)
  refine u04A2B2A_stage_covers_oaiImage_core r hΦ_cont hr_W hη0 hη1 hη_sites hρ0 (by linarith) S ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro y ⟨pa, rfl⟩ ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    let z_tw : Euc4 := TW (handleToEuc4 pa.1)
    let u_tw : Euc2 := (euc4ToEuc2Prod z_tw).1
    let v_tw : Euc2 := (euc4ToEuc2Prod z_tw).2
    have hp1 : ‖u_tw‖ = 1 := by dsimp [u_tw, z_tw]; rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp pa.2
    have hp2 : ‖v_tw‖ ≤ 1 := by dsimp [v_tw, z_tw]; rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp pa.1.2.2
    let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn z_tw
    have hq_outer : q = ((1 - ρ_base * Real.cos (v_tw 1 / 8)) • euc2ToComplex_A9 u_tw,
        ⟨(ρ_base / 8) * v_tw 0, sgn * (ρ_base * Real.sin (v_tw 1 / 8))⟩) := by
      dsimp only [q]
      rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by change 1 - δ ≤ ‖u_tw‖; rw [hp1]; linarith)]
      have hext := p1bStep3A_extRadNorm2D_eq_ext (ρ := ρ_base) (Λ := Λ) (sgn := sgn) hδ0
        (r := ‖u_tw‖) (by rw [hp1]; linarith) (v₁ := v_tw 1)
      rw [hext]
      change (((1 - ρ_base * (1 + Λ * (1 - ‖u_tw‖)) * Real.cos (v_tw 1 / 8)) / ‖u_tw‖) • euc2ToComplex_A9 u_tw,
        (⟨(ρ_base / 8) * v_tw 0, sgn * (ρ_base * (1 + Λ * (1 - ‖u_tw‖)) * Real.sin (v_tw 1 / 8))⟩ : ℂ)) = _
      rw [hp1, sub_self, mul_zero, add_zero, mul_one, div_one]
    have hv0_le : |v_tw 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v_tw 0).trans hp2
    have hv1_le : |v_tw 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v_tw 1).trans hp2
    have hcos_ge : 1 / 2 ≤ Real.cos (v_tw 1 / 8) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := v_tw 1 / 8)
      have hv2 : (v_tw 1) ^ 2 ≤ 1 := by rw [← sq_abs (v_tw 1)]; nlinarith [abs_nonneg (v_tw 1)]
      nlinarith
    have hcos_le : Real.cos (v_tw 1 / 8) ≤ 1 := Real.cos_le_one _
    have hq1_norm : ‖q.1‖ = 1 - ρ_base * Real.cos (v_tw 1 / 8) := by
      rw [hq_outer, norm_smul, Real.norm_of_nonneg (by nlinarith), LinearIsometryEquiv.norm_map, hp1, mul_one]
    have hq2_norm : ‖q.2‖ ≤ 2 * ρ_base := by
      rw [hq_outer]
      have hre : |(ρ_base / 8) * v_tw 0| ≤ ρ_base / 8 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ρ_base / 8)]; nlinarith
      have him : |sgn * (ρ_base * Real.sin (v_tw 1 / 8))| ≤ ρ_base := by
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hρ0]
        nlinarith [Real.abs_sin_le_one (v_tw 1 / 8)]
      have hsq : ‖(⟨(ρ_base / 8) * v_tw 0, sgn * (ρ_base * Real.sin (v_tw 1 / 8))⟩ : ℂ)‖ ^ 2 ≤ (2 * ρ_base) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ((ρ_base / 8) * v_tw 0) * ((ρ_base / 8) * v_tw 0) +
          (sgn * (ρ_base * Real.sin (v_tw 1 / 8))) * (sgn * (ρ_base * Real.sin (v_tw 1 / 8))) ≤ (2 * ρ_base) ^ 2
        have ha2 : ((ρ_base / 8) * v_tw 0) ^ 2 ≤ (ρ_base / 8) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ((ρ_base / 8) * v_tw 0)]
        have hb2 : (sgn * (ρ_base * Real.sin (v_tw 1 / 8))) ^ 2 ≤ ρ_base ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (sgn * (ρ_base * Real.sin (v_tw 1 / 8)))]
        nlinarith [sq_nonneg ρ_base]
      exact le_of_sq_le_sq hsq (by positivity)
    have hq_pd : q.1 ∈ r.sites.puncturedDisk := by
      refine ⟨mem_closedUnitDisk_iff.mpr (by rw [hq1_norm]; nlinarith), ?_⟩
      rw [HandleSites.puncturedPlane, r.sites.remainingPlane_iff]
      intro p hp hmem
      have hinv : p.inverse.parametrize q.1 = (p.radius⁻¹ : ℝ) • (q.1 - p.center) := by
        change (-(p.radius⁻¹)) • p.center + p.radius⁻¹ • q.1 = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_lt_one p.radius_pos] at hmem
      have h3 := norm_sub_norm_le q.1 p.center; rw [hq1_norm] at h3
      nlinarith [hη_sites p hp, p.radius_pos]
    have hsrc1 := htube_sub (show (r.sites.planeInclusion q.1, q.2) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by linarith)⟩)
    have hsrc2 := htube_sub (show (s, (0 : ℂ)) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (hS0_sub hs), mem_ball_self hρt_pos⟩)
    have hbe := hb_eq pa; rw [r.attachingBoundary_eq] at hbe
    have hch := hΦ_inj hsrc1.2 hsrc2.2 (hbe.symm.trans hEq.symm)
    have hpair := e_r.injOn hsrc1.1 hsrc2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
    have hs_eq : r.sites.planeInclusion q.1 = s := congrArg Prod.fst hpair
    have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
    have hv1_zero : v_tw 1 = 0 := by
      have him : q.2.im = 0 := by rw [hq2_zero]; rfl
      exact (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδ0 hρ0 hΛ0 hΛ2 hsgn (z := z_tw)
        (by change ‖u_tw‖ ≤ 1 + 1 / 4; linarith) (by change |v_tw 1| ≤ 3 / 2; linarith)).mp him
    have hq1_exact : ‖q.1‖ = 1 - ρ_base := by
      rw [hq1_norm, hv1_zero, zero_div, Real.cos_zero, mul_one]
    rcases hs with ⟨z, ⟨hz_pd, hz_b⟩, rfl⟩ | htor_s
    · have hz_eq := (r.sites.diffeoOn_planeInclusion.injOn
        (r.sites.puncturedDisk_subset_chart hq_pd) (r.sites.puncturedDisk_subset_chart hz_pd)) hs_eq
      rw [← hz_eq] at hz_b; linarith [mem_ball_zero_iff.mp hz_b, hq1_exact]
    · rcases mem_iUnion₂.mp htor_s with ⟨p, hp, ⟨t, ht, rfl⟩⟩
      obtain ⟨x, hx_u, hx_base, _⟩ := r.sites.exists_circle_coordinates hp hq_pd.2 ht hs_eq
      have h1 : ‖q.1‖ ≤ ‖p.center‖ + p.radius := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖p.center + p.radius • x‖ ≤ ‖p.center‖ + ‖p.radius • x‖ := norm_add_le _ _
          _ = ‖p.center‖ + p.radius := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le, mem_unitCircleSet.mp hx_u, mul_one]
      linarith [hη_sites p hp, p.radius_pos, hq1_exact]
  · rintro y ⟨hyTh, _, ⟨s, hs, rfl⟩, hEq⟩
    have hsrc_s := htube_sub (show (s, (0 : ℂ)) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (hS0_sub hs), mem_ball_self hρt_pos⟩)
    rw [S.thickening_eq] at hyTh; rw [S.coreSurface_eq]
    rcases hyTh with ⟨_, ⟨p, hp_pb, rfl⟩, hby⟩ | htor
    · obtain ⟨u', _, hq_pd, hq_w, hbase_eq⟩ := hBase_desc p hp_pb
      let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
      have hsrc_q := htube_sub (show (r.sites.planeInclusion q.1, q.2) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
        ⟨hU_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by dsimp only [q]; linarith)⟩)
      have hch := hΦ_inj hsrc_q.2 hsrc_s.2 (hbase_eq.symm.trans (hby.trans hEq.symm))
      have hpair := e_r.injOn hsrc_q.1 hsrc_s.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
      have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
      have hv0 : (p.2 : Euc2) = 0 := by
        have hre : q.2.re = 0 := by rw [hq2_zero]; rfl
        have him : q.2.im = 0 := by rw [hq2_zero]; rfl
        have hre_val : q.2.re = (ρ_base / 8) * (p.2 : Euc2) 0 := by
          dsimp only [q]
          by_cases hle : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', p.2)))).1‖ ≤ 1 - δ / 2
          · rw [p1bStep3A_extPolarCollarMap_eq_polar hle]
            by_cases hle2 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 (u', p.2)))).1‖ ≤ 1 - η / 2
            · rw [p1bStep3_polarCollarMap_eq_inner hle2, hTW_snd]; rfl
            · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle2), hTW_snd]; rfl
          · rw [p1bStep3A_extPolarCollarMap_eq_outer hη0 hδ0 hδ_η hδ8 (by linarith), hTW_snd]; rfl
        have hv0_0 : (p.2 : Euc2) 0 = 0 := by
          have hpos : (0 : ℝ) < ρ_base / 8 := by positivity
          nlinarith
        have hv0_1 : (p.2 : Euc2) 1 = 0 := by
          have hv1_bd : |(euc4ToEuc2Prod (TW (handleToEuc4 (u', p.2)))).2 1| ≤ 1 := by
            rw [hTW_snd]
            simpa [handleToEuc4, Real.norm_eq_abs] using (PiLp.norm_apply_le p.2.1 1).trans (mem_closedBall_zero_iff.mp p.2.2)
          have him_iff := p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδ0 hρ0 hΛ0 hΛ2 hsgn
            (z := TW (handleToEuc4 (u', p.2)))
            (by rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [mem_closedBall_zero_iff.mp u'.2])
            (by linarith)
          rw [hTW_snd] at him_iff; exact him_iff.mp him
        ext i; fin_cases i <;> assumption
      exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_pb, hv0⟩, rfl⟩, hby⟩
    · rcases mem_iUnion.mp htor with ⟨j, z, hz_mpt, hzy⟩
      obtain ⟨s_t, t, ht_pt, hw_le, htor_eq⟩ := hTor_desc j z hz_mpt
      let w : ℂ := ⟨(ρ_base / 8) * (torusThickInvV z) 0, sgn * ((ρ_base / 8) * (torusThickInvV z) 1)⟩
      have hsrc_w := htube_sub (show (r.sites.torusInclusion s_t.1 t, w) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
        ⟨hU_sub (r.sites.torus_mem_surface s_t.2 t ht_pt), mem_ball_zero_iff.mpr (by dsimp only [w]; linarith)⟩)
      have hch := hΦ_inj hsrc_w.2 hsrc_s.2 (htor_eq.symm.trans (hzy.trans hEq.symm))
      have hpair := e_r.injOn hsrc_w.1 hsrc_s.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
      have hw0 : w = 0 := congrArg Prod.snd hpair
      rcases hz_mpt with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq_pt, -⟩, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hv_zero : v.1 = 0 := by
        have hre : (ρ_base / 8) * (v.1 0) = 0 := by
          have := congrArg Complex.re hw0; dsimp only [w] at this; rwa [hinv.2.2] at this
        have him : sgn * ((ρ_base / 8) * (v.1 1)) = 0 := by
          have := congrArg Complex.im hw0; dsimp only [w] at this; rwa [hinv.2.2] at this
        have hρ8 : (ρ_base / 8 : ℝ) ≠ 0 := by positivity
        ext i; fin_cases i
        · exact (mul_eq_zero.mp hre).resolve_left hρ8
        · exact (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hsgn_ne)).resolve_left hρ8
      dsimp only at hzy; rw [hv_zero] at hzy
      exact Or.inr (mem_iUnion.mpr ⟨j, torusThickMap θ.1 φ.1 0, ⟨(θ, φ), hq_pt, rfl⟩, hzy⟩)
  · let j0 : Fin S.toThickened.genus := ⟨0, S.genus_pos⟩
    let anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    have hq_pt : (anti, anti) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
      have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
        rw [euc2_norm_sq_expand]; simp [torusAntiE0, torusBaseE0]; norm_num
      linarith
    let z0 : Euc4 := torusThickMap anti.1 anti.1 0
    have hz0_mpt : z0 ∈ modelPuncturedTorus4D :=
      ⟨((anti, anti), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq_pt, trivial⟩, rfl⟩
    obtain ⟨s_t, t, ht_pt, _, htor_eq⟩ := hTor_desc j0 z0 hz0_mpt
    have hinv := torusThickInv_leftInverse norm_torusAntiE0 norm_torusAntiE0 (by rw [norm_zero]; exact zero_le_one)
    have hw0 : (⟨(ρ_base / 8) * (torusThickInvV z0) 0, sgn * ((ρ_base / 8) * (torusThickInvV z0) 1)⟩ : ℂ) = 0 := by
      dsimp only [z0, anti]; rw [hinv.2.2]; apply Complex.ext <;> simp
    rw [hw0] at htor_eq
    refine ⟨S.torusMap j0 z0, ?_, ?_⟩
    · rw [S.coreSurface_eq]; exact Or.inr (mem_iUnion.mpr ⟨j0, z0, ⟨(anti, anti), hq_pt, rfl⟩, rfl⟩)
    · rw [htor_eq]
      exact ⟨r.parametrization (r.sites.torusInclusion s_t.1 t),
        ⟨r.sites.torusInclusion s_t.1 t, Or.inr (mem_biUnion s_t.2 ⟨t, ht_pt, rfl⟩), rfl⟩, rfl⟩

/-- **Generalized Thin-Torus Inner-Band Inclusion (arbitrary `sgn`)**:
For ANY `Close3AStageThinOf S_orig S_cur ρ_tot` whose `S_orig.torusMap j` matches
`p1bStep3_oaiTorusPinchedMapSigned (2π ρ_tor) ρ_tor sgn`, the outer collar band
`{1 - ρ_tot * ρ_tor ≤ ‖z‖ ≤ 1} × {0}` along `r.chart (r.sites.outletChart p_site f 1 (z, 0))`
lies inside `S_cur.torusMap (j.cast _) '' modelPuncturedTorus4D ⊆ S_cur.toThickened.thickening`! -/
theorem p1bStep3_uniEng_outlet_innerBand_mem_thinTorus
    {K : Set M} {b_S : FramedDiskBoundary M K}
    {S_orig S_cur : SmoothModelSurfaceStage4D b_S} {ρ_tot : ℝ}
    (hThin : Close3AStageThinOf S_orig S_cur ρ_tot)
    (j : Fin S_orig.toThickened.genus)
    (r : FramedSurface) (p_site : ScaledDisk) {Φ : complexTwoSpace → M}
    {ρ_tor sgn : ℝ} (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hTor : ∀ z : Euc4, S_orig.torusMap j z =
      Φ (r.chart (Prod.map (r.sites.torusInclusion p_site) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn z))))
    (f : TorusFactor) {z : ℂ} (hz_lo : 1 - ρ_tot * ρ_tor ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 1) :
    Φ (r.chart (r.sites.outletChart p_site f 1 (z, 0))) ∈
      S_cur.torusMap (j.cast hThin.hgen.symm) '' modelPuncturedTorus4D := by
  let lam := 2 * Real.pi * ρ_tor
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by
    dsimp only [lam]
    have h1 : 2 * Real.pi * ρ_tor ≤ 2 * Real.pi * (1 / (16 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hρ_le (by positivity)
    have h2 : 2 * Real.pi * (1 / (16 * Real.pi)) = 1 / 8 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨u_c, hu_c⟩ := p1bStep3_sub1E_pinchBridgeCircle_surjective hlam0 hlam1 (radialDirection z)
  let dir : BoundaryS1 := unitCircleEquivBoundaryS1_A9 u_c
  have hdir_norm : ‖dir.1‖ = 1 := mem_sphere_zero_iff_norm.mp dir.2
  let anti : BoundaryS1 := ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [euc2_norm_sq_expand]; simp [torusAntiE0, torusBaseE0]; norm_num
    linarith
  have hρtot0 : 0 < ρ_tot := hThin.hρ0
  have hρtot1 : ρ_tot ≤ 1 := hThin.hρ1
  have hρeff0 : 0 < ρ_tot * ρ_tor := mul_pos hρtot0 hρ0
  let t_v : ℝ := (1 - ‖z‖) / (ρ_tot * ρ_tor)
  have htv_lo : 0 ≤ t_v := div_nonneg (by linarith) hρeff0.le
  have htv_hi : t_v ≤ 1 := (div_le_one hρeff0).mpr (by linarith)
  have hanti_eq := p1bStep3_sub1E_pinchBridgeCircle_antiE0 lam
  have hu_eq : p1bStep3_pinchBridgeCircle lam
      (unitCircleEquivBoundaryS1_A9.symm ⟨dir.1, mem_sphere_zero_iff_norm.mpr hdir_norm⟩) =
      radialDirection z := by
    have hsub : (⟨dir.1, mem_sphere_zero_iff_norm.mpr hdir_norm⟩ : BoundaryS1) = dir := Subtype.ext rfl
    rw [hsub]; dsimp only [dir]; rw [Homeomorph.symm_apply_apply]; exact hu_c
  cases f
  · let v : ClosedD2 := ⟨t_v • torusBaseE0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htv_lo, norm_torusBaseE0, mul_one]; exact htv_hi)⟩
    have hq_mem : (dir, anti) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖dir.1 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖dir.1 - torusBaseE0‖]
    let z_m : Euc4 := torusThickMap dir.1 anti.1 v.1
    have hzm_mpt : z_m ∈ modelPuncturedTorus4D := ⟨((dir, anti), v), ⟨hq_mem, trivial⟩, rfl⟩
    refine ⟨z_m, hzm_mpt, ?_⟩
    rw [hThin.htorus j hzm_mpt, hTor]
    have hsc : torusNormalScale ρ_tot z_m = torusThickMap dir.1 anti.1 (ρ_tot • v.1) :=
      torusNormalScale_torusThickMap hdir_norm norm_torusAntiE0 (mem_closedBall_zero_iff.mp v.2)
    rw [hsc]
    have hv0 : |(ρ_tot • v.1) 0| < 2 := by
      change |ρ_tot * (t_v * 1)| < 2; rw [mul_one, abs_of_nonneg (mul_nonneg hρtot0.le htv_lo)]; nlinarith
    have hv1 : |(ρ_tot • v.1) 1| < 2 := by change |ρ_tot * (t_v * 0)| < 2; simp
    have hpinch := p1bStep3_sub1E_oaiTorusPinchedSigned_wide (lam := 2 * Real.pi * ρ_tor) (ρ := ρ_tor) (sgn := sgn) hdir_norm norm_torusAntiE0 hv0 hv1
    dsimp only [lam] at hu_eq hanti_eq
    rw [hpinch, hu_eq, hanti_eq]
    congr 1; simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one]
    congr 1; unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [id_eq]; congr 1
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, euc2ToComplex_A9, toComplex, Complex.zero_im, v, PiLp.smul_apply,
        smul_eq_mul, torusBaseE0, Matrix.cons_val_zero, mul_one, zero_mul, sub_zero,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [t_v]; field_simp [hρ0.ne', hρtot0.ne']; simp
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, v, torusBaseE0, toComplex]
  · let v : ClosedD2 := ⟨t_v • torusAntiE0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htv_lo, norm_torusAntiE0, mul_one]; exact htv_hi)⟩
    have hq_mem : (anti, dir) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖dir.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖dir.1 - torusBaseE0‖]
    let z_m : Euc4 := torusThickMap anti.1 dir.1 v.1
    have hzm_mpt : z_m ∈ modelPuncturedTorus4D := ⟨((anti, dir), v), ⟨hq_mem, trivial⟩, rfl⟩
    refine ⟨z_m, hzm_mpt, ?_⟩
    rw [hThin.htorus j hzm_mpt, hTor]
    have hsc : torusNormalScale ρ_tot z_m = torusThickMap anti.1 dir.1 (ρ_tot • v.1) :=
      torusNormalScale_torusThickMap norm_torusAntiE0 hdir_norm (mem_closedBall_zero_iff.mp v.2)
    rw [hsc]
    have hv0 : |(ρ_tot • v.1) 0| < 2 := by
      change |ρ_tot * (t_v * (-1))| < 2
      rw [mul_neg, mul_one, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hρtot0.le htv_lo)]; nlinarith
    have hv1 : |(ρ_tot • v.1) 1| < 2 := by change |ρ_tot * (t_v * 0)| < 2; simp
    have hpinch := p1bStep3_sub1E_oaiTorusPinchedSigned_wide (lam := 2 * Real.pi * ρ_tor) (ρ := ρ_tor) (sgn := sgn) norm_torusAntiE0 hdir_norm hv0 hv1
    dsimp only [lam] at hu_eq hanti_eq
    rw [hpinch, hu_eq, hanti_eq]
    congr 1; simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one]
    congr 1; unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
    dsimp only [Prod.swap]; congr 1
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, euc2ToComplex_A9, toComplex, v, PiLp.smul_apply,
        smul_eq_mul, torusAntiE0, Matrix.cons_val_zero, mul_neg, mul_one, zero_mul, sub_zero,
        LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [t_v]; field_simp [hρ0.ne', hρtot0.ne']; simp
    · simp [p1bStep3_normalSign, euc2ToComplex_A9, v, torusAntiE0, toComplex]

end CoreSurfaceCover

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_oaiStage_covers_oaiImage
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_extCollarStage_covers_oaiImage
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_outlet_innerBand_mem_thinTorus
