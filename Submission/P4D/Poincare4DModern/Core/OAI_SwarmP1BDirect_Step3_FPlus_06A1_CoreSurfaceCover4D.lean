import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_03A_SwapAndExtCollarStage4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_02A_CoreAvoidKeptGA4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Core-Surface Coverage & Balanced `thinNormal` Cap Extension
(`OAI_SwarmP1BDirect_Step3_FPlus_06A1_CoreSurfaceCover4D`)

Provides the three clean geometric building blocks for BKKPR Prop. 18.1 Step 1 Phase 1 (`T6₁` & `F_cont`):
1. **Section 1 — Universal `IsClopen` OAI Core-Surface Coverage (`fplus_extCollarStage_covers_oaiImage`)**:
   Shows that for any `SmoothModelSurfaceStage4D b` built by
   `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar` on an embedded OAI `FramedSurface r`,
   `Φ '' r.image ⊆ S.toThickened.coreSurface ∪ Φ '' (r.attachingBoundary.chart '' ({1 - ρ_base ≤ ‖z‖ ≤ 1} ×ˢ {0}))`.
2. **Section 2 — Generalized Thin-Torus Outlet Band Lemmas (`fplus_outlet_innerBand_mem_thinTorus` &
   `fplus_outlet_innerBand_disj_otherSide_thinCollar`)**:
   Handles arbitrary `|sgn| = 1` and `Close3AStageThinOf` normal scaling `ρ_tot ∈ (0, 1]`.
3. **Section 3 — Balanced-Preserving `thinNormal` Cap Extension (`fplus_extendBalancedCap_to_thinNormal`)**:
   Upgrades `step1_extendCap_to_thinNormal` via `SmoothCap4D.exists_collar_inj_half`,
   `SmoothCap4D.radZoom_signSum`, and `glueCapsIntoPuncturedBase4D_exact`, preserving `dp_open`,
   `transv`, `fin`, `nt`, and `discSelfInterSignSum orient C_ext.disc = discSelfInterSignSum orient C.disc`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Universal `IsClopen` OAI Core-Surface Coverage -/

section CoreSurfaceCoverage

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Every interior point of `S.toThickened.coreSurface` (outside `range b.map`) lies in the
4D open interior `S.toThickened.intSet`. -/
lemma fplus_coreSurface_diff_bdry_sub_intSet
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

private lemma fplus_circle_joinedIn {c : ℂ} {r : ℝ} (hr0 : 0 ≤ r) {z₁ z₂ : ℂ}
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
    have hpc : IsPathConnected (Set.range f) := by
      simpa [Set.image_univ] using isPathConnected_univ.image' hf_cont.continuousOn
    rwa [hf_rng] at hpc
  exact hS.joinedIn z₁ (mem_sphere_iff_norm.mpr hz₁) z₂ (mem_sphere_iff_norm.mpr hz₂)

private lemma fplus_puncturedOpenDisk_isPreconnected {g : ℕ} {R R_0 : ℝ}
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
    intro i
    have h1 := norm_sub_norm_le z (c i)
    linarith [hR0_in i]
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
      (fplus_circle_joinedIn hRm_pos.le (by simpa using hw_norm)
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
            (fplus_circle_joinedIn (hρ0 i₀).le hi₀_eq hz'_sph).mono (hSph_sub i₀)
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
  exact (show IsPathConnected U from isPathConnected_iff.mpr ⟨⟨z₀, hS_sub hz₀_sph⟩, fun x hx y hy =>
    (hJoin_all g x hx (by dsimp [remCnt]; exact (Finset.card_filter_le _ _).trans (by simp))).trans
      (hJoin_all g y hy (by dsimp [remCnt]; exact (Finset.card_filter_le _ _).trans (by simp))).symm⟩).isConnected.isPreconnected

private lemma fplus_torusPunctured2D_isPreconnected :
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
    have := isPathConnected_univ.image' hf_cont.continuousOn
    rwa [Set.image_univ, hf_surj] at this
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
                    continuous_toFun := Continuous.subtype_mk
                      (hrot_cont.comp (by fun_prop)) _
                    source' := Subtype.ext (by simp [ang, hu_eq])
                    target' := Subtype.ext (by simp [ang, hanti_rot, anti]) }, fun t => ?_⟩
          rw [hcos_eq u, hcos_eq]
          have hrot0 : (rotAngle2D (ang t) torusBaseE0) 0 = Real.cos (ang t) := by
            simp [rotAngle2D, torusBaseE0]
          have hu0 : u.1 0 = Real.cos α₀ := by
            rw [← hu_eq]; simp [rotAngle2D, torusBaseE0]
          dsimp only [Path.coe_mk_mk]
          rw [hrot0, hu0]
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
  exact (show IsPathConnected torusPunctured2D from isPathConnected_iff.mpr ⟨⟨(anti, anti), hbase_mem⟩,
    fun x hx y hy => (hjoin x hx).trans (hjoin y hy).symm⟩).isConnected.isPreconnected

private lemma fplus_oaiPuncturedSurface_isPreconnected
    (r : FramedSurface) {η ρ_base : ℝ} (_hη0 : 0 < η) (hη1 : η < 1 / 2)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hρ0 : 0 < ρ_base) (hρ_η : ρ_base < η / 2) :
    IsPreconnected
      (r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
        ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus) := by
  classical
  let C := r.sites
  have : Fintype C.sites := C.finite.fintype
  let g := Fintype.card C.sites
  let e : Fin g ≃ C.sites := (Fintype.equivFin C.sites).symm
  let U_pl : Set ℂ := Metric.ball (0 : ℂ) (1 - ρ_base) \ ⋃ i : Fin g, Metric.ball (e i).1.center (e i).1.radius
  have hUpl_eq : C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base) = U_pl := by
    ext z
    constructor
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
      apply hnot; rw [mem_iUnion]
      refine ⟨e.symm ⟨p, hp⟩, ?_⟩
      rw [Equiv.apply_symm_apply, mem_ball, dist_eq_norm]
      have hinv : p.inverse.parametrize z = (p.radius⁻¹ : ℝ) • (z - p.center) := by
        change (-(p.radius⁻¹)) • p.center + p.radius⁻¹ • z = _; rw [neg_smul, smul_sub]; abel
      rw [hinv, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr p.radius_pos.le),
        ← div_eq_inv_mul, div_lt_one p.radius_pos] at hmem
      exact hmem
  have hUpl_pc : IsPreconnected U_pl := by
    refine fplus_puncturedOpenDisk_isPreconnected (R := 1 - ρ_base) (R_0 := 1 - η)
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
      ext t; simp only [mem_image]
      constructor
      · intro ht
        exact ⟨h_tor t, (oaiTorusBridge_A9_mem_puncturedTorus_iff t).mp ht, h_tor.symm_apply_apply t⟩
      · rintro ⟨q, hq, rfl⟩
        exact (oaiTorusBridge_A9_mem_puncturedTorus_iff _).mpr (by
          change h_tor (h_tor.symm q) ∈ torusPunctured2D; rwa [h_tor.apply_symm_apply])
    rw [heq]
    exact fplus_torusPunctured2D_isPreconnected.image _ h_tor.symm.continuous.continuousOn
  have hTor_pc : ∀ p ∈ C.sites, IsPreconnected (C.torusInclusion p '' puncturedTorus) := fun p hp =>
    hPtor_pc.image (C.torusInclusion p)
      ((C.diffeoOn_torusInclusion hp).cont.mono puncturedTorus_subset_chart)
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
      · subst hqp
        rw [hinv_z1, mem_ball_zero_iff, norm_one] at hmem; exact lt_irrefl _ hmem
      · have hdd_p : z₁ ∈ p.doubleDisk := by
          rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem, hinv_z1, norm_one]; norm_num
        have hdd_q : z₁ ∈ q.doubleDisk := by
          rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem]
          have := mem_ball_zero_iff.mp hmem; linarith
        exact Set.disjoint_left.mp (C.disjoint hp hq (Ne.symm hqp)) hdd_p hdd_q
    have hseam := C.seam_identification hp (unitCircle_subset_openSeamAnnulus h1_u)
    refine ⟨C.planeInclusion z₁, ⟨z₁, ⟨hz1_pd, mem_ball_zero_iff.mpr hz1_norm⟩, rfl⟩,
      ⟨diskInTorus (sphereInversion 1), diskInTorus_mem_of_circle (by simp [sphereInversion]), ?_⟩⟩
    exact hseam.symm
  have hS_ne : (C.planeInclusion '' (C.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base))).Nonempty := by
    by_cases hne : C.sites.Nonempty
    · obtain ⟨p, hp⟩ := hne; exact (hTor_meet p hp).mono inter_subset_left
    · refine ⟨C.planeInclusion 0, ⟨0, ⟨⟨mem_closedUnitDisk_iff.mpr (by simp), ?_⟩,
        mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩, rfl⟩⟩
      rw [HandleSites.puncturedPlane, C.remainingPlane_iff]
      intro p hp _; exact hne ⟨p, hp⟩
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
      · rcases hxT with hxA | hxP
        · exact Or.inl hxA
        · exact Or.inr (mem_biUnion p.2 hxP)
  rw [hcov_eq]
  refine isPreconnected_sUnion x₀ fam ?_ ?_
  · rintro T (rfl | ⟨p, -, rfl⟩)
    · exact hx₀
    · exact Or.inl hx₀
  · rintro T (rfl | ⟨p, -, rfl⟩)
    · exact hPl_pc
    · exact hPl_pc.union' (hTor_meet p.1 p.2) (hTor_pc p.1 p.2)

set_option maxHeartbeats 1600000 in
/-- **Universal `IsClopen` OAI Core-Surface Coverage (`fplus_extCollarStage_covers_oaiImage`)**:
For ANY `S : SmoothModelSurfaceStage4D b` produced by `p1bStep3A_oaiStage_to_smoothModelSurface_extCollar`
on an embedded OAI `FramedSurface r` with `0 < ρ_base < min ρ_max (η / 32)`, EVERY point of
`Φ '' r.image` outside the outer collar `{1 - ρ_base ≤ ‖z‖ ≤ 1} × {0}` lies in
**`S.toThickened.coreSurface`**! -/
theorem fplus_extCollarStage_covers_oaiImage
    {K : Set M}
    (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_cont : ContinuousOn Φ W)
    (hΦ_inj : InjOn Φ W) (hr_W : r.image ⊆ W)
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
  let S0_surf : Set r.sites.ambientSurface :=
    r.sites.planeInclusion '' (r.sites.puncturedDisk ∩ Metric.ball (0 : ℂ) (1 - ρ_base)) ∪
      ⋃ p ∈ r.sites.sites, r.sites.torusInclusion p '' puncturedTorus
  let S0_M : Set M := Φ '' (r.parametrization '' S0_surf)
  have hS0_sub : S0_surf ⊆ r.sites.surface :=
    union_subset (fun _ ⟨z, hz, hEq⟩ => hEq ▸ r.sites.plane_mem_surface hz.1)
      (iUnion₂_subset fun p hp => fun _ ⟨t, ht, hEq⟩ => hEq ▸ r.sites.torus_mem_surface hp t ht)
  have hS0M_pc : IsPreconnected S0_M := by
    have hcont1 : ContinuousOn r.parametrization S0_surf :=
      r.embeddingOn_parametrization.cont.mono hS0_sub
    have hcont2 : ContinuousOn Φ (r.parametrization '' S0_surf) :=
      hΦ_cont.mono (fun _ ⟨s, hs, hEq⟩ => hr_W ⟨s, hS0_sub hs, hEq⟩)
    exact ((fplus_oaiPuncturedSurface_isPreconnected r hη0 hη1 hη_sites hρ0 (by linarith)).image
      r.parametrization hcont1).image Φ hcont2
  have hδ8 : δ ≤ 1 / 8 := by linarith
  -- Key 1: `Disjoint (Set.range b.map) S0_M`.
  have hb_disj_S0M : Disjoint (Set.range b.map) S0_M := by
    rw [Set.disjoint_left]
    rintro y ⟨pa, rfl⟩ ⟨_, ⟨s, hs, rfl⟩, hEq⟩
    have hp1 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 pa.1))).1‖ = 1 := by
      rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp pa.2
    have hp2 : ‖(euc4ToEuc2Prod (TW (handleToEuc4 pa.1))).2‖ ≤ 1 := by
      rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp pa.1.2.2
    let z_tw : Euc4 := TW (handleToEuc4 pa.1)
    let u_tw : Euc2 := (euc4ToEuc2Prod z_tw).1
    let v_tw : Euc2 := (euc4ToEuc2Prod z_tw).2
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
    have hv0_le : |v_tw 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v_tw 0).trans hp2
    have hv1_le : |v_tw 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v_tw 1).trans hp2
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
      have h3 := norm_sub_norm_le q.1 p.center
      rw [hq1_norm] at h3
      nlinarith [hη_sites p hp, p.radius_pos]
    have hsrc1 := htube_sub (show (r.sites.planeInclusion q.1, q.2) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by linarith)⟩)
    have hsrc2 := htube_sub (show (s, (0 : ℂ)) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (hS0_sub hs), mem_ball_self hρt_pos⟩)
    have hbe := hb_eq pa
    rw [r.attachingBoundary_eq] at hbe
    have hch := hΦ_inj hsrc1.2 hsrc2.2 (hbe.symm.trans hEq.symm)
    have hpair := e_r.injOn hsrc1.1 hsrc2.1 (by rw [congrFun he_eq, congrFun he_eq]; exact hch)
    have hs_eq : r.sites.planeInclusion q.1 = s := congrArg Prod.fst hpair
    have hq2_zero : q.2 = 0 := congrArg Prod.snd hpair
    have hv1_zero : v_tw 1 = 0 := by
      have him : q.2.im = 0 := by rw [hq2_zero]; rfl
      exact (p1bStep3A_extPolarCollarMap_im_eq_zero_iff hη0 hδ0 hρ0 hΛ0 hΛ2 hsgn
        (by dsimp only [z_tw]; linarith [hp1]) (hv1_le.trans (by norm_num))).mp him
    have hq1_exact : ‖q.1‖ = 1 - ρ_base := by
      rw [hq1_norm, hv1_zero, zero_div, Real.cos_zero, mul_one]
    rcases hs with ⟨z, ⟨hz_pd, hz_b⟩, rfl⟩ | htor_s
    · have hz_eq := (r.sites.diffeoOn_planeInclusion.injOn
        (r.sites.puncturedDisk_subset_chart hq_pd)
        (r.sites.puncturedDisk_subset_chart hz_pd)) hs_eq
      rw [← hz_eq] at hz_b
      linarith [mem_ball_zero_iff.mp hz_b, hq1_exact]
    · rcases mem_iUnion₂.mp htor_s with ⟨p, hp, ⟨t, ht, rfl⟩⟩
      obtain ⟨x, hx_u, hx_base, _⟩ := r.sites.exists_circle_coordinates hp hq_pd.2 ht hs_eq
      have h1 : ‖q.1‖ ≤ ‖p.center‖ + p.radius := by
        rw [hx_base, ScaledDisk.parametrize]
        calc ‖p.center + p.radius • x‖ ≤ ‖p.center‖ + ‖p.radius • x‖ := norm_add_le _ _
          _ = ‖p.center‖ + p.radius := by rw [norm_smul, Real.norm_of_nonneg p.radius_pos.le, mem_unitCircleSet.mp hx_u, mul_one]
      linarith [hη_sites p hp, p.radius_pos, hq1_exact]
  -- Key 2: `S.toThickened.thickening ∩ S0_M ⊆ S.toThickened.coreSurface`!
  have hThick_inter_core : S.toThickened.thickening ∩ S0_M ⊆ S.toThickened.coreSurface := by
    rintro y ⟨hyTh, _, ⟨s, hs, rfl⟩, hEq⟩
    have hsrc_s := htube_sub (show (s, (0 : ℂ)) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
      ⟨hU_sub (hS0_sub hs), mem_ball_self hρt_pos⟩)
    rw [S.thickening_eq] at hyTh
    rw [S.coreSurface_eq]
    rcases hyTh with ⟨_, ⟨p, hp_pb, rfl⟩, hby⟩ | htor
    · obtain ⟨u', _, hq_pd, hq_w, hbase_eq⟩ := hBase_desc p hp_pb
      let q := p1bStep3A_extPolarCollarMap η δ ρ_base Λ sgn (TW (handleToEuc4 (u', p.2)))
      have hsrc_q := htube_sub (show (r.sites.planeInclusion q.1, q.2) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
        ⟨hU_sub (r.sites.plane_mem_surface hq_pd), mem_ball_zero_iff.mpr (by linarith)⟩)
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
            (by
              rw [hTW_norm]
              have hu1 : ‖(u' : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u'.2
              simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith) (hv1_bd.trans (by norm_num))
          rw [hTW_snd] at him_iff
          exact him_iff.mp him
        ext i; fin_cases i <;> assumption
      exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp_pb, hv0⟩, rfl⟩, hby⟩
    · rcases mem_iUnion.mp htor with ⟨j, z, hz_mpt, hzy⟩
      obtain ⟨s_t, t, ht_pt, hw_le, htor_eq⟩ := hTor_desc j z hz_mpt
      let w : ℂ := ⟨(ρ_base / 8) * (torusThickInvV z) 0, sgn * ((ρ_base / 8) * (torusThickInvV z) 1)⟩
      have hsrc_w := htube_sub (show (r.sites.torusInclusion s_t.1 t, w) ∈ U_surf ×ˢ Metric.ball (0 : ℂ) ρ_tube from
        ⟨hU_sub (r.sites.torus_mem_surface s_t.2 t ht_pt), mem_ball_zero_iff.mpr (by linarith)⟩)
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
  -- Key 3: `S.toThickened.coreSurface ∩ S0_M` is non-empty!
  have hCore_meet_S0M : (S.toThickened.coreSurface ∩ S0_M).Nonempty := by
    let j0 : Fin S.toThickened.genus := ⟨0, S.genus_pos⟩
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
  -- Key 4: `IsPreconnected S0_M` + clopen (`S.toThickened.intSet` vs `S.toThickened.coreSurfaceᶜ`) forces `S0_M ⊆ S.toThickened.coreSurface`!
  have hS0M_sub_core : S0_M ⊆ S.toThickened.coreSurface := by
    by_contra hnot
    rw [not_subset] at hnot
    obtain ⟨y_out, hy_out_S0, hy_out_nC⟩ := hnot
    have hcov : S0_M ⊆ S.toThickened.intSet ∪ S.toThickened.coreSurfaceᶜ := fun y hy => by
      by_cases hyC : y ∈ S.toThickened.coreSurface
      · exact Or.inl (fplus_coreSurface_diff_bdry_sub_intSet S ⟨hyC, fun hb => Set.disjoint_left.mp hb_disj_S0M hb hy⟩)
      · exact Or.inr hyC
    have hne1 : (S0_M ∩ S.toThickened.intSet).Nonempty := by
      obtain ⟨y, hyC, hyS0⟩ := hCore_meet_S0M
      exact ⟨y, hyS0, fplus_coreSurface_diff_bdry_sub_intSet S ⟨hyC, fun hb => Set.disjoint_left.mp hb_disj_S0M hb hyS0⟩⟩
    have hne2 : (S0_M ∩ S.toThickened.coreSurfaceᶜ).Nonempty := ⟨y_out, hy_out_S0, hy_out_nC⟩
    obtain ⟨y, hyS0, hyInt, hynC⟩ :=
      hS0M_pc S.toThickened.intSet S.toThickened.coreSurfaceᶜ
        S.toThickened.isOpen_intSet S.toThickened.isCompact_coreSurface.isClosed.isOpen_compl
        hcov hne1 hne2
    exact hynC (hThick_inter_core ⟨S.toThickened.intSet_subset hyInt, hyS0⟩)
  -- Conclude: every point of `Φ '' r.image` either lies in `S0_M ⊆ coreSurface` or in the outer collar `{1 - ρ_base ≤ ‖z‖ ≤ 1}`!
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rcases r.sites.mem_surface_iff.mp hs with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
  · by_cases hlt : ‖z‖ < 1 - ρ_base
    · exact Or.inl (hS0M_sub_core ⟨_, ⟨_, Or.inl ⟨z, ⟨hz_pd, mem_ball_zero_iff.mpr hlt⟩, rfl⟩, rfl⟩, rfl⟩)
    · push Not at hlt
      exact Or.inr ⟨r.attachingBoundary.chart (z, 0),
        ⟨(z, 0), ⟨⟨hlt, mem_closedUnitDisk_iff.mp hz_pd.1⟩, rfl⟩, rfl⟩,
        by rw [r.attachingBoundary_eq]; rfl⟩
  · exact Or.inl (hS0M_sub_core ⟨_, ⟨_, Or.inr (mem_biUnion hp ⟨t, ht, rfl⟩), rfl⟩, rfl⟩)

end CoreSurfaceCoverage

/-! ## Section 2 — Generalized Thin-Torus Outlet Band Lemmas -/

section ThinTorusOutletBand

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Inner band `{1 - ρ_tot * ρ_tor ≤ ‖z‖ ≤ 1}` of `f.outletCoordinates (z, 0)` lies inside
`p1bStep3_oaiTorusPinchedMapSigned (2π ρ_tor) ρ_tor sgn '' (torusNormalScale ρ_tot '' modelPuncturedTorus4D)`
for ANY `|sgn| = 1` and `ρ_tot ∈ (0, 1]`! -/
lemma fplus_outlet_innerBand_mem_thinPinched
    {ρ_tor ρ_tot sgn : ℝ} (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρtot0 : 0 < ρ_tot) (hρtot1 : ρ_tot ≤ 1)
    (f : TorusFactor) {z : ℂ} (hz_lo : 1 - ρ_tot * ρ_tor ≤ ‖z‖) (hz_hi : ‖z‖ ≤ 1) :
    ∃ z_m : Euc4, z_m ∈ modelPuncturedTorus4D ∧
      f.outletCoordinates (z, 0) =
        p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn (torusNormalScale ρ_tot z_m) ∧
      (torusThickInvV z_m) 0 = (if f = .first then 1 else -1) * ((1 - ‖z‖) / (ρ_tot * ρ_tor)) := by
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
      rw [euc2_norm_sq_expand]
      simp [torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    linarith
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
    have hsc := torusNormalScale_torusThickMap (ρ := ρ_tot) hdir_norm norm_torusAntiE0 (mem_closedBall_zero_iff.mp v.2)
    have hinv := torusThickInv_leftInverse hdir_norm norm_torusAntiE0 (mem_closedBall_zero_iff.mp v.2)
    refine ⟨torusThickMap dir.1 anti.1 v.1, ⟨((dir, anti), v), ⟨hq_mem, trivial⟩, rfl⟩, ?_, ?_⟩
    · rw [hsc]
      have hv0 : |(ρ_tot • v.1) 0| < 2 := by
        change |ρ_tot * (t_v * 1)| < 2; rw [mul_one, abs_of_nonneg (mul_nonneg hρtot0.le htv_lo)]; nlinarith
      have hv1 : |(ρ_tot • v.1) 1| < 2 := by change |ρ_tot * (t_v * 0)| < 2; simp
      rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide hdir_norm norm_torusAntiE0 hv0 hv1, hu_eq, hanti_eq]
      unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
      dsimp only [id_eq]
      refine Prod.ext rfl (Complex.ext ?_ ?_)
      · simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, euc2ToComplex_A9, toComplex_re, Complex.zero_im, v, PiLp.smul_apply,
          smul_eq_mul, torusBaseE0, Matrix.cons_val_zero, mul_one, zero_mul, sub_zero,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [t_v]; field_simp [hρ0.ne', hρtot0.ne']
      · simp [p1bStep3_normalSign, euc2ToComplex_A9, v, torusBaseE0, toComplex]
    · rw [hinv.2.2]; simp [v, torusBaseE0, t_v]
  · let v : ClosedD2 := ⟨t_v • torusAntiE0, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg htv_lo, norm_torusAntiE0, mul_one]; exact htv_hi)⟩
    have hq_mem : (anti, dir) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖dir.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖dir.1 - torusBaseE0‖]
    have hsc := torusNormalScale_torusThickMap (ρ := ρ_tot) norm_torusAntiE0 hdir_norm (mem_closedBall_zero_iff.mp v.2)
    have hinv := torusThickInv_leftInverse norm_torusAntiE0 hdir_norm (mem_closedBall_zero_iff.mp v.2)
    refine ⟨torusThickMap anti.1 dir.1 v.1, ⟨((anti, dir), v), ⟨hq_mem, trivial⟩, rfl⟩, ?_, ?_⟩
    · rw [hsc]
      have hv0 : |(ρ_tot • v.1) 0| < 2 := by
        change |ρ_tot * (t_v * (-1))| < 2
        rw [mul_neg_one, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hρtot0.le htv_lo)]; nlinarith
      have hv1 : |(ρ_tot • v.1) 1| < 2 := by change |ρ_tot * (t_v * 0)| < 2; simp
      rw [p1bStep3_sub1E_oaiTorusPinchedSigned_wide norm_torusAntiE0 hdir_norm hv0 hv1, hu_eq, hanti_eq]
      unfold TorusFactor.outletCoordinates TorusFactor.permute TorusFactor.signedDistance
      dsimp only [Prod.swap]
      refine Prod.ext rfl (Complex.ext ?_ ?_)
      · simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, euc2ToComplex_A9, toComplex_re, Complex.zero_im, v, PiLp.smul_apply,
          smul_eq_mul, torusAntiE0, Matrix.cons_val_zero, mul_neg_one, zero_mul, sub_zero,
          LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        dsimp only [t_v]; field_simp [hρ0.ne', hρtot0.ne']
      · simp [p1bStep3_normalSign, euc2ToComplex_A9, v, torusAntiE0, toComplex]
    · rw [hinv.2.2]; simp [v, torusAntiE0, t_v]

/-- Generalized thin-torus inner band inclusion: for `Close3AStageThinOf S_orig S_cur ρ_tot` matching
`p1bStep3_oaiTorusPinchedMapSigned (2π ρ_tor) ρ_tor sgn`, the band `{1 - ρ_tot * ρ_tor ≤ ‖z‖ ≤ 1} × {0}`
of `r.chart (r.sites.outletChart p_site f 1 (z, 0))` lies inside `S_cur.torusMap (j.cast _) '' modelPuncturedTorus4D`! -/
lemma fplus_outlet_innerBand_mem_thinTorus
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
    ∃ z_m : Euc4, z_m ∈ modelPuncturedTorus4D ∧
      Φ (r.chart (r.sites.outletChart p_site f 1 (z, 0))) =
        S_cur.torusMap (j.cast hThin.hgen.symm) z_m ∧
      (torusThickInvV z_m) 0 = (if f = .first then 1 else -1) * ((1 - ‖z‖) / (ρ_tot * ρ_tor)) := by
  obtain ⟨z_m, hzm_mpt, hzm_eq, hv0⟩ :=
    fplus_outlet_innerBand_mem_thinPinched hρ0 hρ_le hThin.hρ0 hThin.hρ1 f hz_lo hz_hi
  refine ⟨z_m, hzm_mpt, ?_, hv0⟩
  rw [hThin.htorus j hzm_mpt, hTor, ← hzm_eq]
  simp only [HandleSites.outletChart, Function.comp_apply, rotateNormal_one]; rfl

/-- Opposite-side thin collar disjointness: on the same Stage-5 handle `j`, the `{1 - ρ_tot * ρ_tor ≤ ‖z‖ ≤ 1} × {0}`
band of `side` is 100% disjoint from `S_cur.torusMap j' '' (thinCollarModel4D ρ (!side) '' band)`! -/
lemma fplus_outlet_innerBand_disj_otherSide_thinCollar
    {K : Set M} {b_S : FramedDiskBoundary M K}
    {S_orig S_cur : SmoothModelSurfaceStage4D b_S} {ρ_tot : ℝ}
    (hThin : Close3AStageThinOf S_orig S_cur ρ_tot)
    (j : Fin S_orig.toThickened.genus)
    (r : FramedSurface) (p_site : ScaledDisk) {Φ : complexTwoSpace → M}
    {ρ_tor sgn ρ : ℝ} (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hTor : ∀ z : Euc4, S_orig.torusMap j z =
      Φ (r.chart (Prod.map (r.sites.torusInclusion p_site) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor sgn z))))
    (side : Bool) :
    Disjoint
      (Φ '' (r.chart '' (r.sites.outletChart p_site (if side then .second else .first) 1 ''
        ({z : ℂ | 1 - ρ_tot * ρ_tor ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))))
      (S_cur.torusMap (j.cast hThin.hgen.symm) '' (thinCollarModel4D ρ (!side) ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨_, ⟨⟨z, w0⟩, ⟨⟨hz_lo, hz_hi⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨w, ⟨hw1, hw2, hwv⟩, rfl⟩, hEq⟩
  obtain ⟨z_m, hzm_mpt, hzm_eq, hv0_m⟩ :=
    fplus_outlet_innerBand_mem_thinTorus hThin j r p_site hρ0 hρ_le hTor
      (if side then .second else .first) hz_lo hz_hi
  have htc_mpt := thinCollarModel4D_mem_torus hρ_pos hρ_lt1 (!side) hw1 hw2 hwv
  have hz_eq := S_cur.injOn_torus (j.cast hThin.hgen.symm) hzm_mpt htc_mpt (hzm_eq.symm.trans hEq.symm)
  have hinv := thinCollarModel4D_invCoords hρ_lt1 (!side) (thinCollarDom_of_band hρ_pos hρ_lt1 hw1 hw2 hwv)
  have hv0_eq : (torusThickInvV z_m) 0 = (torusThickInvV (thinCollarModel4D ρ (!side) w)) 0 :=
    congrArg (fun x : Euc4 => (torusThickInvV x) 0) hz_eq
  rw [hv0_m, hinv.2.2.2.2.2] at hv0_eq
  have hcos_pos : 0 < Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod w).2 1) := by
    have hv1 : |(euc4ToEuc2Prod w).2 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod w).2 1).trans hwv
    have hbd : |(1 / 8 : ℝ) * (euc4ToEuc2Prod w).2 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (euc4ToEuc2Prod w).2 1)
    have hsq : ((1 / 8 : ℝ) * (euc4ToEuc2Prod w).2 1) ^ 2 ≤ (1 / 8) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (euc4ToEuc2Prod w).2 1)]
    linarith
  have hfrac_nn : 0 ≤ (1 - ‖z‖) / (ρ_tot * ρ_tor) := div_nonneg (by linarith) (mul_pos hThin.hρ0 hρ0).le
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_mul, PiLp.smul_apply, smul_eq_mul,
      rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at hv0_eq
    nlinarith [hinv.1]
  · simp only [↓reduceIte, reduceCtorEq, Bool.not_true, neg_mul, one_mul, PiLp.smul_apply, smul_eq_mul,
      rotAngle2D_torusBaseE0, Matrix.cons_val_zero] at hv0_eq
    nlinarith [hinv.1]

end ThinTorusOutletBand

/-! ## Section 3 — Balanced-Preserving `thinNormal` Cap Extension -/

section BalancedThinNormalCapExt

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma fplus_subCap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {η : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (u : Euc2) :
    discCoreMap4D (C.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).disc u =
      discCoreMap4D C.disc u := by
  change C.disc.extMap (euc2ProdToEuc4 (u, WithLp.toLp 2 ![η * (0 : Euc2) 0, Real.sin 0 + η * (0 : Euc2) 1])) =
    C.disc.extMap (euc2ProdToEuc4 (u, 0))
  congr 2; exact Prod.ext rfl (by ext i; fin_cases i <;> simp [Real.sin_zero])

private lemma fplus_exists_pinch_eta
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_core : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧
      Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_cl := by
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S_B.torusMap l ∘ thinCollarModel4D ρ side)
      (thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l) :=
    (S_B.contMDiffOn_torusMap l).comp ((thinCollarModel4D_contDiffOn ρ side).mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  let U_dom : Set Euc4 := thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l
  have hUdom_open : IsOpen U_dom :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage (isOpen_thinCollarDom ρ) (S_B.isOpen_torusOpenDom l)
  let U_ok : Set Euc4 := U_dom ∩ (S_B.torusMap l ∘ thinCollarModel4D ρ side) ⁻¹' A_clᶜ
  have hUok_open : IsOpen U_ok := hF_cd.continuousOn.isOpen_inter_preimage hUdom_open hA_closed.isOpen_compl
  let K_core : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}
  have hKcore_cl : IsClosed K_core :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
  have hKcore_cpt : IsCompact K_core :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKcore_cl fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
        have h2 : (euc4ToEuc2Prod z).2 0 = 0 ∧ (euc4ToEuc2Prod z).2 1 = 0 := by rw [hz.2.2]; exact ⟨rfl, rfl⟩
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] at h2 ⊢; rw [h2.1, h2.2]; ring
      nlinarith only [hsq, hz.1, hz.2.1, norm_nonneg z]
  have hKcore_sub : K_core ⊆ U_ok := fun z hz => by
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by rw [hz.2.2, norm_zero]; norm_num
    refine ⟨⟨thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hw,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hw)⟩, ?_⟩
    exact Set.disjoint_left.mp hA_disj_core ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUok_open hKcore_sub
  refine ⟨min (1 / 32) (r_c / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, hw⟩, rfl⟩, rfl⟩ hA
  let z0 : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
  have hz0_mem : z0 ∈ K_core := ⟨by simpa [z0] using h1, by simpa [z0] using h2, by simp [z0]⟩
  have hdist : dist z z0 < r_c := by
    rw [dist_eq_norm]
    have hsq : ‖z - z0‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp [z0, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ r_c / 2 := hw.trans (min_le_right _ _)
    nlinarith only [hsq, hle, hrc_pos, norm_nonneg (z - z0), norm_nonneg (euc4ToEuc2Prod z).2]
  exact (hrc_sub (Metric.mem_thickening_iff.mpr ⟨z0, hz0_mem, hdist⟩)).2 hA

private lemma fplus_subCap_signSum {K : Set M} {b : FramedDiskBoundary M K}
    (orient : SmoothOrientation4D M) (C : SmoothCap4D b) {η : ℝ} (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) :
    discSelfInterSignSum orient (C.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).disc =
      discSelfInterSignSum orient C.disc := by
  have heq : discCoreMap4D (C.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).disc =
      discCoreMap4D C.disc := funext (fplus_subCap_core_eq C hη0 hη32)
  unfold discSelfInterSignSum selfInterSignSum4D
  have heq' : (fun x : Euc2 => (C.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).disc.extMap (euc2ProdToEuc4 (x, 0))) =
      (fun x : Euc2 => C.disc.extMap (euc2ProdToEuc4 (x, 0))) := heq
  rw [heq']

set_option maxHeartbeats 3200000 in
/-- **Balanced-Preserving `thinNormal` Cap Extension (`fplus_extendBalancedCap_to_thinNormal`)**:
Extends any balanced, self-transverse, finite-DP, triple-free `SmoothCap4D` `C` on
`S_B.toThickened.basis{A,B} l` across `pinchThinCollar4D` onto `S_thin := S_B.thinNormal ρ ...`,
staying 100% disjoint from `A_cl` and `S_thin.toThickened.thickening` (on `OpenD2`), while
preserving `dp_open`, `transv`, `fin`, `nt`, and **`discSelfInterSignSum orient C_ext.disc = discSelfInterSignSum orient C.disc`**! -/
theorem fplus_extendBalancedCap_to_thinNormal
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {δ_col ρ : ℝ} (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8) (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (C : SmoothCap4D (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l))
    (hC_disj_SB : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S_B.toThickened.thickening)
    (hC_dp_open : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1)
    (hC_transv : ∀ u v : ClosedD2, u ≠ v → C.disc.core u = C.disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hC_nt : ∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w →
      C.disc.core u = C.disc.core v → C.disc.core u ≠ C.disc.core w)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_Ccore : Disjoint (Set.range C.disc.core) A_cl)
    (hA_disj_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_cl)
    (hA_disj_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl)
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : Set.range (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_A : Disjoint V_seam A_cl) :
    let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
      (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
    let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
    ∃ C_ext : SmoothCap4D b_thin,
      Set.range C_ext.disc.framing ⊆
        Set.range C.disc.framing ∪
          (S_B.torusMap l '' (thinCollarModel4D ρ side ''
            {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
          V_seam ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_thin.toThickened.thickening ∧
      Disjoint (Set.range C_ext.disc.framing) A_cl ∧
      (∀ u v : ClosedD2, u ≠ v → C_ext.disc.core u = C_ext.disc.core v →
        ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1) ∧
      (∀ u v : ClosedD2, u ≠ v → C_ext.disc.core u = C_ext.disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D C_ext.disc) (discCoreMap4D C_ext.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_ext.disc.core p.1 = C_ext.disc.core p.2}.Finite ∧
      (∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w →
        C_ext.disc.core u = C_ext.disc.core v → C_ext.disc.core u ≠ C_ext.disc.core w) ∧
      discSelfInterSignSum orient C_ext.disc = discSelfInterSignSum orient C.disc := by
  classical
  have hρ_lt1 : ρ < 1 := by linarith
  let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
    (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
    (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
  let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
  -- Step 1: Radial-zoom `C` so `C_rz := C.radZoom ha` is collar-injective on `{1/2 ≤ ‖p.1‖}`!
  obtain ⟨a_rz, ha_rz, hCrz_col_inj, hCrz_tr, hCrz_fin, hCrz_nt⟩ :=
    C.exists_collar_inj_half orient hC_transv hC_fin hC_nt
  let C_rz := C.radZoom ha_rz
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite := by
    refine (hC_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
  have hCrz_signSum : discSelfInterSignSum orient C_rz.disc = discSelfInterSignSum orient C.disc :=
    C.radZoom_signSum orient ha_rz hC_ord_fin
  have hCrz_core_rng : Set.range C_rz.disc.core = Set.range C.disc.core := by
    ext m; constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨v, rfl⟩
      have hv1 : ‖(v : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      have hv_dom : (a_rz - 1) * ‖(v : Euc2)‖ ^ 2 < a_rz := by
        have hsq : ‖(v : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v : Euc2)]
        nlinarith
      let u := radZoomInv2D a_rz v.1
      have hfu : radZoom2D a_rz u = v.1 := radZoom2D_rightInv ha_rz hv_dom
      have hu1 : ‖u‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha_rz u).mp (hfu.symm ▸ hv1)
      exact ⟨⟨u, mem_closedBall_zero_iff.mpr hu1⟩, by
        change C.disc.core ⟨radZoom2D a_rz u, _⟩ = C.disc.core v; congr 1; exact Subtype.ext hfu⟩
  have hCrz_dp_open : ∀ u v : ClosedD2, u ≠ v → C_rz.disc.core u = C_rz.disc.core v →
      ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1 := by
    intro u v huv hEq
    have h1 := hC_dp_open ⟨radZoom2D a_rz u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_rz u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
      ⟨radZoom2D a_rz v.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_rz v.1).mpr (mem_closedBall_zero_iff.mp v.2))⟩
      (fun h => huv (Subtype.ext (by
        have h2 := congrArg (radZoomInv2D a_rz) (congrArg Subtype.val h)
        rwa [radZoom2D_leftInv ha_rz, radZoom2D_leftInv ha_rz] at h2))) hEq
    exact ⟨(radZoom2D_norm_lt_one_iff ha_rz u.1).mp h1.1, (radZoom2D_norm_lt_one_iff ha_rz v.1).mp h1.2⟩
  -- Step 2: Choose `η ∈ (0, 1/32]` so BOTH `C_sub := C_rz.subCap 0 η` AND the `η`-pinched collar avoid `A_cl`!
  obtain ⟨η₁, hη1_pos, hη1_32, hη1_disj⟩ := fplus_exists_pinch_eta S_B l side hρ0 hρ_lt1 A_cl hA_closed hA_disj_colCore
  have hC_sub_clear : ∃ (η₂ : ℝ) (hη2_0 : 0 < η₂) (hη2_32 : η₂ ≤ 1 / 32),
      Disjoint (Set.range (C_rz.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη2_0 hη2_32).disc.framing) A_cl := by
    let U_c : Set Euc4 := C_rz.disc.extMap ⁻¹' A_clᶜ
    have hUc_open : IsOpen U_c := hA_closed.isOpen_compl.preimage C_rz.disc.contMDiff_extMap.continuous
    let K_0 : Set Euc4 := handleToEuc4 '' {p : StandardHandle | (p.2 : Euc2) = 0}
    have hK0_cpt : IsCompact K_0 := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
        isEmbedding_handleToEuc4.continuous
    have hK0_sub : K_0 ⊆ U_c := by
      rintro _ ⟨p, hp0, rfl⟩; change C_rz.disc.extMap (handleToEuc4 p) ∉ A_cl
      rw [C_rz.disc.extMap_eq]
      have hA_rz : Disjoint (Set.range C_rz.disc.core) A_cl := hCrz_core_rng.symm ▸ hA_disj_Ccore
      exact Set.disjoint_left.mp hA_rz ⟨p.1, by
        change C_rz.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = C_rz.disc.framing p
        congr 1; exact Prod.ext rfl (Subtype.ext hp0.symm)⟩
    obtain ⟨r_0, hr0_pos, hr0_sub⟩ := hK0_cpt.exists_thickening_subset_open hUc_open hK0_sub
    refine ⟨min (1 / 32) (r_0 / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hA
    let q0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    let η₂ := min (1 / 32) (r_0 / 2)
    have hdist : dist (euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1])) (handleToEuc4 q0) < r_0 := by
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1]) - handleToEuc4 q0‖ ^ 2 =
          η₂ ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 := by
        rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, handleToEuc4, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1,
          mkEuc4_apply_2, mkEuc4_apply_3, q0, PiLp.zero_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero, zero_add,
          sub_self, sub_zero, Real.norm_eq_abs, sq_abs]; ring
      have hle : η₂ ≤ r_0 / 2 := min_le_right _ _
      have hη2_nn : 0 ≤ η₂ := (lt_min (by norm_num) (by positivity)).le
      have hp2 : ‖(p.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
      nlinarith only [hsq, hle, hη2_nn, hp2, hr0_pos,
        norm_nonneg (euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1]) - handleToEuc4 q0)]
    let q_sub : StandardHandle :=
      (p.1, ⟨WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1], mem_closedBall_zero_iff.mpr (by
        have hsq : ‖(WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1] : Euc2)‖ ^ 2 = η₂ ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 := by
          rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [Real.sin_zero]; ring
        have hη2_le : η₂ ≤ 1 / 32 := min_le_left _ _
        have hη2_nn : 0 ≤ η₂ := (lt_min (by norm_num) (by positivity)).le
        have hp2 : ‖(p.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
        nlinarith [hsq, hp2, hη2_le, hη2_nn, norm_nonneg (WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1] : Euc2)])⟩)
    change C_rz.disc.framing q_sub ∈ A_cl at hA
    rw [← C_rz.disc.extMap_eq q_sub] at hA
    exact hr0_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨q0, rfl, rfl⟩, hdist⟩) hA
  obtain ⟨η₂, hη2_pos, _, hη2_disj⟩ := hC_sub_clear
  let η : ℝ := min η₁ η₂
  have hη0 : 0 < η := lt_min hη1_pos hη2_pos
  have hη32 : η ≤ 1 / 32 := (min_le_left _ _).trans hη1_32
  have hη1 : η ≤ 1 := by linarith
  let δ_p : ℝ := min (1 / 16) (ρ / 4)
  have hδp0 : 0 < δ_p := lt_min (by norm_num) (by positivity)
  have hδp4 : δ_p ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  -- Step 3: Set up `F_col := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side` and `C_sub := C_rz.subCap 0 η`!
  let F_col : Euc4 → M := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side
  let U_pre : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ pinchPre4D η δ_p ⁻¹' thinCollarDom ρ
  have hUpre_open : IsOpen U_pre :=
    (contDiffOn_pinchPre4D η δ_p).continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) (isOpen_thinCollarDom ρ)
  let U_col : Set Euc4 := U_pre ∩ pinchThinCollar4D ρ η δ_p side ⁻¹' S_B.torusOpenDom l
  have hPtc_cd : ContDiffOn ℝ ∞ (pinchThinCollar4D ρ η δ_p side) U_pre :=
    (thinCollarModel4D_contDiffOn ρ side).comp ((contDiffOn_pinchPre4D η δ_p).mono inter_subset_left) fun _ hz => hz.2
  have hUcol_open : IsOpen U_col :=
    hPtc_cd.continuousOn.isOpen_inter_preimage hUpre_open (S_B.isOpen_torusOpenDom l)
  have hFcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_col U_col :=
    (S_B.contMDiffOn_torusMap l).comp (hPtc_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFcol_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_col z) ∘ F_col) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (pinchThinCollar4D ρ η δ_p side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_col z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (pinchThinCollar4D ρ η δ_p side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds hz.2))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (thinCollarModel4D ρ side (pinchPre4D η δ_p z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hM_diff := ((thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz.1.2)).differentiableAt (by simp)
    have hP_diff := ((contDiffOn_pinchPre4D η δ_p).contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_col z) ∘ S_B.torusMap l) ∘ (thinCollarModel4D ρ side ∘ pinchPre4D η δ_p)) z)
    rw [fderiv_comp z hT_diff (hM_diff.comp z hP_diff), fderiv_comp z hM_diff hP_diff]
    exact (S_B.bij_fderiv_torusMap l _ hz.2).comp ((thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1.2).comp
      (pinchPre4D_bijective_fderiv hη0 hη1 hz.1.1))
  let c : Fin 1 → Euc2 := fun _ => 0
  let r : Fin 1 → ℝ := fun _ => 1 / 2
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 1, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP_pre_bd : ∀ p ∈ P_base,
      1 ≤ ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hnz : (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith
    rw [pinchPre4D_norm_fst hnz]
    refine ⟨by simp [handleToEuc4]; linarith, by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2], ?_⟩
    unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
    have hbd := step1_collarFixedThinScalar_bounds (δ := δ_p) hη1 (euc4ToEuc2Prod (handleToEuc4 p)).1
    rw [abs_of_pos (by linarith [hbd.1, hη0])]
    have hp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    nlinarith [hbd.2, hp2, norm_nonneg (euc4ToEuc2Prod (handleToEuc4 p)).2]
  have hFcol_dom : handleToEuc4 '' P_base ⊆ U_col := by
    rintro _ ⟨p, hp, rfl⟩
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hb := hP_pre_bd p hp
    refine ⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith,
      thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2⟩,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2)⟩
  have hFcol_inj : Set.InjOn F_col (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hP_pre_bd p₁ hp₁; have hb₂ := hP_pre_bd p₂ hp₂
    have h1 := S_B.injOn_torus l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₂.1 hb₂.2.1 hb₂.2.2) hEq
    have h2 := thinCollarModel4D_injOn hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarDom_of_band hρ0 hρ_lt1 hb₂.1 hb₂.2.1 hb₂.2.2) h1
    have hnz₁ : (euc4ToEuc2Prod (handleToEuc4 p₁)).1 ≠ 0 := (hFcol_dom ⟨p₁, hp₁, rfl⟩).1.1
    have hnz₂ : (euc4ToEuc2Prod (handleToEuc4 p₂)).1 ≠ 0 := (hFcol_dom ⟨p₂, hp₂, rfl⟩).1.1
    have h3 := congrArg (pinchPreInv4D η δ_p) h2
    rwa [pinchPre4D_leftInv hη0 hη1 hnz₁, pinchPre4D_leftInv hη0 hη1 hnz₂] at h3
  have hFcol_disj_A : Disjoint (F_col '' (handleToEuc4 '' P_base)) A_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hA
    have hb := hP_pre_bd p hp
    by_cases hhi : 1 - 2 * δ_p ≤ ‖(p.1 : Euc2)‖
    · have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
      have hinv := thinCollarModel4D_invCoords hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2)
      have hnv : ‖torusThickInvV (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p))‖ ≤ 2 * ρ := by
        unfold pinchThinCollar4D; rw [hinv.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hinv.1]
        have hrot1 : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2 1)
            (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
          cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        rw [hrot1, mul_one, pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
        have hδp_ρ : δ_p ≤ ρ / 4 := min_le_right _ _
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith
      exact Set.disjoint_left.mp hA_disj_2ρ ⟨_, ⟨hmem_tor, hnv⟩, rfl⟩ hA
    · push Not at hhi
      have hsc : step1_collarFixedThinScalar δ_p η (p.1 : Euc2) = η :=
        step1_collarFixedThinScalar_eq_rho hδp0 hδp4 hhi.le
      have hwη : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ η₁ := by
        unfold pinchPre4D; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        have hηle : η ≤ η₁ := min_le_left _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact Set.disjoint_left.mp hη1_disj ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hwη⟩, rfl⟩, rfl⟩ hA
  have hFcol_K : Disjoint (F_col '' (handleToEuc4 '' P_base)) K := by
    refine S_B.toThickened.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hFcol_b : ∀ p : attachingRegion, F_col (handleToEuc4 p.1) = b_thin.map p := fun p => by
    change S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p.1)) = _
    rw [pinchThinCollar4D_at_one hδp0 hδp4 side p]; cases side <;> rfl
  let C_sub := C_rz.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32
  have hCsub_disj_A : Disjoint (Set.range C_sub.disc.framing) A_cl := by
    refine hη2_disj.mono_left ?_
    rintro _ ⟨p, rfl⟩
    have hηle : η ≤ η₂ := min_le_right _ _
    let q : StandardHandle := (p.1, ⟨(η / η₂) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hη0 hη2_pos)]
      have hdiv : η / η₂ ≤ 1 := (div_le_one hη2_pos).mpr hηle
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)])⟩)
    refine ⟨q, ?_⟩
    change C_rz.disc.framing _ = C_rz.disc.framing _
    congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [q, Real.sin_zero] <;> field_simp [hη2_pos.ne']
  have hCsub_col_inj : ∀ p q : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc2)‖ →
      C_sub.disc.framing p = C_sub.disc.framing q → p = q := by
    intro p q hp hEq
    have hnorm_sub : ∀ w : ClosedD2, ‖(WithLp.toLp 2 ![η * w.1 0, Real.sin 0 + η * w.1 1] : Euc2)‖ ≤ 1 := fun w => by
      have hsq : ‖(WithLp.toLp 2 ![η * w.1 0, Real.sin 0 + η * w.1 1] : Euc2)‖ ^ 2 = η ^ 2 * ‖(w : Euc2)‖ ^ 2 := by
        rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [Real.sin_zero]; ring
      have hw2 : ‖(w : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp w.2, norm_nonneg (w : Euc2)]
      nlinarith [hsq, hw2, hη0, hη32, norm_nonneg (WithLp.toLp 2 ![η * w.1 0, Real.sin 0 + η * w.1 1] : Euc2)]
    let ps : StandardHandle := (p.1, ⟨WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1], mem_closedBall_zero_iff.mpr (hnorm_sub p.2)⟩)
    let qs : StandardHandle := (q.1, ⟨WithLp.toLp 2 ![η * q.2.1 0, Real.sin 0 + η * q.2.1 1], mem_closedBall_zero_iff.mpr (hnorm_sub q.2)⟩)
    have hEq' : (C.radZoom ha_rz).disc.framing ps = (C.radZoom ha_rz).disc.framing qs := hEq
    have hpair := hCrz_col_inj ps qs hp hEq'
    have hu : p.1 = q.1 := (Prod.mk.inj hpair).1
    have hv := (Prod.mk.inj hpair).2
    have hv0 : p.2.1 0 = q.2.1 0 :=
      mul_left_cancel₀ hη0.ne' (by simpa [Real.sin_zero] using congrArg (fun w : ClosedD2 => w.1 0) hv)
    have hv1 : p.2.1 1 = q.2.1 1 :=
      mul_left_cancel₀ hη0.ne' (by simpa [Real.sin_zero] using congrArg (fun w : ClosedD2 => w.1 1) hv)
    exact Prod.ext hu (Subtype.ext (by ext i; fin_cases i <;> assumption))
  have hCsub_match : ∀ (k : Fin 1) (p : attachingRegion),
      ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).map p =
      F_col (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun _ p => by
    change (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map _ =
      S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)))
    rw [pinchThinCollar4D_at_half hδp0 hδp4 hη0 hη32 side p]
    cases side <;> simp [S_B.basisA_eq, S_B.basisB_eq]
  -- Step 4: Glue `C_sub` onto `F_col` via `glueCapsIntoPuncturedBase4D_exact` inside `V_s := V_seam \ S_thin.toThickened.thickening`!
  let V_s : Set M := V_seam \ S_thin.toThickened.thickening
  have hVs_open : IsOpen V_s := hVseam_open.sdiff S_thin.toThickened.isCompact_thickening.isClosed
  have hOrig_disj_thin : Disjoint
      (Set.range (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map)
      S_thin.toThickened.thickening := by
    cases side
    · exact S_B.thinNormal_origBasisA_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
    · exact S_B.thinNormal_origBasisB_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
  have hbsub_sub_orig : Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
      (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).map ⊆
      Set.range (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hFcol_sub_SB : F_col '' (handleToEuc4 '' P_base) ⊆ S_B.toThickened.thickening := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hCsub_open_sub : C_sub.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rw [← C.radZoom_open_eq ha_rz]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1] : Euc2)‖ ^ 2 = η ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 := by
        rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [Real.sin_zero]; ring
      have hp2 : ‖(p.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
      nlinarith [hsq, hp2, hη0, hη32, norm_nonneg (WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1] : Euc2)])⟩), hp, rfl⟩
  obtain ⟨C_ext, _, _, _, _, hCext_rng, hCext_core_ev, hCext_noncore_inj⟩ :=
    glueCapsIntoPuncturedBase4D_exact (b := b_thin) (m := 1) c r (fun _ => by norm_num) (fun _ => by simp [c, r]; norm_num)
      (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
      F_col U_col hUcol_open hFcol_cd hFcol_bij hFcol_dom hFcol_inj hFcol_K hFcol_b
      (fun _ => (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32)
      hCsub_match (fun _ => C_sub) (fun _ => hC_disj_SB.mono hCsub_open_sub hFcol_sub_SB)
      (fun _ => hCsub_col_inj) (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
      (fun _ => V_s) (fun _ => hVs_open)
      (fun _ y hy => ⟨hVseam_bdy (hbsub_sub_orig hy), fun hTh => Set.disjoint_left.mp hOrig_disj_thin (hbsub_sub_orig hy) hTh⟩)
      (fun _ => hVseam_K.mono_left sdiff_subset)
      (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
      (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
  have hCsub_rng_sub : Set.range C_sub.disc.framing ⊆ Set.range C.disc.framing := by
    rw [← C.radZoom_range_eq ha_rz]; rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hFcol_sub_col : F_col '' (handleToEuc4 '' P_base) ⊆
      S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    exact ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hb.2.2⟩, rfl⟩, rfl⟩
  -- Step 5: Exact core bijection `u ↦ 2 • u` on `{‖u‖ < 1/4}` for all double points of `C_ext`!
  have hCore_ev2 : ∀ u : Euc2, ‖u‖ < 1 / 4 →
      discCoreMap4D C_ext.disc =ᶠ[𝓝 u] fun w : Euc2 => discCoreMap4D C_sub.disc ((2 : ℝ) • w) := fun u hu => by
    have hev4 := hCext_core_ev 0 (euc2ProdToEuc4 (u, 0))
      (by simp [c, r, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
      (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
    have hcont : Continuous (fun w : Euc2 => euc2ProdToEuc4 (w, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hev4] with w hw
    change C_ext.disc.extMap (euc2ProdToEuc4 (w, 0)) = C_sub.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • w, 0))
    rw [hw]; congr 1
    simp [affDisc4DInv, c, r, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCore_eq2 : ∀ (u : ClosedD2) (hu : ‖(u : Euc2)‖ < 1 / 4),
      C_ext.disc.core u = C_sub.disc.core ⟨(2 : ℝ) • u.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩ := fun u hu => by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
    exact (hCore_ev2 u.1 hu).self_of_nhds
  have hDP_lt_quarter : ∀ u v : ClosedD2, u ≠ v → C_ext.disc.core u = C_ext.disc.core v →
      ‖(u : Euc2)‖ < 1 / 4 ∧ ‖(v : Euc2)‖ < 1 / 4 := by
    intro u v huv hEq
    constructor
    · by_contra hge; push Not at hge
      have hp := hCext_noncore_inj (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        (v, ⟨0, mem_closedBall_self zero_le_one⟩) (fun _ => by simp [c, r]; linarith) hEq
      exact huv (Prod.mk.inj hp).1
    · by_contra hge; push Not at hge
      have hp := hCext_noncore_inj (v, ⟨0, mem_closedBall_self zero_le_one⟩)
        (u, ⟨0, mem_closedBall_self zero_le_one⟩) (fun _ => by simp [c, r]; linarith) hEq.symm
      exact huv (Prod.mk.inj hp).1.symm
  have hSign_eq2 : ∀ (u v : Euc2), ‖u‖ < 1 / 4 → ‖v‖ < 1 / 4 →
      discCoreMap4D C_ext.disc u = discCoreMap4D C_ext.disc v →
      manifoldTransverseSign4D orient (discCoreMap4D C_ext.disc) (discCoreMap4D C_ext.disc) u v =
        manifoldTransverseSign4D orient (discCoreMap4D C_sub.disc) (discCoreMap4D C_sub.disc) ((2 : ℝ) • u) ((2 : ℝ) • v) := by
    intro u v hu hv hEq
    let hL : Euc2 →L[ℝ] Euc2 := (2 : ℝ) • ContinuousLinearMap.id ℝ Euc2
    have hL_apply : ∀ w : Euc2, hL w = (2 : ℝ) • w := fun _ => rfl
    have hL_det_pos : 0 < LinearMap.det (fderiv ℝ (fun w : Euc2 => (2 : ℝ) • w) u).toLinearMap := by
      have hfd : fderiv ℝ (fun w : Euc2 => (2 : ℝ) • w) u = hL := hL.fderiv
      rw [hfd]; change 0 < LinearMap.det ((2 : ℝ) • LinearMap.id (R := ℝ) (M := Euc2))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; positivity
    have hL_det_pos_v : 0 < LinearMap.det (fderiv ℝ (fun w : Euc2 => (2 : ℝ) • w) v).toLinearMap := by
      have hfd : fderiv ℝ (fun w : Euc2 => (2 : ℝ) • w) v = hL := hL.fderiv
      rw [hfd]; change 0 < LinearMap.det ((2 : ℝ) • LinearMap.id (R := ℝ) (M := Euc2))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; positivity
    have hcs_diff : ∀ w : Euc2, DifferentiableAt ℝ
        (chartAt Euc4 (discCoreMap4D C_sub.disc w) ∘ discCoreMap4D C_sub.disc) w := fun w => by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_sub.disc) w :=
        C_sub.disc.contMDiff_extMap.contMDiffAt.comp w
          (ContDiff.contMDiff (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiffAt
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (discCoreMap4D C_sub.disc w)) (discCoreMap4D C_sub.disc w) :=
        contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp w hcd)).differentiableAt (by simp)
    have hEq_sub : discCoreMap4D C_sub.disc ((2 : ℝ) • u) = discCoreMap4D C_sub.disc ((2 : ℝ) • v) := by
      have h1 := (hCore_ev2 u hu).self_of_nhds
      have h2 := (hCore_ev2 v hv).self_of_nhds
      dsimp only at h1 h2; exact h1.symm.trans (hEq.trans h2)
    rw [manifoldTransverseSign4D_congr_nhds orient (hCore_ev2 u hu) (hCore_ev2 v hv)]
    have hdiff_2 : ∀ w : Euc2, DifferentiableAt ℝ (fun z : Euc2 => (2 : ℝ) • z) w := fun w => hL.differentiableAt
    change manifoldTransverseSign4D orient (discCoreMap4D C_sub.disc ∘ fun w : Euc2 => (2 : ℝ) • w)
        (discCoreMap4D C_sub.disc ∘ fun w : Euc2 => (2 : ℝ) • w) u v = _
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hcs_diff ((2 : ℝ) • u)) (hdiff_2 u) hL_det_pos.ne',
      ite_eq_left hL_det_pos, one_mul]
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (by rw [hEq_sub]; exact hcs_diff ((2 : ℝ) • v)) (hdiff_2 v) hL_det_pos_v.ne',
      ite_eq_left hL_det_pos_v, one_mul]
  have hCext_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_ext.disc.core p.1 = C_ext.disc.core p.2}.Finite := by
    let f : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨(1 / 2 : ℝ) • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.1.2])⟩,
       ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    refine (hCrz_fin.image f).subset ?_
    rintro ⟨u, v⟩ ⟨huv, hEq⟩
    obtain ⟨hu, hv⟩ := hDP_lt_quarter u v huv hEq
    let u2 : ClosedD2 := ⟨(2 : ℝ) • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    let v2 : ClosedD2 := ⟨(2 : ℝ) • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    refine ⟨(u2, v2), ⟨fun h => huv (Subtype.ext (smul_right_injective Euc2 (by norm_num) (congrArg Subtype.val h))), ?_⟩, ?_⟩
    · have h1 := hCore_eq2 u hu; have h2 := hCore_eq2 v hv
      rw [h1, h2] at hEq
      have h3 := fplus_subCap_core_eq C_rz hη0 hη32 u2.1
      have h4 := fplus_subCap_core_eq C_rz hη0 hη32 v2.1
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h3 h4
      rwa [← h3, ← h4]
    · ext i <;> simp [f, u2, v2, smul_smul]
  have hCext_signSum : discSelfInterSignSum orient C_ext.disc = discSelfInterSignSum orient C.disc := by
    rw [← hCrz_signSum, ← fplus_subCap_signSum orient C_rz hη0 hη32]
    have hDP_ex_fin : (orderedDPSet4D (discCoreMap4D C_ext.disc)).Finite := by
      refine (hCext_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
      rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
    have hDP_sub_fin : (orderedDPSet4D (discCoreMap4D C_sub.disc)).Finite := by
      refine (hCrz_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
      rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
      rw [fplus_subCap_core_eq C_rz hη0 hη32 u, fplus_subCap_core_eq C_rz hη0 hη32 v] at hEq
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩, rfl⟩
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x => C_ext.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_ext.disc from rfl,
      show (fun x => C_sub.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C_sub.disc from rfl]
    simp only [hDP_ex_fin, hDP_sub_fin, ↓reduceDIte]; congr 1
    refine Finset.sum_bij (fun p _ => ((2 : ℝ) • p.1, (2 : ℝ) • p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_ex_fin.mem_toFinset.mp hp
      obtain ⟨hu4, hv4⟩ := hDP_lt_quarter ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => huv (congrArg Subtype.val h))
        (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq)
      refine hDP_sub_fin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
        mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith),
        fun h => huv (smul_right_injective Euc2 (by norm_num) h), ?_⟩
      have h1 := (hCore_ev2 p.1 hu4).self_of_nhds
      have h2 := (hCore_ev2 p.2 hv4).self_of_nhds
      dsimp only at h1 h2 ⊢; exact h1.symm.trans (hEq.trans h2)
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (smul_right_injective Euc2 (by norm_num) (congrArg Prod.fst hEq))
        (smul_right_injective Euc2 (by norm_num) (congrArg Prod.snd hEq))
    · intro q hq
      obtain ⟨ha, hb, hab, hEq⟩ := hDP_sub_fin.mem_toFinset.mp hq
      have hEq_rz : C_rz.disc.core ⟨q.1, ha⟩ = C_rz.disc.core ⟨q.2, hb⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core,
          ← fplus_subCap_core_eq C_rz hη0 hη32, ← fplus_subCap_core_eq C_rz hη0 hη32]; exact hEq
      -- Since `C_rz` is collar-injective on `{1/2 ≤ ‖u‖}`, every double point of `C_rz` lies in `{‖u‖ < 1/2}`!
      have ha_half : ‖q.1‖ < 1 / 2 := by
        by_contra hge; push Not at hge
        have hp := hCrz_col_inj (⟨q.1, ha⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          (⟨q.2, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩) hge hEq_rz
        exact hab (congrArg Subtype.val (Prod.mk.inj hp).1)
      have hb_half : ‖q.2‖ < 1 / 2 := by
        by_contra hge; push Not at hge
        have hp := hCrz_col_inj (⟨q.2, hb⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          (⟨q.1, ha⟩, ⟨0, mem_closedBall_self zero_le_one⟩) hge hEq_rz.symm
        exact hab (congrArg Subtype.val (Prod.mk.inj hp).1).symm
      let p : Euc2 × Euc2 := ((1 / 2 : ℝ) • q.1, (1 / 2 : ℝ) • q.2)
      have hp1_lt : ‖p.1‖ < 1 / 4 := by dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      have hp2_lt : ‖p.2‖ < 1 / 4 := by dsimp [p]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      have h2p1 : (2 : ℝ) • p.1 = q.1 := by dsimp [p]; rw [smul_smul]; norm_num
      have h2p2 : (2 : ℝ) • p.2 = q.2 := by dsimp [p]; rw [smul_smul]; norm_num
      refine ⟨p, hDP_ex_fin.mem_toFinset.mpr ⟨mem_closedBall_zero_iff.mpr (by linarith),
        mem_closedBall_zero_iff.mpr (by linarith), fun h => hab (by rw [← h2p1, ← h2p2, h]), ?_⟩,
        Prod.ext h2p1 h2p2⟩
      have h1 := (hCore_ev2 p.1 hp1_lt).self_of_nhds
      have h2 := (hCore_ev2 p.2 hp2_lt).self_of_nhds
      dsimp only at h1 h2 ⊢; rw [h1, h2, h2p1, h2p2]; exact hEq
    · intro p hp
      obtain ⟨hu, hv, huv, hEq⟩ := hDP_ex_fin.mem_toFinset.mp hp
      obtain ⟨hu4, hv4⟩ := hDP_lt_quarter ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => huv (congrArg Subtype.val h))
        (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq)
      exact hSign_eq2 p.1 p.2 hu4 hv4 hEq
  refine ⟨C_ext, ?_, ?_, ?_, ?_, ?_, hCext_fin, ?_, hCext_signSum⟩
  · refine hCext_rng.trans (union_subset (union_subset ?_ ?_) (iUnion_subset fun _ => sdiff_subset.trans subset_union_right))
    · exact hFcol_sub_col.trans (subset_union_right.trans subset_union_left)
    · exact (iUnion_subset fun _ => hCsub_rng_sub).trans (subset_union_left.trans subset_union_left)
  · rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hyTh
    rcases hCext_rng ⟨p, rfl⟩ with (hF | hCs) | hVs
    · rcases hF with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      by_cases hq1 : ‖(q.1 : Euc2)‖ = 1
      · let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact Set.disjoint_left.mp C_ext.open_disj_bdy ⟨p, hp, rfl⟩ ⟨qa, (hFcol_b qa).symm.trans hEq⟩
      · have hqlt : ‖(q.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) hq1
        have hb := hP_pre_bd q hq
        have hnz : (euc4ToEuc2Prod (handleToEuc4 q)).1 ≠ 0 := (hFcol_dom ⟨q, hq, rfl⟩).1.1
        have hpre_lt : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 q))).1‖ < 5 / 4 := by
          rw [pinchPre4D_norm_fst hnz]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        have hgt := thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hb.1 hpre_lt hb.2.2
        have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
        rcases hmem_tor with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, htw⟩
        dsimp only at htw
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hvgt : ρ < ‖(v : Euc2)‖ := by rw [← hinv.2.2, htw]; exact hgt
        have hnot := S_B.thinNormal_exposedShell_notMem ρ hρ0 (by linarith)
          (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
          (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
          (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
          (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
          (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
          l hpunc hvgt (mem_closedBall_zero_iff.mp v.2)
        rw [htw] at hnot
        exact hnot (by change F_col (handleToEuc4 q) ∈ S_thin.toThickened.thickening; rwa [hEq])
    · rcases mem_iUnion.mp hCs with ⟨_, q, hEq⟩
      by_cases hqlt : ‖(q.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hC_disj_SB (hCsub_open_sub ⟨q, mem_ball_zero_iff.mpr hqlt, hEq⟩)
          (S_B.thinNormal_thickening_subset ρ hρ0 (by linarith) _ _ _ _ _ _ hyTh)
      · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hqlt)
        let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact Set.disjoint_left.mp hOrig_disj_thin
          (hbsub_sub_orig ⟨qa, (C_sub.disc.agrees_boundary qa).symm.trans hEq⟩) hyTh
    · rcases mem_iUnion.mp hVs with ⟨_, hmemVs⟩; exact hmemVs.2 hyTh
  · refine Disjoint.mono_left hCext_rng (Disjoint.union_left (Disjoint.union_left hFcol_disj_A ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun _ => hCsub_disj_A
    · exact disjoint_iUnion_left.mpr fun _ => hVseam_A.mono_left sdiff_subset
  · intro u v huv hEq
    obtain ⟨hu4, hv4⟩ := hDP_lt_quarter u v huv hEq
    exact ⟨by linarith, by linarith⟩
  · intro u v huv hEq
    obtain ⟨hu4, hv4⟩ := hDP_lt_quarter u v huv hEq
    have hEq_core : discCoreMap4D C_ext.disc u.1 = discCoreMap4D C_ext.disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    rw [hSign_eq2 u.1 v.1 hu4 hv4 hEq_core]
    have heq_sub : discCoreMap4D C_sub.disc = discCoreMap4D C_rz.disc := funext (fplus_subCap_core_eq C_rz hη0 hη32)
    rw [heq_sub]
    let u2 : ClosedD2 := ⟨(2 : ℝ) • u.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    let v2 : ClosedD2 := ⟨(2 : ℝ) • v.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    refine hCrz_tr u2 v2 (fun h => huv (Subtype.ext (smul_right_injective Euc2 (by norm_num) (congrArg Subtype.val h)))) ?_
    have h1 := (hCore_ev2 u.1 hu4).self_of_nhds
    have h2 := (hCore_ev2 v.1 hv4).self_of_nhds
    dsimp only at h1 h2
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, ← heq_sub]
    dsimp only [u2, v2]; rw [← h1, ← h2]; exact hEq_core
  · intro u v w huv huw hvw h12 h13
    obtain ⟨hu4, hv4⟩ := hDP_lt_quarter u v huv h12
    obtain ⟨_, hw4⟩ := hDP_lt_quarter u w huw h13
    let u2 : ClosedD2 := ⟨(2 : ℝ) • u.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    let v2 : ClosedD2 := ⟨(2 : ℝ) • v.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    let w2 : ClosedD2 := ⟨(2 : ℝ) • w.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩
    have hne_uv : u2 ≠ v2 := fun h => huv (Subtype.ext (smul_right_injective Euc2 (by norm_num) (congrArg Subtype.val h)))
    have hne_uw : u2 ≠ w2 := fun h => huw (Subtype.ext (smul_right_injective Euc2 (by norm_num) (congrArg Subtype.val h)))
    have hne_vw : v2 ≠ w2 := fun h => hvw (Subtype.ext (smul_right_injective Euc2 (by norm_num) (congrArg Subtype.val h)))
    have hcore_rz : ∀ x : ClosedD2, (hx : ‖(x : Euc2)‖ < 1 / 4) →
        C_ext.disc.core x = C_rz.disc.core ⟨(2 : ℝ) • x.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩ := fun x hx => by
      rw [hCore_eq2 x hx, ← discCoreMap4D_eq_core, fplus_subCap_core_eq C_rz hη0 hη32, discCoreMap4D_eq_core]
    rw [hcore_rz u hu4, hcore_rz v hv4] at h12
    rw [hcore_rz u hu4, hcore_rz w hw4] at h13
    exact hCrz_nt u2 v2 w2 hne_uv hne_uw hne_vw h12 h13

end BalancedThinNormalCapExt

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_coreSurface_diff_bdry_sub_intSet
#print axioms Poincare4DModern.Core.fplus_extCollarStage_covers_oaiImage
#print axioms Poincare4DModern.Core.fplus_outlet_innerBand_mem_thinTorus
#print axioms Poincare4DModern.Core.fplus_outlet_innerBand_disj_otherSide_thinCollar
#print axioms Poincare4DModern.Core.fplus_extendBalancedCap_to_thinNormal
