import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_02B_CapBdyClearSecondSpheres4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05A_CorridorCommutatorAndShear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2C1_StepDPostLoopHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 03A: `C⁰`-Stable Vertical Corridor, Concrete Stage-2 Commutator Caps & One-Pass Simultaneous Step-C Driver
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D`)

Provides the exact missing bridge pieces linking `V0_02A`/`V0_02B`, `R2B_05A`, `S32C_03`–`05`, and
`03D1B`/`03D2C`:

1. **Section 1 (`C⁰`-Stability & Re-Smoothing Preservation of `hf_vert_corridor`)**:
   - `v0_vertCorridor_c0_stable`: proves the literal `03D2C` `c = 0` vertical-corridor condition
     `∀ p ∈ parabLens2D, f p ∈ K_MB → ∀ τ ∈ Icc 0 1, f (γ₀ p τ) ∉ K_bB` is `C⁰`-open on compact
     `parabLens2D` for any closed `K_bB, K_MB`.
   - `v0_resmooth_preserve_vertCorridor`: wires `v0_vertCorridor_c0_stable` directly into
     `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0` (`c = 9/20, L = 1/12`), replacing
     `S32C_04`'s stronger height-cut requirement with literal `hf_vert_corridor` and outputting
     `hDisc_open_slope_off_capBdy` (`c = 0`).

2. **Section 2 (Concrete Stage-1 Collar Clearance & Stage-2 Vertical-Corridor Commutator Square Caps)**:
   - `v0_torus_collar_clear_obs_and_KMB`: finds `ε₀ ∈ (0, 1/8]` such that `(S1.t l).torusMap j` on
     `torusPunctured2D × closedBall 0 (1 + 2 * ε₀)` lies in `torusOpenDom j`, is injective, avoids
     any closed `K_avoid` disjoint from `(S1.t l).torusMap j '' modelPuncturedTorus4D`, avoids
     `v6StepDKMB Qv W.M_B` (from `W.hTor_clear_exact`), and stays in any open `U_shell`.
   - `v0_stage1_localFill_collar_clear_capBdy`: unconditionally clears ALL `v0AllCapBdy Qv`
     (`b_A ∪ b_B`) off the `(1 + 2 * ε₀)`-collar of every `.localFill` Stage-1 torus via
     `SwarmOblig2BStage1KindClear`.
   - `v0_stage1_parTorus_collar_clear_foreign_capBdy`: unconditionally clears all foreign
     `b_A k ∪ b_B k` (`k ≠ m`) off the `(1 + 2 * ε₀)`-collar of every `.parallelTorus m` Stage-1 torus.
   - `v0_stage2_basisA_corridor_cap_sq` & `v0_stage2_basisB_corridor_cap_sq`: concrete Stage-2
     vertical-corridor commutator square caps on `r2bUnitSq` for `(S1.t l).torusMap j` at
     `s32cOrthoS1`, with automatic `hCyl_noMB` from `W.hTor_clear_exact` plus `.localFill` and
     `swarmParTorusMap` (`V0_02A`) corridor specializations.

3. **Section 3 (Fixed Bottom-Parabola Simultaneous Cut-and-Cap & One-Pass Step-C Driver)**:
   - `v0_parabLens_sq_cut_and_cap_vert_corridor`: fixes the bottom-parabola edge case in
     `R2B_05A.r2b_parabLens_sq_cut_and_cap_vert_corridor` (replacing `q ∉ r2bOpenSq → f q ∉ K_MB`
     with `p a 1 + r_sq a ≤ q 1 → f q ∉ K_MB`, since the bottom parabola `parabSheetF` lies on
     `M_B0 (capBIdx i) ⊆ K_MB` while downward rays below `r2bOpenSq` never enter `r2bOpenSq`!).
   - `v0_onePass_corridor_stepC_of_caps`: combines `R2B_05A.r2b_exists_distinct_x_shear_parabLens2D`
     with `v0_parabLens_sq_cut_and_cap_vert_corridor`, turning any `K_bB`-clear continuous/smooth
     map `f₀` on `parabLens2D` + finite hit set `P_hits ⊆ parabLensInt2D` + finite interior `K_MB`
     set `P_MB_int` + per-hit corridor square caps into `f_core` avoiding `K_avoid ∪ K_clear`,
     fixing `parabLensBdry2D`, staying inside `U_shell`, and satisfying literal `03D2C`
     `hf_vert_corridor` in ONE simultaneous pass!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff BigOperators Classical

/-! ## Section 1: `C⁰`-Stability & Re-Smoothing Preservation of `c = 0` Vertical Corridor -/

section VertCorridorC0Stability

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Vertical `c = 0` guiding-arc point `parabGuidingArcDiffeo (p 0) (p 1) 0 ![0, τ]`. -/
def v0VertArcPt (p : Euc 2) (τ : ℝ) : Euc 2 :=
  parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])

lemma v0VertArcPt_coords (p : Euc 2) (τ : ℝ) :
    (v0VertArcPt p τ) 0 = p 0 ∧
    (v0VertArcPt p τ) 1 = p 0 ^ 2 - 1 + τ * (p 1 - (p 0 ^ 2 - 1)) := by
  unfold v0VertArcPt parabGuidingArcDiffeo
  simp

lemma v0VertArcPt_continuous : Continuous (fun q : Euc 2 × ℝ => v0VertArcPt q.1 q.2) := by
  have h0 : Continuous (fun q : Euc 2 × ℝ => q.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
  have h1 : Continuous (fun q : Euc 2 × ℝ => q.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
  have hpi : Continuous (fun q : Euc 2 × ℝ => fun i : Fin 2 =>
      ![q.1 0, q.1 0 ^ 2 - 1 + q.2 * (q.1 1 - (q.1 0 ^ 2 - 1))] i) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h0
    · exact ((h0.pow 2).sub continuous_const).add
        (continuous_snd.mul (h1.sub ((h0.pow 2).sub continuous_const)))
  have hEq : (fun q : Euc 2 × ℝ => v0VertArcPt q.1 q.2) =
      fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![q.1 0, q.1 0 ^ 2 - 1 + q.2 * (q.1 1 - (q.1 0 ^ 2 - 1))] := by
    funext q; ext i; fin_cases i
    · exact (v0VertArcPt_coords q.1 q.2).1
    · exact (v0VertArcPt_coords q.1 q.2).2
  rw [hEq]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

lemma v0VertArcPt_mem_parabLens2D {p : Euc 2} (hp : p ∈ parabLens2D)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    v0VertArcPt p τ ∈ parabLens2D := by
  obtain ⟨h0, h1⟩ := v0VertArcPt_coords p τ
  have hL : 0 ≤ p 1 - (p 0 ^ 2 - 1) := by linarith [hp.2.1]
  refine ⟨by rw [h0]; exact hp.1, ?_, ?_⟩
  · rw [h0, h1]; nlinarith [hτ.1]
  · rw [h0, h1]; nlinarith [hτ.2, hp.2.2]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Trivial `c = 0` vertical corridor whenever `f '' parabLens2D` is disjoint from `K_bB`. -/
lemma v0_vertCorridor_of_disj_bB {f : Euc 2 → M} {K_bB K_MB : Set M}
    (hdisj : Disjoint (f '' parabLens2D) K_bB) :
    ∀ p ∈ parabLens2D, f p ∈ K_MB →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB :=
  fun _p hp _ _τ hτ => Set.disjoint_left.mp hdisj ⟨_, v0VertArcPt_mem_parabLens2D hp hτ, rfl⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **`C⁰`-Openness of the `c = 0` Vertical Corridor (`v0_vertCorridor_c0_stable`)**:
For any continuous `f` on `parabLens2D` and any closed `K_bB, K_MB` satisfying `hf_vert`, there
exists `δ > 0` such that EVERY map `g : Euc 2 → M` within `δ` of `f` on `parabLens2D` satisfies
the exact same `c = 0` vertical corridor condition! -/
theorem v0_vertCorridor_c0_stable
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    {K_bB K_MB : Set M} (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hf_vert : ∀ p ∈ parabLens2D, f p ∈ K_MB →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : Euc 2 → M, (∀ p ∈ parabLens2D, dist (g p) (f p) < δ) →
        ∀ p ∈ parabLens2D, g p ∈ K_MB →
          ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            g (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB := by
  let P_MB : Set (Euc 2) := {p ∈ parabLens2D | f p ∈ K_MB}
  have hPMB_cl : IsClosed P_MB := by
    have h1 := hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hKMB_cl
    simpa [P_MB, Set.inter_def, Set.mem_preimage] using h1
  have hPMB_cpt : IsCompact P_MB :=
    isCompact_parabLens2D.of_isClosed_subset hPMB_cl fun _ hp => hp.1
  let F : Euc 2 × ℝ → M := fun q => f (v0VertArcPt q.1 q.2)
  have hF_cont : ContinuousOn F (parabLens2D ×ˢ Set.Icc (0 : ℝ) 1) :=
    hf_cont.comp v0VertArcPt_continuous.continuousOn fun q hq =>
      v0VertArcPt_mem_parabLens2D hq.1 hq.2
  have hDom_cpt : IsCompact (parabLens2D ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_parabLens2D.prod isCompact_Icc
  have hA_cpt : IsCompact (P_MB ×ˢ Set.Icc (0 : ℝ) 1) := hPMB_cpt.prod isCompact_Icc
  have hSvert_cpt : IsCompact (F '' (P_MB ×ˢ Set.Icc (0 : ℝ) 1)) :=
    hA_cpt.image_of_continuousOn (hF_cont.mono (by exact fun q hq => ⟨hq.1.1, hq.2⟩))
  have hSvert_disj : Disjoint (F '' (P_MB ×ˢ Set.Icc (0 : ℝ) 1)) K_bB := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨p, τ⟩, ⟨hp, hτ⟩, rfl⟩ hmem
    exact hf_vert p hp.1 hp.2 τ hτ hmem
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := s32c_compact_closed_pos_dist hSvert_cpt hKbB_cl hSvert_disj
  have hF_uc := hDom_cpt.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.uniformContinuousOn_iff] at hF_uc
  obtain ⟨r_u, hru0, hru⟩ := hF_uc (δ₁ / 2) (half_pos hδ₁0)
  let U_MB : Set (Euc 2) := Metric.thickening r_u P_MB
  have hPout_cpt : IsCompact (parabLens2D \ U_MB) :=
    isCompact_parabLens2D.of_isClosed_subset
      (isCompact_parabLens2D.isClosed.inter Metric.isOpen_thickening.isClosed_compl)
      Set.sdiff_subset
  have hfPout_cpt : IsCompact (f '' (parabLens2D \ U_MB)) :=
    hPout_cpt.image_of_continuousOn (hf_cont.mono Set.sdiff_subset)
  have hfPout_disj : Disjoint (f '' (parabLens2D \ U_MB)) K_MB := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp, hpU⟩, rfl⟩ hpMB
    exact hpU (Metric.self_subset_thickening hru0 P_MB ⟨hp, hpMB⟩)
  obtain ⟨δ₂, hδ₂0, hδ₂⟩ := s32c_compact_closed_pos_dist hfPout_cpt hKMB_cl hfPout_disj
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁0) hδ₂0, fun g hg p hp hgp τ hτ hgbB => ?_⟩
  have hp_in_U : p ∈ U_MB := by
    by_contra hpU
    have hgt := hδ₂ (f p) ⟨p, ⟨hp, hpU⟩, rfl⟩ (g p) hgp
    have hlt := hg p hp
    rw [dist_comm] at hlt
    linarith [min_le_right (δ₁ / 2) δ₂]
  rcases Metric.mem_thickening_iff.mp hp_in_U with ⟨p₀, hp₀, hdist_p⟩
  have hpair_dist : dist (p, τ) (p₀, τ) < r_u := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist_p
  have hF_close : dist (F (p, τ)) (F (p₀, τ)) < δ₁ / 2 :=
    hru (p, τ) ⟨hp, hτ⟩ (p₀, τ) ⟨hp₀.1, hτ⟩ hpair_dist
  have hF_far : δ₁ < dist (F (p₀, τ)) (g (v0VertArcPt p τ)) :=
    hδ₁ (F (p₀, τ)) ⟨(p₀, τ), ⟨hp₀, hτ⟩, rfl⟩ (g (v0VertArcPt p τ)) hgbB
  have hg_close : dist (g (v0VertArcPt p τ)) (F (p, τ)) < δ₁ / 2 :=
    (hg (v0VertArcPt p τ) (v0VertArcPt_mem_parabLens2D hp hτ)).trans_le (min_le_left _ _)
  have htri := dist_triangle (F (p₀, τ)) (F (p, τ)) (g (v0VertArcPt p τ))
  rw [dist_comm (F (p₀, τ)) (F (p, τ)), dist_comm (F (p, τ)) (g (v0VertArcPt p τ))] at htri
  linarith

/-- **Direct Vertical-Corridor Re-Smoothing Theorem (`v0_resmooth_preserve_vertCorridor`)**:
Upgrades `S32C_04.s32c_stepC_shell_resmooth_and_height_cut` by replacing the overly strict
height-cut conditions (`hf_lo`/`hf_hi`) with the literal `03D2C` `c = 0` vertical corridor
condition `hf_vert`, preserving it through `03D1B.v6attack_resmooth_tubed_whitney_band_margin_shell_c0`
and certifying `hDisc_open_slope_off_capBdy` (`c = 0`)! -/
theorem v0_resmooth_preserve_vertCorridor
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
    {K_bB K_MB : Set M} (hKbB_cl : IsClosed K_bB) (hKMB_cl : IsClosed K_MB)
    (hf_vert : ∀ p ∈ parabLens2D, f_core p ∈ K_MB →
      ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB)
    {Q : Set M} (hQ_closed : IsClosed Q)
    (hQ_col_clear : ∀ p ∈ parabLensInt2D,
      (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_c parabLensBdry4D →
      Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q)
    {B_pr : ℕ} {surf : Fin B_pr → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C_pr : ℕ} {K_c : Fin C_pr → Set (Euc 1)} {curve : Fin C_pr → Euc 1 → M}
    (hKc_cpt : ∀ c_idx, IsCompact (K_c c_idx))
    (hcurve_sm : ∀ c_idx, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c_idx)) :
    ∃ (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_c Φ_col) (τ : ℝ),
      (∀ y ∈ W.Ψ_W '' Metric.thickening W.r_W parabLens4D,
        dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
      1 - W.ε ^ 2 / 4 < τ ∧ τ < 1 - W.ε ^ 2 / 8 ∧
      34 * W.lam_box < (3 / 4 : ℝ) * W.ε ∧ 81 * W.lam_box < ρ_c / 8 ∧
      (∀ j : Fin B_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p u) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ, W.wCore p ∉ P_pts) ∧
      (∀ c_idx : Fin C_pr, ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
        ∀ s ∈ K_c c_idx, W.wCore p ≠ curve c_idx s) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8),
        p ∉ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ → W.wCore p ∉ Q) ∧
      (∀ p ∈ parabLens2D, W.wCore p ∈ K_MB →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          W.wCore (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), s])) ∉ K_bB) := by
  obtain ⟨δ_v, hδv0, hδv⟩ := v0_vertCorridor_c0_stable hf_cont hKbB_cl hKMB_cl hf_vert
  obtain ⟨W, τ, hW_sh, hτ1, hτ2, hl1, hl2, htr, hpts, hcrv, hQb, _, hC0⟩ :=
    v6attack_resmooth_tubed_whitney_band_margin_shell_c0 hr hc hL hcL hη_lip hK_full
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hf_cont hf_bdry hf_disj hf_shell hδv0
      hQ_closed hQ_col_clear hsurf_sm hP_fin hKc_cpt hcurve_sm
  exact ⟨W, τ, hW_sh, hτ1, hτ2, hl1, hl2, htr, hpts, hcrv, hQb, hδv W.wCore hC0⟩

end VertCorridorC0Stability

/-! ## Section 2: Stage-1 Torus `(1 + ε)`-Collar Clearance & Concrete Stage-2 Commutator Square Caps -/

section Stage1CollarAndStage2Commutator

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compactness of `torusPunctured2D` inside `BoundaryS1 × BoundaryS1`. -/
lemma v0_isCompact_torusPunctured2D : IsCompact torusPunctured2D := by
  have : CompactSpace BoundaryS1 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hcl : IsClosed torusPunctured2D := by
    unfold torusPunctured2D
    exact isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  exact hcl.isCompact

/-- Compactness of `modelPuncturedTorus4D` inside `Euc4`. -/
lemma v0_isCompact_modelPuncturedTorus4D : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  unfold modelPuncturedTorus4D
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) :=
    s32c_torusThickMap_continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact (v0_isCompact_torusPunctured2D.prod isCompact_univ).image hcont

/-- Elementary Euclidean distance bound from `torusThickMap θ φ v` (`‖v‖ ≤ 1 + 2 * ε`) to
`modelPuncturedTorus4D`: `dist (torusThickMap θ φ v) (torusThickMap θ φ v') ≤ ε`! -/
lemma v0_torusThickMap_mem_thickening_of_rad {θ φ : BoundaryS1} (hθφ : (θ, φ) ∈ torusPunctured2D)
    {v : Euc 2} {ε : ℝ} (hε0 : 0 < ε) (hv : ‖v‖ ≤ 1 + 2 * ε) {r₀ : ℝ} (hr₀ : ε < r₀) :
    torusThickMap θ.1 φ.1 v ∈ Metric.thickening r₀ modelPuncturedTorus4D := by
  have hθ1 : ‖(θ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hφ1 : ‖(φ : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
  by_cases hv1 : ‖v‖ ≤ 1
  · exact Metric.self_subset_thickening (hε0.trans hr₀) modelPuncturedTorus4D
      ⟨((θ, φ), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hθφ, trivial⟩, rfl⟩
  · push Not at hv1
    have hv_pos : 0 < ‖v‖ := zero_lt_one.trans hv1
    let v' : ClosedD2 := ⟨(‖v‖)⁻¹ • v, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']⟩
    refine Metric.mem_thickening_iff.mpr
      ⟨torusThickMap θ.1 φ.1 v'.1, ⟨((θ, φ), v'), ⟨hθφ, trivial⟩, rfl⟩, ?_⟩
    have hdiff : v - v'.1 = (1 - (‖v‖)⁻¹) • v := by
      dsimp only [v']; module
    have hv_diff_norm : ‖v - v'.1‖ ≤ 2 * ε := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by rw [sub_nonneg, inv_le_one₀ hv_pos]; exact hv1.le)]
      rw [sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']; linarith
    have hfst : euc4FstCLM (torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v'.1) =
        ((1 / 4 : ℝ) * (v - v'.1) 0) • θ.1 := by
      unfold torusThickMap
      simp only [map_sub, euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.sub_apply]
      rw [← sub_smul]; congr 1; ring
    have hsnd : euc4SndCLM (torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v'.1) =
        ((1 / 4 : ℝ) * (v - v'.1) 1) • φ.1 := by
      unfold torusThickMap
      simp only [map_sub, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.sub_apply]
      rw [← sub_smul]; congr 1; ring
    have hsq : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v'.1‖ ^ 2 =
        (1 / 16 : ℝ) * ‖v - v'.1‖ ^ 2 := by
      rw [v0_euc4_norm_sq_split, hfst, hsnd, norm_smul, norm_smul, hθ1, hφ1, mul_one, mul_one]
      rw [EuclideanSpace.norm_sq_eq (v - v'.1), Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    rw [dist_eq_norm]
    have hle : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v'.1‖ ≤ (1 / 2 : ℝ) * ε := by
      nlinarith [norm_nonneg (torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v'.1),
        norm_nonneg (v - v'.1), hv_diff_norm, hsq]
    linarith

/-- **General Stage-1 Torus `(1 + 2 * ε)`-Collar Clearance (`v0_torus_collar_clear_open`)**:
For any open neighborhood `U_M ⊆ M` containing `(S1.t l).torusMap j '' modelPuncturedTorus4D`,
there exists `ε₀ ∈ (0, 1 / 8]` such that for ALL `0 < ε ≤ ε₀`:
- the `(1 + 2 * ε)`-collar lies inside `(S1.t l).torusOpenDom j`,
- `(S1.t l).torusMap j` is injective on the `(1 + 2 * ε)`-collar, AND
- `(S1.t l).torusMap j` maps the `(1 + 2 * ε)`-collar strictly inside `U_M`! -/
theorem v0_torus_collar_clear_open
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {U_M : Set M} (hU_open : IsOpen U_M)
    (hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_M) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let T_col : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
        T_col ⊆ (S1.t l).torusOpenDom j ∧
        Set.InjOn ((S1.t l).torusMap j) T_col ∧
        (S1.t l).torusMap j '' T_col ⊆ U_M := by
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t l).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t l).htor_dom j) ((S1.t l).htor_cd j) ((S1.t l).htor_bij j) ((S1.t l).htor_inj j)
  let U_dom : Set Euc4 :=
    Metric.thickening r_inj modelPuncturedTorus4D ∩ ((S1.t l).torusMap j) ⁻¹' U_M
  have hUdom_open : IsOpen U_dom :=
    (((S1.t l).htor_cd j).continuousOn.mono hr_inj_sub).isOpen_inter_preimage
      Metric.isOpen_thickening hU_open
  have hMod_sub : modelPuncturedTorus4D ⊆ U_dom := fun z hz =>
    ⟨Metric.self_subset_thickening hr_inj0 modelPuncturedTorus4D hz, hTor_sub ⟨z, hz, rfl⟩⟩
  obtain ⟨r_u, hru0, hru_sub⟩ :=
    v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hUdom_open hMod_sub
  let ε₀ : ℝ := min (1 / 8 : ℝ) (r_u / 2)
  have hε₀0 : 0 < ε₀ := lt_min (by norm_num) (half_pos hru0)
  refine ⟨ε₀, hε₀0, min_le_left _ _, fun ε hε0 hεle => ?_⟩
  dsimp only
  have hSub_th : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆
      Metric.thickening r_u modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθφ, hv⟩, rfl⟩
    have hε_lt : ε < r_u := by linarith [min_le_right (1 / 8 : ℝ) (r_u / 2)]
    exact v0_torusThickMap_mem_thickening_of_rad hθφ hε0 (mem_closedBall_zero_iff.mp hv) hε_lt
  refine ⟨fun z hz => hr_inj_sub (hru_sub (hSub_th hz)).1,
    hr_inj.mono (fun z hz => (hru_sub (hSub_th hz)).1), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hru_sub (hSub_th hz)).2

/-- **Concrete Stage-1 Torus Collar Clearance off `K_avoid ∪ v6StepDKMB Qv W.M_B` inside `U_shell`
(`v0_torus_collar_clear_obs_and_KMB`)**:
Combines `v0_torus_collar_clear_open` with `W.hTor_clear_exact` and closedness of `v6StepDKMB Qv W.M_B`
(`03D2C1.v6attack_stepD_obs_and_lf_4d`)! -/
theorem v0_torus_collar_clear_obs_and_KMB
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hTor_avoid : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_avoid)
    (hTor_shell : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let T_col : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
        T_col ⊆ (S1.t l).torusOpenDom j ∧
        Set.InjOn ((S1.t l).torusMap j) T_col ∧
        Disjoint ((S1.t l).torusMap j '' T_col) K_avoid ∧
        Disjoint ((S1.t l).torusMap j '' T_col) (v6StepDKMB Qv W.M_B) ∧
        (S1.t l).torusMap j '' T_col ⊆ U_shell := by
  have hKMB_cl : IsClosed (v6StepDKMB Qv W.M_B) :=
    (v6attack_stepD_obs_and_lf_4d Qv hLift S1 S2_r1 W.M_B W.validMB.hCollar W.validMB.hSmall
      (extra05_topCap S2_r1) W.hTop_small).2.2.2.2.1
  have hTor_noMB : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (v6StepDKMB Qv W.M_B) := by
    rw [Set.disjoint_left]
    rintro y hyT hyMB
    rcases Set.mem_iUnion.mp hyMB with ⟨k, hk⟩
    exact Set.disjoint_left.mp (W.hTor_clear_exact k l j) hyT (Or.inr hk)
  let U_M : Set M := U_shell ∩ K_avoidᶜ ∩ (v6StepDKMB Qv W.M_B)ᶜ
  have hUM_open : IsOpen U_M := (hU_open.inter hK_cl.isOpen_compl).inter hKMB_cl.isOpen_compl
  have hTor_sub : (S1.t l).torusMap j '' modelPuncturedTorus4D ⊆ U_M := fun y hy =>
    ⟨⟨hTor_shell hy, Set.disjoint_left.mp hTor_avoid hy⟩, Set.disjoint_left.mp hTor_noMB hy⟩
  obtain ⟨ε₀, hε₀0, hε₀1, hcol⟩ := v0_torus_collar_clear_open Qv hLift S1 l j hUM_open hTor_sub
  refine ⟨ε₀, hε₀0, hε₀1, fun ε hε0 hεle => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcol ε hε0 hεle
  exact ⟨h1, h2,
    Set.disjoint_left.mpr fun y hy hK => (h3 hy).1.2 hK,
    Set.disjoint_left.mpr fun y hy hM => (h3 hy).2 hM,
    fun y hy => (h3 hy).1.1⟩

/-- **Unconditional `.localFill` Stage-1 Collar `b_A ∪ b_B`-Clearance (`v0_stage1_localFill_collar_clear_capBdy`)**:
For every `.localFill` puncture `(l, j)` of `S1` satisfying `SwarmOblig2BStage1KindClear S1`,
the entire `(1 + 2 * ε)`-collar of `(S1.t l).torusMap j` is 100% disjoint from `v0AllCapBdy Qv`
(and hence `v6StepDKbB Qv`)! -/
theorem v0_stage1_localFill_collar_clear_capBdy
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (V : Set Euc4)
    (fill : SwarmV5.SwarmLocalPunctureFill (stage3WhitneyObstacle P Qv.Q.S.F')
      ((S1.B.base l).F (S1.ρ l)) V ((S1.C l).u j) ((S1.δ l).1 j)
      ((S1.C l).size_pos (S1.δ l) j) ((S1.C l).size_in (S1.δ l) j))
    (htor_eq hlr hlot hloc hfor hsm)
    (hkind_eq : S1.kind l j = .localFill V fill htor_eq hlr hlot hloc hfor hsm) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let T_col : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
        T_col ⊆ (S1.t l).torusOpenDom j ∧
        Set.InjOn ((S1.t l).torusMap j) T_col ∧
        Disjoint ((S1.t l).torusMap j '' T_col) (v0AllCapBdy Qv) := by
  have hk := hKind l j
  rw [hkind_eq] at hk
  have hTor_disj_caps : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (v0AllCapBdy Qv) := by
    refine hk.2.mono_right ?_
    rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨m, hm⟩
    right
    rcases hm with hA | hB
    · refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨extra05_capAIdx Qv m, ?_⟩⟩
      rcases hA with ⟨p, rfl⟩
      exact ⟨p.1, (Qv.capSmooth m (extra05_capAIdx Qv m)).disc.agrees_boundary p⟩
    · refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨extra05_capBIdx Qv m, ?_⟩⟩
      rcases hB with ⟨p, rfl⟩
      exact ⟨p.1, (Qv.capSmooth m (extra05_capBIdx Qv m)).disc.agrees_boundary p⟩
  obtain ⟨ε₀, hε₀0, hε₀1, hcol⟩ := v0_torus_collar_clear_open Qv hLift S1 l j
    (v0AllCapBdy_isClosed Qv).isOpen_compl
    (fun y hy => Set.disjoint_left.mp hTor_disj_caps hy)
  refine ⟨ε₀, hε₀0, hε₀1, fun ε hε0 hεle => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcol ε hε0 hεle
  exact ⟨h1, h2, Set.disjoint_left.mpr fun y hy hB => h3 hy hB⟩

/-- **Unconditional `.parallelTorus` Foreign `b_A ∪ b_B`-Clearance (`v0_stage1_parTorus_collar_clear_foreign_capBdy`)**:
For every `.parallelTorus m` puncture `(l, j)` of `S1` satisfying `SwarmOblig2BStage1KindClear S1`,
the entire `(1 + 2 * ε)`-collar of `(S1.t l).torusMap j` is 100% disjoint from all foreign
`b_A k ∪ b_B k` (`k ≠ m`)! -/
theorem v0_stage1_parTorus_collar_clear_foreign_capBdy
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α ρ_par : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ_par) (hρ : ρ_par ≤ 1 / 32)
    (hbasisA hbasisB)
    (hkind_eq : S1.kind l j = .parallelTorus m sgn α ρ_par hα hρ0 hρ hbasisA hbasisB) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        let T_col : Set Euc4 :=
          (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
            (torusPunctured2D ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
        T_col ⊆ (S1.t l).torusOpenDom j ∧
        Set.InjOn ((S1.t l).torusMap j) T_col ∧
        ∀ k : Qv.Q.S.κ, k ≠ m →
          Disjoint ((S1.t l).torusMap j '' T_col)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) := by
  have hk := hKind l j
  rw [hkind_eq] at hk
  let K_for : Set M := ⋃ k : {k : Qv.Q.S.κ // k ≠ m},
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capAIdx Qv k.1)).map ∪
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capBIdx Qv k.1)).map
  have hKfor_cl : IsClosed K_for := by
    have hAtt_cpt : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
        isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
      exact isCompact_iff_compactSpace.mp hcl.isCompact
    have hlf : LocallyFinite (fun k : {k : Qv.Q.S.κ // k ≠ m} =>
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capAIdx Qv k.1)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capBIdx Qv k.1)).map) :=
      (Qv.Q.transverse_lf.comp_injective Subtype.val_injective).subset fun k =>
        Set.union_subset
          (((Qv.Q.transverseSurface k.1).body.basisA_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))
          (((Qv.Q.transverseSurface k.1).body.basisB_subset _).trans (Set.subset_union_left.trans Set.subset_union_left))
    exact hlf.isClosed_iUnion fun k =>
      (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capAIdx Qv k.1)).isEmbedding.continuous).isClosed.union
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k.1) (extra05_capBIdx Qv k.1)).isEmbedding.continuous).isClosed
  have hTor_disj_for : Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_for := by
    rw [Set.disjoint_left]
    rintro y hyT hyF
    rcases Set.mem_iUnion.mp hyF with ⟨⟨k, hkm⟩, hAB⟩
    rcases hAB with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Set.disjoint_left.mp (hk.2.2.2.2 k (extra05_capAIdx Qv k) hkm) hyT
        ⟨p.1, (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.agrees_boundary p⟩
    · exact Set.disjoint_left.mp (hk.2.2.2.2 k (extra05_capBIdx Qv k) hkm) hyT
        ⟨p.1, (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.agrees_boundary p⟩
  obtain ⟨ε₀, hε₀0, hε₀1, hcol⟩ := v0_torus_collar_clear_open Qv hLift S1 l j
    hKfor_cl.isOpen_compl (fun y hy => Set.disjoint_left.mp hTor_disj_for hy)
  refine ⟨ε₀, hε₀0, hε₀1, fun ε hε0 hεle => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcol ε hε0 hεle
  refine ⟨h1, h2, fun k hkm => Set.disjoint_left.mpr fun y hy hAB => ?_⟩
  exact h3 hy (Set.mem_iUnion.mpr ⟨⟨k, hkm⟩, hAB⟩)

/-- **Concrete Stage-2 `basisA` Vertical-Corridor Commutator Square Cap (`v0_stage2_basisA_corridor_cap_sq`)**:
Specializes `R2B_05A.r2b_corridor_cylinder_commutator_cap_sq` directly onto `(S1.t l).torusMap j` at
`θ₀ = s32cOrthoS1`, with `hCyl_noMB` discharged automatically from `W.hTor_clear_exact`! -/
theorem v0_stage2_basisA_corridor_cap_sq
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {ε : ℝ} (hε0 : 0 < ε)
    (hCyl_dom : ∀ (z : BoundaryS1) (y : ℝ),
      torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) ((1 + ε) • z.1) ∈ (S1.t l).torusOpenDom j)
    (hCyl_noMB : ∀ (z : BoundaryS1) (y : ℝ),
      (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) ((1 + ε) • z.1)) ∉
        v6StepDKMB Qv W.M_B)
    {δ_x : ℝ} (hδx0 : 0 < δ_x) (hδx_lt : δ_x < Real.pi / 2)
    (hCor : ∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) →
      (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1
        (-(r2bUnitCircle y : Euc 2)) ((1 + ε) • (r2bUnitCircle x : Euc 2))) ∉ v6StepDKbB Qv)
    (D_μ : C(ClosedD2, M))
    (hDμ_bdry : ∀ z : BoundaryS1,
      D_μ (boundaryS1ToD2 z) = (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 torusBaseE0 ((1 + ε) • z.1)))
    (hDμ_nobB : Disjoint (Set.range D_μ) (v6StepDKbB Qv))
    (p_in : C(BoundaryS1, Euc 2))
    (hpin_box : ∀ z : BoundaryS1, |(p_in z) 0| ≤ δ_x / 2 ∧ |(p_in z) 1| ≤ δ_x / 2) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry,
        G u = (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1
          (-(r2bUnitCircle ((p_in (r2bProjS1 u)) 1) : Euc 2))
          ((1 + ε) • (r2bUnitCircle ((p_in (r2bProjS1 u)) 0) : Euc 2)))) ∧
      G '' r2bUnitSq ⊆
        ((fun q : BoundaryS1 × ℝ =>
            (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) ((1 + ε) • q.1.1))) ''
          Set.univ) ∪ Set.range D_μ ∧
      (∀ u ∈ r2bUnitSq, G u ∈ v6StepDKMB Qv W.M_B →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ v6StepDKbB Qv) := by
  let _ := hε0
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) ((1 + ε) • q.1.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const.prodMk ((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg)).prodMk
           ((continuous_subtype_val.comp continuous_fst).const_smul (1 + ε))))
       fun q => hCyl_dom q.1 q.2⟩
  have hneg_anti : -(torusAntiE0 : Euc 2) = torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  have hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle Real.pi : Euc 2)) _) = _
    rw [r2bUnitCircle_pi, hneg_anti, hDμ_bdry z]
  have hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle (-Real.pi) : Euc 2)) _) = _
    rw [r2bUnitCircle_neg_pi, hneg_anti, hDμ_bdry z]
  have hCyl_disj : Disjoint (Set.range F_cyl) (v6StepDKMB Qv W.M_B) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨z, y⟩, rfl⟩; exact hCyl_noMB z y
  obtain ⟨G, hGc, hGb, hGsub, hGv⟩ :=
    r2b_corridor_cylinder_commutator_cap_sq F_cyl D_μ hTop hBot hCyl_disj hDμ_nobB
      hδx0 hδx_lt hCor p_in hpin_box
  refine ⟨G, hGc, hGb, hGsub.trans ?_, hGv⟩
  rw [Set.image_univ]; exact subset_rfl

/-- **Concrete Stage-2 `basisB` Vertical-Corridor Commutator Square Cap (`v0_stage2_basisB_corridor_cap_sq`)**:
Symmetric counterpart on `(S1.t l).torusMap j` at `φ₀ = s32cOrthoS1`! -/
theorem v0_stage2_basisB_corridor_cap_sq
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {ε : ℝ} (hε0 : 0 < ε)
    (hCyl_dom : ∀ (z : BoundaryS1) (y : ℝ),
      torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(z.1))) ∈ (S1.t l).torusOpenDom j)
    (hCyl_noMB : ∀ (z : BoundaryS1) (y : ℝ),
      (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(z.1)))) ∉
        v6StepDKMB Qv W.M_B)
    {δ_x : ℝ} (hδx0 : 0 < δ_x) (hδx_lt : δ_x < Real.pi / 2)
    (hCor : ∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) →
      (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2))
        s32cOrthoS1.1 ((1 + ε) • (-(r2bUnitCircle x : Euc 2)))) ∉ v6StepDKbB Qv)
    (D_μ : C(ClosedD2, M))
    (hDμ_bdry : ∀ z : BoundaryS1,
      D_μ (boundaryS1ToD2 z) = (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • (-(z.1)))))
    (hDμ_nobB : Disjoint (Set.range D_μ) (v6StepDKbB Qv))
    (p_in : C(BoundaryS1, Euc 2))
    (hpin_box : ∀ z : BoundaryS1, |(p_in z) 0| ≤ δ_x / 2 ∧ |(p_in z) 1| ≤ δ_x / 2) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry,
        G u = (S1.t l).torusMap j (torusThickMap
          (-(r2bUnitCircle ((p_in (r2bProjS1 u)) 1) : Euc 2)) s32cOrthoS1.1
          ((1 + ε) • (-(r2bUnitCircle ((p_in (r2bProjS1 u)) 0) : Euc 2))))) ∧
      G '' r2bUnitSq ⊆
        ((fun q : BoundaryS1 × ℝ =>
            (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(q.1.1))))) ''
          Set.univ) ∪ Set.range D_μ ∧
      (∀ u ∈ r2bUnitSq, G u ∈ v6StepDKMB Qv W.M_B →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ v6StepDKbB Qv) := by
  let _ := hε0
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(q.1.1)))),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg).prodMk continuous_const).prodMk
           (((continuous_subtype_val.comp continuous_fst).neg).const_smul (1 + ε))))
       fun q => hCyl_dom q.1 q.2⟩
  have hneg_anti : -(torusAntiE0 : Euc 2) = torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  have hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle Real.pi : Euc 2)) s32cOrthoS1.1 _) = _
    rw [r2bUnitCircle_pi, hneg_anti, hDμ_bdry z]
  have hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle (-Real.pi) : Euc 2)) s32cOrthoS1.1 _) = _
    rw [r2bUnitCircle_neg_pi, hneg_anti, hDμ_bdry z]
  have hCyl_disj : Disjoint (Set.range F_cyl) (v6StepDKMB Qv W.M_B) := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨z, y⟩, rfl⟩; exact hCyl_noMB z y
  obtain ⟨G, hGc, hGb, hGsub, hGv⟩ :=
    r2b_corridor_cylinder_commutator_cap_sq F_cyl D_μ hTop hBot hCyl_disj hDμ_nobB
      hδx0 hδx_lt hCor p_in hpin_box
  refine ⟨G, hGc, hGb, hGsub.trans ?_, hGv⟩
  rw [Set.image_univ]; exact subset_rfl

/-- Symmetric `+v` counterpart of `V0_02A.v0_exists_parTorus_corridor_cliffRhoSq_gt` (for `basisA`
commutator cylinders `v = +(1 + ε) • (cos x, sin x)`): on `|x| ≤ δ_x ∨ x = Real.pi`,
`cliffRhoSq > cliffR0 ^ 2` strictly for ALL `θ, φ ∈ S¹`! -/
theorem v0_exists_parTorus_corridor_cliffRhoSq_gt_pos (sgnV1 : Bool) {α ρ ε : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ δ_x : ℝ, 0 < δ_x ∧
      (∀ (θ φ : BoundaryS1) (x : ℝ), (|x| ≤ δ_x ∨ x = Real.pi) →
        cliffR0 ^ 2 < cliffRhoSq (swarmParTorusMap sgnV1 α ρ
          (torusThickMap θ.1 φ.1 ((1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)))) ∧
        swarmParTorusMap sgnV1 α ρ
          (torusThickMap θ.1 φ.1 ((1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))) ∈
          Metric.ball (0 : Euc4) 2) := by
  let f : ℝ → ℝ := fun x =>
    ‖normalStripMap α ρ (swarmParFlipV1 sgnV1
      ((1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)))‖ ^ 2
  have hf_cont : Continuous f := by
    have hv_base : Continuous (fun x : ℝ => (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)) := by
      have hpi : Continuous (fun x : ℝ => fun i : Fin 2 => (![Real.cos x, Real.sin x] : Fin 2 → ℝ) i) := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact Real.continuous_cos
        · exact Real.continuous_sin
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    have hv_cont : Continuous (fun x : ℝ =>
        (1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)) :=
      hv_base.const_smul (1 + ε)
    have hflip_cont : Continuous (swarmParFlipV1 sgnV1) := by
      have hEq : swarmParFlipV1 sgnV1 = if sgnV1 then
          (fun a : Euc 2 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a 0, -a 1]) else id := by
        funext a; cases sgnV1 <;> ext i <;> fin_cases i <;> simp [swarmParFlipV1]
      rw [hEq]
      cases sgnV1
      · simp [continuous_id]
      · simp only [↓reduceIte]
        have hpi : Continuous (fun a : Euc 2 => fun i : Fin 2 => (![a 0, -a 1] : Fin 2 → ℝ) i) := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    exact ((contDiff_normalStripMap α ρ).continuous.comp (hflip_cont.comp hv_cont)).norm.pow 2
  have hsd0 : stripDeriv 0 = 1 := by
    unfold stripDeriv; simp [Real.smoothTransition.zero_of_nonpos]
  have hcos_pos : (1 / 2 : ℝ) < Real.cos α := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := α)
    have hα2 : α ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [hα, abs_nonneg α]
    linarith
  have hf_at_zero_or_pi : ∀ x : ℝ, (x = 0 ∨ x = Real.pi) → (1 : ℝ) < f x := fun x hx => by
    have hsin0 : Real.sin x = 0 := by rcases hx with rfl | rfl <;> simp
    have hcos_sq : Real.cos x ^ 2 = 1 := by rcases hx with rfl | rfl <;> simp
    have hv1_zero : (swarmParFlipV1 sgnV1
        ((1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))) 1 = 0 := by
      rw [swarmParFlipV1_apply1]; simp [hsin0]
    have hv0_eq : (swarmParFlipV1 sgnV1
        ((1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2))) 0 = (1 + ε) * Real.cos x := by
      rw [swarmParFlipV1_apply0]; simp
    have hf_val : f x = (1 + ε) ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2 := by
      dsimp only [f]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      unfold normalStripMap
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs, hv0_eq, hv1_zero, stripAngle_zero, hsd0,
        mul_zero, add_zero, mul_one]
      have : ((1 + ε) * Real.cos x * Real.cos α) ^ 2 = (1 + ε) ^ 2 * Real.cos x ^ 2 * Real.cos α ^ 2 := by ring
      rw [this, hcos_sq, mul_one]
    rw [hf_val]
    have hcs := Real.cos_sq_add_sin_sq α
    have hcos2 : (1 / 4 : ℝ) < Real.cos α ^ 2 := by nlinarith
    have hident : (1 + ε) ^ 2 * Real.cos α ^ 2 + Real.sin α ^ 2 =
        1 + (2 * ε + ε ^ 2) * Real.cos α ^ 2 := by nlinarith [hcs]
    rw [hident]
    nlinarith [sq_nonneg ε]
  have hopen : IsOpen {x : ℝ | (1 : ℝ) < f x} := isOpen_lt continuous_const hf_cont
  have hmem0 : (0 : ℝ) ∈ {x : ℝ | (1 : ℝ) < f x} := hf_at_zero_or_pi 0 (Or.inl rfl)
  obtain ⟨r_x, hr_x_pos, hr_x_sub⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  refine ⟨r_x / 2, by linarith, fun θ φ x hx => ?_⟩
  have hfx_gt : (1 : ℝ) < f x := by
    rcases hx with hle | rfl
    · exact hr_x_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
    · exact hf_at_zero_or_pi Real.pi (Or.inr rfl)
  set v : Euc 2 := (1 + ε) • (WithLp.toLp 2 ![Real.cos x, Real.sin x] : Euc 2)
  have hv0 : |v 0| < 5 / 4 := by
    have h0 : v 0 = (1 + ε) * Real.cos x := by dsimp only [v]; simp [PiLp.smul_apply]
    rw [h0, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    nlinarith [Real.abs_cos_le_one x]
  have hv1 : |v 1| < 5 / 4 := by
    have h1 : v 1 = (1 + ε) * Real.sin x := by dsimp only [v]; simp [PiLp.smul_apply]
    rw [h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    nlinarith [Real.abs_sin_le_one x]
  obtain ⟨hrho_eq, hball2⟩ := v0_cliffRhoSq_swarmParTorusMap sgnV1 hα hρ0 hρ
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  refine ⟨?_, hball2⟩
  rw [hrho_eq]
  have hr0_pos : (0 : ℝ) < cliffR0 ^ 2 := by
    unfold cliffR0; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hfx_eq : ‖normalStripMap α ρ (swarmParFlipV1 sgnV1 v)‖ ^ 2 = f x := rfl
  rw [hfx_eq]
  nlinarith

/-- **Corridor Discharge from Pointwise `swarmParTorusMap` Agreement (`v0_stage2_parTorus_corridor_of_eq`)**:
Whenever `(S1.t l).torusMap j` agrees with `(Qv.Q.cornerChart m).chart.scaledEmbed ∘ swarmParTorusMap`
on the `(1 + ε)`-cylinder at `s32cOrthoS1`, `V0_02A.v0_exists_parTorus_corridor_cliffRhoSq_gt` +
`v0_exists_parTorus_corridor_cliffRhoSq_gt_pos` + `v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne`
immediately produce `δ_x ∈ (0, π / 2)` discharging BOTH the `basisB` AND `basisA` `hCor` hypotheses
against ALL of `v6StepDKbB Qv`! -/
theorem v0_stage2_parTorus_corridor_of_eq
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ ε : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 8)
    (hEq_B : ∀ x y : ℝ,
      (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1
        ((1 + ε) • (-(r2bUnitCircle x : Euc 2)))) =
      (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ
        (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1
          ((1 + ε) • (-(r2bUnitCircle x : Euc 2))))))
    (hEq_A : ∀ x y : ℝ,
      (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2))
        ((1 + ε) • (r2bUnitCircle x : Euc 2))) =
      (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgn α ρ
        (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2))
          ((1 + ε) • (r2bUnitCircle x : Euc 2))))) :
    ∃ δ_x : ℝ, 0 < δ_x ∧ δ_x < Real.pi / 2 ∧
      (∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) →
        (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1
          ((1 + ε) • (-(r2bUnitCircle x : Euc 2)))) ∉ v6StepDKbB Qv) ∧
      (∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) →
        (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2))
          ((1 + ε) • (r2bUnitCircle x : Euc 2))) ∉ v6StepDKbB Qv) := by
  obtain ⟨δ_B, hδB0, hcor_B⟩ := v0_exists_parTorus_corridor_cliffRhoSq_gt sgn hα hρ0 hρ hε0 hε1
  obtain ⟨δ_A, hδA0, hcor_A⟩ := v0_exists_parTorus_corridor_cliffRhoSq_gt_pos sgn hα hρ0 hρ hε0 hε1
  let δ_x : ℝ := min (min δ_B δ_A) (Real.pi / 4)
  have hδx0 : 0 < δ_x := lt_min (lt_min hδB0 hδA0) (by positivity)
  have hδx_lt : δ_x < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨δ_x, hδx0, hδx_lt, fun x y hxy hmem => ?_, fun x y hxy hmem => ?_⟩
  · rw [hEq_B x y] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    let θ_y : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp (r2bUnitCircle y).2⟩
    have hxy' : |x| ≤ δ_B ∨ x = Real.pi :=
      hxy.imp (fun h => h.trans ((min_le_left _ _).trans (min_le_left _ _))) id
    obtain ⟨hrho, hball2⟩ := hcor_B θ_y s32cOrthoS1 x hxy'
    have hrc : (r2bUnitCircle x : Euc 2) = WithLp.toLp 2 ![Real.cos x, Real.sin x] := by
      ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hθ_eq : -(r2bUnitCircle y : Euc 2) = θ_y.1 := rfl
    rw [hrc, hθ_eq] at hk
    exact v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne Qv hLift hCorner_pw m hball2 hrho.ne' k
      (Or.inr hk)
  · rw [hEq_A x y] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    let φ_y : BoundaryS1 := ⟨-(r2bUnitCircle y : Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp (r2bUnitCircle y).2⟩
    have hxy' : |x| ≤ δ_A ∨ x = Real.pi :=
      hxy.imp (fun h => h.trans ((min_le_left _ _).trans (min_le_right _ _))) id
    obtain ⟨hrho, hball2⟩ := hcor_A s32cOrthoS1 φ_y x hxy'
    have hrc : (r2bUnitCircle x : Euc 2) = WithLp.toLp 2 ![Real.cos x, Real.sin x] := by
      ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0]
    have hφ_eq : -(r2bUnitCircle y : Euc 2) = φ_y.1 := rfl
    rw [hrc, hφ_eq] at hk
    exact v0_scaledEmbed_disj_all_capBdy_of_cliffRhoSq_ne Qv hLift hCorner_pw m hball2 hrho.ne' k
      (Or.inr hk)

end Stage1CollarAndStage2Commutator

/-! ## Section 3: Bottom-Parabola-Safe Simultaneous Cut-and-Cap & One-Pass Step-C Driver -/

section OnePassCorridorDriver

variable {M : Type} [MetricSpace M]

/-- **Bottom-Parabola-Safe Simultaneous Square Cut-and-Cap Preserving `c = 0` Vertical Corridor
(`v0_parabLens_sq_cut_and_cap_vert_corridor`)**:
Fixes the bottom-parabola edge case in `R2B_05A.r2b_parabLens_sq_cut_and_cap_vert_corridor`:
because the bottom boundary `parabSheetF` of `parabLens2D` lies on `M_B0 (capBIdx i) ⊆ K_MB`,
points `q` below a cut-out square `r2bOpenSq (p a) (r_sq a)` CAN lie in `K_MB` — and their
downward vertical rays NEVER enter `r2bOpenSq (p a) (r_sq a)`! Only points strictly ABOVE
`r2bOpenSq (p a) (r_sq a)` (`p a 1 + r_sq a ≤ q 1`) need `f q ∉ K_MB` (`hf_noMB_above`)! -/
theorem v0_parabLens_sq_cut_and_cap_vert_corridor
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    {N : ℕ} {p : Fin N → Euc 2} {r_sq : Fin N → ℝ}
    (hr0 : ∀ a, 0 < r_sq a)
    (hSq_int : ∀ a, r2bClosedSq (p a) (r_sq a) ⊆ parabLensInt2D)
    (hStrip_pw : Pairwise fun a b : Fin N =>
      Disjoint (Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a))
        (Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b)))
    {K_bB K_MB : Set M}
    (hf_nobB_out : ∀ q ∈ parabLens2D, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f q ∉ K_bB)
    (hf_noMB_above : ∀ a, ∀ q ∈ parabLens2D,
      |q 0 - p a 0| ≤ r_sq a → p a 1 + r_sq a ≤ q 1 → f q ∉ K_MB)
    (G : Fin N → Euc 2 → M)
    (hG_cont : ∀ a, ContinuousOn (G a) r2bUnitSq)
    (hG_bdry : ∀ a, ∀ u ∈ r2bUnitSqBdry, G a u = f (p a + r_sq a • u))
    (hG_vert : ∀ a, ∀ u ∈ r2bUnitSq, G a u ∈ K_MB →
      ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G a (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ q ∈ parabLens2D, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f' q = f q) ∧
      (∀ q ∈ parabLensBdry2D, f' q = f q) ∧
      f' '' parabLens2D ⊆
        f '' (parabLens2D \ ⋃ a, r2bOpenSq (p a) (r_sq a)) ∪ ⋃ a, G a '' r2bUnitSq ∧
      (∀ q ∈ parabLens2D, f' q ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f' (parabGuidingArcDiffeo (q 0) (q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  -- Construct the exact closed-piece patched map `f'` directly so `hf'_on_sq` is explicit:
  have hSq_pw : Pairwise fun a b : Fin N => Disjoint (r2bClosedSq (p a) (r_sq a)) (r2bClosedSq (p b) (r_sq b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro q hqa hqb
    have h1a := abs_le.mp hqa.1
    have h1b := abs_le.mp hqb.1
    exact Set.disjoint_left.mp (hStrip_pw hab)
      (show q 0 ∈ Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a) from ⟨by linarith, by linarith⟩)
      (show q 0 ∈ Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b) from ⟨by linarith, by linarith⟩)
  let scaleA (a : Fin N) (q : Euc 2) : Euc 2 := (r_sq a)⁻¹ • (q - p a)
  have hscale_mem : ∀ a q, q ∈ r2bClosedSq (p a) (r_sq a) → scaleA a q ∈ r2bUnitSq := fun a q hq => by
    constructor
    · change |(r_sq a)⁻¹ * (q 0 - p a 0)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), inv_mul_le_iff₀ (hr0 a), mul_one]; exact hq.1
    · change |(r_sq a)⁻¹ * (q 1 - p a 1)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), inv_mul_le_iff₀ (hr0 a), mul_one]; exact hq.2
  have hscale_inv : ∀ a q, p a + r_sq a • scaleA a q = q := fun a q => by
    dsimp only [scaleA]; rw [smul_smul, mul_inv_cancel₀ (hr0 a).ne', one_smul, add_sub_cancel]
  let f' : Euc 2 → M := fun q =>
    if h : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a) then
      G (Classical.choose h) (scaleA (Classical.choose h) q)
    else f q
  have hf'_on_sq : ∀ a q, q ∈ r2bClosedSq (p a) (r_sq a) → f' q = G a (scaleA a q) := fun a q hq => by
    have hex : ∃ b : Fin N, q ∈ r2bClosedSq (p b) (r_sq b) := ⟨a, hq⟩
    dsimp only [f']; rw [dite_eq_left hex]
    have hch_eq : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hSq_pw hne) (Classical.choose_spec hex) hq
    rw [hch_eq]
  have hf'_out : ∀ q, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f' q = f q := fun q hq => by
    by_cases hex : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a)
    · rcases hex with ⟨a, hqa⟩
      rw [hf'_on_sq a q hqa]
      have hbdry : scaleA a q ∈ r2bUnitSqBdry := by
        have hnot_open := hq a
        have hsc := hscale_mem a q hqa
        have hor : |q 0 - p a 0| = r_sq a ∨ |q 1 - p a 1| = r_sq a := by
          by_cases h1 : |q 0 - p a 0| < r_sq a
          · right; exact le_antisymm hqa.2 (not_lt.mp fun h2 => hnot_open ⟨h1, h2⟩)
          · left; exact le_antisymm hqa.1 (not_lt.mp h1)
        have h0eq : |(scaleA a q) 0| = (r_sq a)⁻¹ * |q 0 - p a 0| := by
          change |(r_sq a)⁻¹ * (q 0 - p a 0)| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a))]
        have h1eq : |(scaleA a q) 1| = (r_sq a)⁻¹ * |q 1 - p a 1| := by
          change |(r_sq a)⁻¹ * (q 1 - p a 1)| = _; rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a))]
        change max |(scaleA a q) 0| |(scaleA a q) 1| = 1
        refine le_antisymm (max_le hsc.1 hsc.2) ?_
        rcases hor with h0 | h1
        · exact le_trans (by rw [h0eq, h0, inv_mul_cancel₀ (hr0 a).ne']) (le_max_left _ _)
        · exact le_trans (by rw [h1eq, h1, inv_mul_cancel₀ (hr0 a).ne']) (le_max_right _ _)
      rw [hG_bdry a (scaleA a q) hbdry, hscale_inv a q]
    · dsimp only [f']; rw [dite_eq_right hex]
  have hClosedSq_cl : ∀ a, IsClosed (r2bClosedSq (p a) (r_sq a)) := fun a =>
    (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hOpenSq_open : ∀ a, IsOpen (r2bOpenSq (p a) (r_sq a)) := fun a =>
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hf'_cont : ContinuousOn f' parabLens2D := by
    let F_out : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, r2bOpenSq (p a) (r_sq a)
    have hFout_cl : IsClosed F_out :=
      isCompact_parabLens2D.isClosed.inter (isOpen_iUnion hOpenSq_open).isClosed_compl
    have hFout_cont : ContinuousOn f' F_out :=
      (hf_cont.mono Set.sdiff_subset).congr fun q hq =>
        hf'_out q fun a ha => hq.2 (Set.mem_iUnion.mpr ⟨a, ha⟩)
    have hSq_cont : ∀ a : Fin N, ContinuousOn f' (r2bClosedSq (p a) (r_sq a)) := fun a => by
      have hsc_c : Continuous (scaleA a) := (continuous_id.sub continuous_const).const_smul (r_sq a)⁻¹
      exact ((hG_cont a).comp hsc_c.continuousOn (hscale_mem a)).congr fun q hq => hf'_on_sq a q hq
    have hcov : parabLens2D ⊆ F_out ∪ ⋃ a : Fin N, r2bClosedSq (p a) (r_sq a) := fun q hq => by
      by_cases h : q ∈ ⋃ a : Fin N, r2bOpenSq (p a) (r_sq a)
      · rcases Set.mem_iUnion.mp h with ⟨a, ha⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨a, ha.1.le, ha.2.le⟩)
      · exact Or.inl ⟨hq, h⟩
    have hU_cont : ContinuousOn f' (F_out ∪ ⋃ a : Fin N, r2bClosedSq (p a) (r_sq a)) := by
      refine ContinuousOn.union_of_isClosed hFout_cont ?_ hFout_cl (isClosed_iUnion_of_finite hClosedSq_cl)
      have hcov_fin : (⋃ a : Fin N, r2bClosedSq (p a) (r_sq a)) = ⋃ a ∈ (Finset.univ : Finset (Fin N)),
          r2bClosedSq (p a) (r_sq a) := by simp
      rw [hcov_fin]
      exact Finset.induction_on (Finset.univ : Finset (Fin N))
        (by simp [continuousOn_empty])
        (fun a s _ ih => by
          rw [Finset.set_biUnion_insert]
          exact (hSq_cont a).union_of_isClosed ih (hClosedSq_cl a)
            (isClosed_biUnion_finset fun b _ => hClosedSq_cl b))
    exact hU_cont.mono hcov
  have hf'_bdry : ∀ q ∈ parabLensBdry2D, f' q = f q := fun q hq =>
    hf'_out q fun a ha => by
      have hint := hSq_int a ⟨ha.1.le, ha.2.le⟩
      rcases hq.2 with hlo | hhi
      · linarith [hint.2.1]
      · linarith [hint.2.2]
  have hf'_img : f' '' parabLens2D ⊆
      f '' (parabLens2D \ ⋃ a, r2bOpenSq (p a) (r_sq a)) ∪ ⋃ a, G a '' r2bUnitSq := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases h : ∃ a : Fin N, q ∈ r2bOpenSq (p a) (r_sq a)
    · rcases h with ⟨a, ha⟩
      right
      refine Set.mem_iUnion.mpr ⟨a, scaleA a q, hscale_mem a q ⟨ha.1.le, ha.2.le⟩, ?_⟩
      exact (hf'_on_sq a q ⟨ha.1.le, ha.2.le⟩).symm
    · push Not at h
      left
      refine ⟨q, ⟨hq, fun hu => by rcases Set.mem_iUnion.mp hu with ⟨a, ha⟩; exact h a ha⟩, ?_⟩
      exact (hf'_out q h).symm
  refine ⟨f', hf'_cont, fun q _ hq => hf'_out q hq, hf'_bdry, hf'_img, fun q hq hfq τ hτ => ?_⟩
  let q' : Euc 2 := parabGuidingArcDiffeo (q 0) (q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])
  have hq'_coords : q' 0 = q 0 ∧ q' 1 = q 0 ^ 2 - 1 + τ * (q 1 - (q 0 ^ 2 - 1)) :=
    v0VertArcPt_coords q τ
  have hq'_lens : q' ∈ parabLens2D := v0VertArcPt_mem_parabLens2D hq hτ
  have hq'_le_q1 : q' 1 ≤ q 1 := by
    have hL : 0 ≤ q 1 - (q 0 ^ 2 - 1) := by linarith [hq.2.1]
    rw [hq'_coords.2]; nlinarith [hτ.2]
  by_cases hq'_in : ∃ a : Fin N, q' ∈ r2bOpenSq (p a) (r_sq a)
  · rcases hq'_in with ⟨a, ha'⟩
    have hq0_lt : |q 0 - p a 0| < r_sq a := by rw [← hq'_coords.1]; exact ha'.1
    have hq1_gt : p a 1 - r_sq a < q 1 := by linarith [(abs_lt.mp ha'.2).1]
    by_cases hq1_hi : p a 1 + r_sq a ≤ q 1
    · exfalso
      have hq_out : ∀ b : Fin N, q ∉ r2bOpenSq (p b) (r_sq b) := fun b hb => by
        by_cases hba : b = a
        · subst hba; linarith [(abs_lt.mp hb.2).2]
        · have h1a := abs_le.mp hq0_lt.le
          have h1b := abs_le.mp hb.1.le
          exact Set.disjoint_left.mp (hStrip_pw hba)
            (show q 0 ∈ Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b) from ⟨by linarith, by linarith⟩)
            (show q 0 ∈ Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a) from ⟨by linarith, by linarith⟩)
      rw [hf'_out q hq_out] at hfq
      exact hf_noMB_above a q hq hq0_lt.le hq1_hi hfq
    · push Not at hq1_hi
      have hq_cl : q ∈ r2bClosedSq (p a) (r_sq a) := ⟨hq0_lt.le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      have hq'_cl : q' ∈ r2bClosedSq (p a) (r_sq a) := ⟨ha'.1.le, ha'.2.le⟩
      rw [hf'_on_sq a q hq_cl] at hfq
      rw [hf'_on_sq a q' hq'_cl]
      let u : Euc 2 := scaleA a q
      let v' : ℝ := (r_sq a)⁻¹ * (q' 1 - p a 1)
      have hu_mem : u ∈ r2bUnitSq := hscale_mem a q hq_cl
      have hv'_mem : v' ∈ Set.Icc (-1 : ℝ) (u 1) := by
        have h1 : -r_sq a ≤ q' 1 - p a 1 := by linarith [(abs_lt.mp ha'.2).1]
        have hr_inv : 0 < (r_sq a)⁻¹ := inv_pos.mpr (hr0 a)
        constructor
        · calc (-1 : ℝ) = (r_sq a)⁻¹ * (-r_sq a) := by field_simp [(hr0 a).ne']
            _ ≤ (r_sq a)⁻¹ * (q' 1 - p a 1) := mul_le_mul_of_nonneg_left h1 hr_inv.le
        · change (r_sq a)⁻¹ * (q' 1 - p a 1) ≤ (r_sq a)⁻¹ * (q 1 - p a 1)
          exact mul_le_mul_of_nonneg_left (by linarith) hr_inv.le
      have hsc_eq : scaleA a q' = WithLp.toLp 2 ![u 0, v'] := by
        ext i; fin_cases i
        · change (r_sq a)⁻¹ * (q' 0 - p a 0) = (r_sq a)⁻¹ * (q 0 - p a 0); rw [hq'_coords.1]
        · rfl
      rw [hsc_eq]
      exact hG_vert a u hu_mem hfq v' hv'_mem
  · push Not at hq'_in
    rw [hf'_out q' hq'_in]
    exact hf_nobB_out q' hq'_lens hq'_in

/-- **One-Pass Simultaneous Vertical-Corridor Step-C Driver (`v0_onePass_corridor_stepC_of_caps`)**:
Given a `K_bB`-clear continuous map `f₀` on `parabLens2D` (avoiding `K_avoid ∪ K_bB`, inside
`U_shell`, with finite hit set `P_hits ⊆ parabLensInt2D` for `K_clear`, finite interior `K_MB` hit
set `P_MB_int ⊆ parabLensInt2D` disjoint from `P_hits`, and top parabola `y = 1 - x^2` (`|x| < 1`)
disjoint from `K_MB`), applies `R2B_05A.r2b_exists_distinct_x_shear_parabLens2D` ONCE to
`P_hits ∪ P_MB_int`, shears `f₁ := f₀ ∘ ψ.toEquiv.symm` (fixing a neighborhood of
`parabLensBdry2D`!), and calls `v0_parabLens_sq_cut_and_cap_vert_corridor` ONCE to clear ALL of
`K_clear` simultaneously while certifying literal `03D2C` `hf_vert_corridor`! -/
theorem v0_onePass_corridor_stepC_of_caps
    {f₀ : Euc 2 → M} (hf₀_cont : ContinuousOn f₀ parabLens2D)
    {K_avoid K_clear K_bB K_MB U_shell : Set M}
    (hf₀_avoid : Disjoint (f₀ '' parabLens2D) K_avoid)
    (hf₀_nobB : Disjoint (f₀ '' parabLens2D) K_bB)
    (hf₀_shell : f₀ '' parabLens2D ⊆ U_shell)
    {P_hits P_MB_int : Set (Euc 2)}
    (hPhits_fin : P_hits.Finite) (hPhits_int : P_hits ⊆ parabLensInt2D)
    (hPMB_fin : P_MB_int.Finite) (hPMB_int : P_MB_int ⊆ parabLensInt2D)
    (hDisj_hit_MB : Disjoint P_hits P_MB_int)
    (hf₀_hits_cover : ∀ p ∈ parabLens2D, f₀ p ∈ K_clear → p ∈ P_hits)
    (hf₀_MB_int_cover : ∀ p ∈ parabLensInt2D, f₀ p ∈ K_MB → p ∈ P_MB_int)
    (hf₀_top_noMB : ∀ p ∈ parabLens2D, |p 0| < 1 → p 1 = 1 - p 0 ^ 2 → f₀ p ∉ K_MB)
    -- Per-hit small-square corridor cap factory for the sheared map `f₁ := f₀ ∘ ψ.toEquiv.symm`:
    (hCap : ∀ (ψ : SmoothEucDiffeo 2),
      (∀ z : Euc 2, z ∈ parabLensBdry2D ∨ z ∉ parabLens2D → ψ.toEquiv z = z) →
      (∀ z : Euc 2, z ∈ parabLens2D ↔ ψ.toEquiv z ∈ parabLens2D) →
      (∀ z : Euc 2, z ∈ parabLensInt2D ↔ ψ.toEquiv z ∈ parabLensInt2D) →
      ∀ (p_hit : Euc 2), p_hit ∈ P_hits → ∀ (r_max : ℝ), 0 < r_max →
        ∃ (r_sq : ℝ) (G : Euc 2 → M),
          0 < r_sq ∧ r_sq ≤ r_max ∧
          ContinuousOn G r2bUnitSq ∧
          (∀ u ∈ r2bUnitSqBdry, G u = f₀ (ψ.toEquiv.symm (ψ.toEquiv p_hit + r_sq • u))) ∧
          Disjoint (G '' r2bUnitSq) (K_avoid ∪ K_clear) ∧
          G '' r2bUnitSq ⊆ U_shell ∧
          (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
            ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB)) :
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = f₀ p) ∧
      Disjoint (f_core '' parabLens2D) (K_avoid ∪ K_clear) ∧
      f_core '' parabLens2D ⊆ U_shell ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  -- Step 1: Shear `P_all := P_hits ∪ P_MB_int` so all points have pairwise distinct `x`-coordinates!
  let P_all : Set (Euc 2) := P_hits ∪ P_MB_int
  have hPall_fin : P_all.Finite := hPhits_fin.union hPMB_fin
  have hPall_int : P_all ⊆ parabLensInt2D := Set.union_subset hPhits_int hPMB_int
  obtain ⟨δ_bdry, ψ, hδb0, hψ_fix, hψ_lens, hψ_int, hψ_injX⟩ :=
    r2b_exists_distinct_x_shear_parabLens2D hPall_fin hPall_int
  have hψ_bdry_fix : ∀ z : Euc 2, z ∈ parabLensBdry2D ∨ z ∉ parabLens2D → ψ.toEquiv z = z := by
    intro z hz
    refine hψ_fix z (hz.imp (fun hb => Metric.self_subset_thickening hδb0 parabLensBdry2D hb) id)
  let f₁ : Euc 2 → M := fun q => f₀ (ψ.toEquiv.symm q)
  have hψsymm_lens : ∀ q : Euc 2, q ∈ parabLens2D → ψ.toEquiv.symm q ∈ parabLens2D := fun q hq => by
    rw [hψ_lens]; simpa using hq
  have hψsymm_int : ∀ q : Euc 2, q ∈ parabLensInt2D → ψ.toEquiv.symm q ∈ parabLensInt2D := fun q hq => by
    rw [hψ_int]; simpa using hq
  have hψsymm_bdry : ∀ q : Euc 2, q ∈ parabLensBdry2D → ψ.toEquiv.symm q = q := fun q hq => by
    have h1 := hψ_bdry_fix q (Or.inl hq)
    exact (Equiv.symm_apply_eq ψ.toEquiv).mpr h1.symm
  have hf₁_cont : ContinuousOn f₁ parabLens2D :=
    hf₀_cont.comp ψ.contDiff_invFun.continuous.continuousOn hψsymm_lens
  have hf₁_bdry : ∀ q ∈ parabLensBdry2D, f₁ q = f₀ q := fun q hq => by
    dsimp only [f₁]; rw [hψsymm_bdry q hq]
  have hf₁_img_sub : f₁ '' parabLens2D ⊆ f₀ '' parabLens2D := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨ψ.toEquiv.symm q, hψsymm_lens q hq, rfl⟩
  -- Enumerate `P_hits` via `Fin S_hits.card`:
  let S_hits : Finset (Euc 2) := hPhits_fin.toFinset
  let S_all : Finset (Euc 2) := hPall_fin.toFinset
  let eH : Fin S_hits.card ≃ S_hits := (S_hits.equivFin).symm
  let p_orig : Fin S_hits.card → Euc 2 := fun a => (eH a).1
  let p : Fin S_hits.card → Euc 2 := fun a => ψ.toEquiv (p_orig a)
  have hp_orig_mem : ∀ a, p_orig a ∈ P_hits := fun a => hPhits_fin.mem_toFinset.mp (eH a).2
  have hp_int : ∀ a, p a ∈ parabLensInt2D := fun a => (hψ_int (p_orig a)).mp (hPhits_int (hp_orig_mem a))
  -- For each `a`, compute a positive ceiling `r_max a` so `r2bClosedSq (p a) (r_max a) ⊆ parabLensInt2D`
  -- AND `|q 0 - p a 0| ≤ r_max a` separates `p a 0` from EVERY `(ψ z) 0` for `z ∈ S_all \ {p_orig a}`!
  have hr_max_each : ∀ a : Fin S_hits.card, ∃ r_max : ℝ, 0 < r_max ∧
      r2bClosedSq (p a) r_max ⊆ parabLensInt2D ∧
      ∀ z ∈ P_all, z ≠ p_orig a → 2 * r_max < |(ψ.toEquiv z) 0 - (p a) 0| := by
    intro a
    have hopen_int : IsOpen parabLensInt2D := by
      unfold parabLensInt2D
      have h1 : IsOpen {q : Euc 2 | |q 0| < 1} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const
      have h2 : IsOpen {q : Euc 2 | q 0 ^ 2 - 1 < q 1} :=
        isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      have h3 : IsOpen {q : Euc 2 | q 1 < 1 - q 0 ^ 2} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))
      exact h1.inter (h2.inter h3)
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.isOpen_iff.mp hopen_int (p a) (hp_int a)
    let S_other : Finset (Euc 2) := S_all.erase (p_orig a)
    have hgap : ∃ d_x : ℝ, 0 < d_x ∧ ∀ z ∈ S_other, d_x < |(ψ.toEquiv z) 0 - (p a) 0| := by
      by_cases hne : S_other.Nonempty
      · let g : Euc 2 → ℝ := fun z => |(ψ.toEquiv z) 0 - (p a) 0|
        obtain ⟨z_m, hz_m, hmin⟩ := S_other.exists_min_image g hne
        have hz_ne : z_m ≠ p_orig a := (Finset.mem_erase.mp hz_m).1
        have hz_all : z_m ∈ P_all := hPall_fin.mem_toFinset.mp (Finset.mem_erase.mp hz_m).2
        have hpos : 0 < g z_m := by
          dsimp only [g]; rw [abs_pos, sub_ne_zero]
          intro hEq; exact hz_ne (hψ_injX hz_all (Or.inl (hp_orig_mem a)) hEq)
        exact ⟨g z_m / 2, half_pos hpos, fun z hz => lt_of_lt_of_le (half_lt_self hpos) (hmin z hz)⟩
      · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
    obtain ⟨d_x, hdx0, hdx⟩ := hgap
    refine ⟨min (r_b / 4) (d_x / 4), lt_min (by positivity) (by positivity), fun q hq => ?_, fun z hz hne => ?_⟩
    · refine hrb_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - p a‖ ^ 2 = (q 0 - (p a) 0) ^ 2 + (q 1 - (p a) 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have h0 : |q 0 - (p a) 0| ≤ r_b / 4 := hq.1.trans (min_le_left _ _)
      have h1 : |q 1 - (p a) 1| ≤ r_b / 4 := hq.2.trans (min_le_left _ _)
      have h0s : (q 0 - (p a) 0) ^ 2 ≤ (r_b / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 - (p a) 0)]
      have h1s : (q 1 - (p a) 1) ^ 2 ≤ (r_b / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1 - (p a) 1)]
      nlinarith [norm_nonneg (q - p a)]
    · have hz_o : z ∈ S_other := Finset.mem_erase.mpr ⟨hne, hPall_fin.mem_toFinset.mpr hz⟩
      have h1 := hdx z hz_o
      linarith [min_le_right (r_b / 4) (d_x / 4)]
  choose r_max hr_max0 hr_max_int hr_max_gap using hr_max_each
  -- Obtain per-hit square radius `r_sq a ≤ r_max a` and cap `G a` from `hCap`:
  have hCap_each : ∀ a : Fin S_hits.card, ∃ (r_sq : ℝ) (G : Euc 2 → M),
      0 < r_sq ∧ r_sq ≤ r_max a ∧
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = f₁ (p a + r_sq • u)) ∧
      Disjoint (G '' r2bUnitSq) (K_avoid ∪ K_clear) ∧
      G '' r2bUnitSq ⊆ U_shell ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := fun a =>
    hCap ψ hψ_bdry_fix hψ_lens hψ_int (p_orig a) (hp_orig_mem a) (r_max a) (hr_max0 a)
  choose r_sq G hr_sq0 hr_sq_le hG_cont hG_bdry hG_disj hG_shell hG_vert using hCap_each
  have hSq_int : ∀ a, r2bClosedSq (p a) (r_sq a) ⊆ parabLensInt2D := fun a q hq =>
    hr_max_int a ⟨hq.1.trans (hr_sq_le a), hq.2.trans (hr_sq_le a)⟩
  have hStrip_pw : Pairwise fun a b : Fin S_hits.card =>
      Disjoint (Set.Icc ((p a) 0 - r_sq a) ((p a) 0 + r_sq a))
        (Set.Icc ((p b) 0 - r_sq b) ((p b) 0 + r_sq b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro x hxa hxb
    have hne : p_orig a ≠ p_orig b := fun h => hab (eH.injective (Subtype.ext h))
    have hg1 := hr_max_gap a (p_orig b) (Or.inl (hp_orig_mem b)) hne.symm
    have hg2 := hr_max_gap b (p_orig a) (Or.inl (hp_orig_mem a)) hne
    have hdiff : |(p b) 0 - (p a) 0| ≤ r_sq a + r_sq b := by
      rw [abs_le]; constructor <;> linarith [hxa.1, hxa.2, hxb.1, hxb.2]
    have hdiff' : |(p a) 0 - (p b) 0| ≤ r_sq a + r_sq b := by rwa [abs_sub_comm]
    linarith [hr_sq_le a, hr_sq_le b]
  have hf₁_nobB_out : ∀ q ∈ parabLens2D, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f₁ q ∉ K_bB :=
    fun q hq _ => Set.disjoint_left.mp (hf₀_nobB.mono_left hf₁_img_sub) ⟨q, hq, rfl⟩
  have hf₁_noMB_above : ∀ a, ∀ q ∈ parabLens2D,
      |q 0 - (p a) 0| ≤ r_sq a → (p a) 1 + r_sq a ≤ q 1 → f₁ q ∉ K_MB := by
    intro a q hq hqx hqy hqMB
    -- Check if `q ∈ parabLensInt2D` or on the top parabola `q 1 = 1 - q 0 ^ 2`:
    have hq0_lt : |q 0| < 1 := by
      have hsq_mem : WithLp.toLp 2 ![q 0, (p a) 1] ∈ r2bClosedSq (p a) (r_sq a) :=
        ⟨by simpa using hqx, by simp [(hr_sq0 a).le]⟩
      exact (hSq_int a hsq_mem).1
    have hq_lo_strict : q 0 ^ 2 - 1 < q 1 := by
      have hsq_mem : WithLp.toLp 2 ![q 0, (p a) 1 + r_sq a] ∈ r2bClosedSq (p a) (r_sq a) :=
        ⟨by simpa using hqx, by simp [abs_of_pos (hr_sq0 a)]⟩
      have hlt := (hSq_int a hsq_mem).2.1
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
      linarith
    by_cases hq_top : q 1 = 1 - q 0 ^ 2
    · have hq_bdry : q ∈ parabLensBdry2D := ⟨hq0_lt.le, Or.inr hq_top⟩
      rw [hf₁_bdry q hq_bdry] at hqMB
      exact hf₀_top_noMB q hq hq0_lt hq_top hqMB
    · have hq_int : q ∈ parabLensInt2D :=
        ⟨hq0_lt, hq_lo_strict, lt_of_le_of_ne hq.2.2 hq_top⟩
      have hq_orig_int : ψ.toEquiv.symm q ∈ parabLensInt2D := hψsymm_int q hq_int
      have hq_orig_MB : ψ.toEquiv.symm q ∈ P_MB_int := hf₀_MB_int_cover _ hq_orig_int hqMB
      have hne : ψ.toEquiv.symm q ≠ p_orig a := fun h =>
        Set.disjoint_left.mp hDisj_hit_MB (hp_orig_mem a) (h ▸ hq_orig_MB)
      have hgap := hr_max_gap a (ψ.toEquiv.symm q) (Or.inr hq_orig_MB) hne
      simp only [Equiv.apply_symm_apply] at hgap
      linarith [hr_sq_le a, hr_max0 a]
  obtain ⟨f_core, hf_cont, hf_out, hf_bdry, hf_img, hf_vert⟩ :=
    v0_parabLens_sq_cut_and_cap_vert_corridor hf₁_cont hr_sq0 hSq_int hStrip_pw
      hf₁_nobB_out hf₁_noMB_above G hG_cont hG_bdry hG_vert
  refine ⟨f_core, hf_cont, fun q hq => (hf_bdry q hq).trans (hf₁_bdry q hq), ?_, ?_, hf_vert⟩
  · refine Set.disjoint_left.mpr fun y hy hBad => ?_
    rcases hf_img hy with ⟨q, ⟨hq_lens, hq_out⟩, rfl⟩ | hU
    · rcases hBad with hAv | hCl
      · exact Set.disjoint_left.mp (hf₀_avoid.mono_left hf₁_img_sub) ⟨q, hq_lens, rfl⟩ hAv
      · have hmem_hit : ψ.toEquiv.symm q ∈ P_hits := hf₀_hits_cover _ (hψsymm_lens q hq_lens) hCl
        let a : Fin S_hits.card := eH.symm ⟨ψ.toEquiv.symm q, hPhits_fin.mem_toFinset.mpr hmem_hit⟩
        have hpa_eq : p a = q := by
          dsimp only [p, p_orig, a]; simp
        exact hq_out (Set.mem_iUnion.mpr ⟨a, by
          rw [hpa_eq]; exact ⟨by simp [hr_sq0 a], by simp [hr_sq0 a]⟩⟩)
    · rcases Set.mem_iUnion.mp hU with ⟨a, ha⟩
      exact Set.disjoint_left.mp (hG_disj a) ha hBad
  · refine hf_img.trans (Set.union_subset ?_ (Set.iUnion_subset hG_shell))
    exact (Set.image_mono Set.sdiff_subset).trans (hf₁_img_sub.trans hf₀_shell)

end OnePassCorridorDriver

#print axioms v0_vertCorridor_c0_stable
#print axioms v0_resmooth_preserve_vertCorridor
#print axioms v0_torus_collar_clear_open
#print axioms v0_torus_collar_clear_obs_and_KMB
#print axioms v0_stage1_localFill_collar_clear_capBdy
#print axioms v0_stage1_parTorus_collar_clear_foreign_capBdy
#print axioms v0_stage2_basisA_corridor_cap_sq
#print axioms v0_stage2_basisB_corridor_cap_sq
#print axioms v0_exists_parTorus_corridor_cliffRhoSq_gt_pos
#print axioms v0_stage2_parTorus_corridor_of_eq
#print axioms v0_parabLens_sq_cut_and_cap_vert_corridor
#print axioms v0_onePass_corridor_stepC_of_caps

end Poincare4DModern.Core
