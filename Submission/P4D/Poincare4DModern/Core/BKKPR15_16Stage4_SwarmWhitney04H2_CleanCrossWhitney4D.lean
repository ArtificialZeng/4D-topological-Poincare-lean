import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04G_OuterCollar4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07B_PipeTubingEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04H2 — Band-Localized Clean Tubing & Global `CrossGeneric_v4` Lens Family

Given any piece-scale Casson datum `A`, constructs a global smooth Whitney lens family
`SwarmW04H2CleanCrossFamily A` extending `SwarmW04GWholeFamily A` such that every modified lens map
`Ψ k : Euc4 → M` on `Metric.thickening (r_W k) parabLens4D`:
1. Is `C^∞` with bijective `fderiv` everywhere on `Metric.thickening (r_W k) parabLens4D`;
2. Agrees **identically** with the original `(F.W k).Ψ_W` on `Metric.thickening (r_top k) parabLensBdry4D`
   (preserving all collar and corner charts verbatim for sufficiently small `ε_c k`, `r_e k`);
3. Maps ALL of `parabLensInt2D` **100% disjointly from `stage3WhitneyObstacle P A.F`**;
4. Has `stage4PieceRadius_A3 η_fill` control diameter and is globally `LocallyFinite`;
5. Satisfies **FULL FAMILY-WIDE `CrossGeneric_v4`** (`cross_transverse`, `cross_finite_dp`,
   `cross_no_triple`) across ALL `k, l` and ALL interior points `p, q ∈ parabLensInt2D`!

Also exports three reusable geometric engines needed by `04H_Stage3Package4D`:
- `swarmW04H2_coreParam_surj_away_from_bdry`: surjectivity of `swarmW04GCoreParam r_e '' OpenD2`
  onto `parabLensInt2D \ Metric.thickening r_e parabLensBdry2D`;
- `swarmW04H2_thin_disc_interior`: interior normal-fiber thinning fixing `{R ≤ ‖p.1‖}` verbatim;
- `swarmW04H2_splice_disc_into_lens`: open-cover lens splice gluing any disc agreeing with `Ψ_old`
  on `{R_mod ≤ ‖p.1‖}` back into a smooth regular lens map fixing a collar of `parabLensBdry4D`.

All results are 100% unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Lens Geometry, Interior Thinning & Open-Cover Lens Splicing -/

section GeometryThinAndSplice

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma swarmW04H2_isCompact_parabLens4D : IsCompact parabLens4D := by
  have hEq : parabLens4D = swarmW04LensLift '' parabLens2D := by
    ext x; constructor
    · rintro ⟨h0, h3, h1, h2a, h2b⟩
      refine ⟨WithLp.toLp 2 ![x 1, x 2], ⟨h1, h2a, h2b⟩, ?_⟩
      ext i; fin_cases i <;> simp [swarmW04LensLift, h0, h3]
    · rintro ⟨p, ⟨h1, h2a, h2b⟩, rfl⟩
      exact ⟨rfl, rfl, h1, h2a, h2b⟩
  rw [hEq]
  exact isCompact_parabLens2D.image swarmW04_contDiff_lensLift.continuous

lemma swarmW04H2_lensLift_dist_eq (p q : Euc 2) :
    dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖swarmW04LensLift p - swarmW04LensLift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [swarmW04LensLift, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma swarmW04H2_lensLift_mem_thickening_bdry_iff {r : ℝ} (p : Euc 2) :
    swarmW04LensLift p ∈ Metric.thickening r parabLensBdry4D ↔
      p ∈ Metric.thickening r parabLensBdry2D := by
  rw [Metric.mem_thickening_iff, Metric.mem_thickening_iff]
  constructor
  · rintro ⟨q4, ⟨hq0, hq3, hq1, hq2⟩, hd⟩
    refine ⟨WithLp.toLp 2 ![q4 1, q4 2], ⟨hq1, hq2⟩, ?_⟩
    have hqeq : swarmW04LensLift (WithLp.toLp 2 ![q4 1, q4 2]) = q4 := by
      ext i; fin_cases i <;> simp [swarmW04LensLift, hq0, hq3]
    rwa [← swarmW04H2_lensLift_dist_eq, hqeq]
  · rintro ⟨q2, ⟨hq1, hq2⟩, hd⟩
    refine ⟨swarmW04LensLift q2, ⟨rfl, rfl, hq1, hq2⟩, ?_⟩
    rwa [swarmW04H2_lensLift_dist_eq]

lemma swarmW04H2_parabLensInt2D_iff (p : Euc 2) :
    p ∈ parabLensInt2D ↔ p 0 ^ 2 + |p 1| < 1 := by
  constructor
  · rintro ⟨_, h1, h2⟩
    have habs : |p 1| < 1 - p 0 ^ 2 := abs_lt.mpr ⟨by linarith, h2⟩
    linarith
  · intro h
    have h0sq : p 0 ^ 2 < 1 := by linarith [abs_nonneg (p 1)]
    have h0 : |p 0| < 1 := by
      rw [← sq_abs] at h0sq
      nlinarith [abs_nonneg (p 0)]
    have h1 : |p 1| < 1 - p 0 ^ 2 := by linarith
    exact ⟨h0, by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2⟩

lemma swarmW04H2_parabLensInt2D_convex : Convex ℝ parabLensInt2D := by
  intro x hx y hy a b ha hb hab
  rw [swarmW04H2_parabLensInt2D_iff] at hx hy ⊢
  have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hsq : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
    nlinarith
  have h1 : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hsum : a * (x 0 ^ 2 + |x 1|) + b * (y 0 ^ 2 + |y 1|) < 1 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_lt : a * (x 0 ^ 2 + |x 1|) < a * 1 := mul_lt_mul_of_pos_left hx ha_pos
      have hb_le : b * (y 0 ^ 2 + |y 1|) ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  change (a * x 0 + b * y 0) ^ 2 + |a * x 1 + b * y 1| < 1
  linarith

lemma swarmW04H2_ball_half_subset_parabLensInt2D :
    Metric.ball (0 : Euc 2) (1 / 2) ⊆ parabLensInt2D := by
  intro p hp
  rw [mem_ball_zero_iff] at hp
  rw [swarmW04H2_parabLensInt2D_iff]
  have h0 : |p 0| < 1 / 2 := (show |p 0| ≤ ‖p‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0).trans_lt hp
  have h1 : |p 1| < 1 / 2 := (show |p 1| ≤ ‖p‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 1).trans_lt hp
  have h0sq : p 0 ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
  linarith

lemma swarmW04H2_ball_subset_parabLensInt2D_of_not_thickening {r_e : ℝ} (_hr : 0 < r_e)
    {p : Euc 2} (hp : p ∈ parabLensInt2D) (hnot : p ∉ Metric.thickening r_e parabLensBdry2D) :
    Metric.ball p r_e ⊆ parabLensInt2D := by
  intro q hq
  by_contra hq_not
  let f : ℝ → ℝ := fun t => (p + t • (q - p)) 0 ^ 2 + |(p + t • (q - p)) 1| - 1
  have hf_cont : Continuous f := by
    have hγ : Continuous (fun t : ℝ => p + t • (q - p)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : Continuous (fun t : ℝ => (p + t • (q - p)) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hγ
    have h1 : Continuous (fun t : ℝ => (p + t • (q - p)) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hγ
    exact ((h0.pow 2).add h1.abs).sub continuous_const
  have hf0 : f 0 < 0 := by
    have hlt := (swarmW04H2_parabLensInt2D_iff p).mp hp
    simp only [f, zero_smul, add_zero]; linarith
  have hf1 : 0 ≤ f 1 := by
    have hge : ¬ (q 0 ^ 2 + |q 1| < 1) := mt (swarmW04H2_parabLensInt2D_iff q).mpr hq_not
    push Not at hge
    simp only [f, one_smul, add_sub_cancel]; linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont.continuousOn
    ⟨hf0.le, hf1⟩
  let z : Euc 2 := p + t • (q - p)
  have hz_eq : z 0 ^ 2 + |z 1| = 1 := by dsimp only [f, z] at hft ⊢; linarith
  have hz_bdry : z ∈ parabLensBdry2D := by
    refine ⟨?_, ?_⟩
    · have h0sq : z 0 ^ 2 ≤ 1 := by linarith [abs_nonneg (z 1)]
      rw [← sq_abs] at h0sq; nlinarith [abs_nonneg (z 0)]
    · rcases le_or_gt 0 (z 1) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hz_eq; exact Or.inr (by linarith)
      · rw [abs_of_neg hneg] at hz_eq; exact Or.inl (by linarith)
  have hdist : dist p z < r_e := by
    rw [dist_eq_norm, show p - z = -(t • (q - p)) by simp [z], norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hqp : ‖q - p‖ < r_e := by rwa [Metric.mem_ball, dist_eq_norm] at hq
    nlinarith [ht.2, norm_nonneg (q - p)]
  exact hnot (Metric.mem_thickening_iff.mpr ⟨z, hz_bdry, hdist⟩)

lemma swarmW04H2_coreParam_zero {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    swarmW04GCoreParam r_e 0 = 0 := by
  unfold swarmW04GCoreParam
  rw [smul_zero]
  have hrad0 : close2RadU 0 = 0 := by simp [close2RadU]
  rw [hrad0]
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  unfold close2Psi2
  rw [close2Psi2Pre_zero hα]
  have hoc0 : close2OuterCompress (close2Alpha2 r_e) 0 = 0 := by
    refine close2OuterCompress_eq_self_of_le ?_
    simp; linarith
  rw [hoc0]
  unfold close2InnerPush
  rw [close2TStar_zero]
  ext i; fin_cases i <;> simp

lemma swarmW04H2_isOpen_coreParam_image {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    IsOpen (swarmW04GCoreParam r_e '' OpenD2) := by
  let f : Euc 2 → Euc 2 := swarmW04GCoreParam r_e
  have hf_cd : ContDiff ℝ ∞ f := swarmW04G_contDiff_coreParam hr hr4
  have hf_bij : ∀ u : Euc 2, Function.Bijective (fderiv ℝ f u) :=
    fun u => (swarmW04G_bijective_fderiv_coreParam hr hr4 u).2
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ f u)
      (LinearMap.ker_eq_bot.mpr (hf_bij u).1)
      (LinearMap.range_eq_top.mpr (hf_bij u).2)
  have hstrict : HasStrictFDerivAt f (L : Euc 2 →L[ℝ] Euc 2) u :=
    (hf_cd.contDiffAt (x := u)).hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph f
  have hU_open : IsOpen (ph '' (ph.source ∩ OpenD2)) :=
    (ph.isOpen_image_iff_of_subset_source Set.inter_subset_left).mpr (ph.open_source.inter Metric.isOpen_ball)
  have hmem : f u ∈ ph '' (ph.source ∩ OpenD2) :=
    ⟨u, ⟨hstrict.mem_toOpenPartialHomeomorph_source, hu⟩, rfl⟩
  have hsub : ph '' (ph.source ∩ OpenD2) ⊆ f '' OpenD2 := by
    rintro _ ⟨v, ⟨_, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds hmem) hsub

/-- **Core Parametrization Surjectivity Away From the Lens Boundary**:
For `0 < r_e ≤ 1/4`, EVERY interior lens point `p ∈ parabLensInt2D \ Metric.thickening r_e parabLensBdry2D`
lies in the open image `swarmW04GCoreParam r_e '' OpenD2`! -/
theorem swarmW04H2_coreParam_surj_away_from_bdry {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {p : Euc 2} (hp : p ∈ parabLensInt2D) (hnot : p ∉ Metric.thickening r_e parabLensBdry2D) :
    p ∈ swarmW04GCoreParam r_e '' OpenD2 := by
  let f : Euc 2 → Euc 2 := swarmW04GCoreParam r_e
  have hf_cd : ContDiff ℝ ∞ f := swarmW04G_contDiff_coreParam hr hr4
  have hU_open : IsOpen (f '' OpenD2) := swarmW04H2_isOpen_coreParam_image hr hr4
  have h0_mem : (0 : Euc 2) ∈ f '' OpenD2 :=
    ⟨0, by simp [OpenD2], swarmW04H2_coreParam_zero hr hr4⟩
  have hcl_sub : closure (f '' OpenD2) ⊆ f '' ClosedD2 :=
    closure_minimal (Set.image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : Euc 2) 1).image hf_cd.continuous).isClosed
  have hfr_sub : frontier (f '' OpenD2) ⊆ Metric.thickening r_e parabLensBdry2D := by
    intro q hq
    obtain ⟨u, hu_cl, rfl⟩ := hcl_sub hq.1
    have hu_not_open : u ∉ OpenD2 := fun huo => hq.2 (hU_open.interior_eq.symm ▸ ⟨u, huo, rfl⟩)
    have hu_norm : ‖u‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp hu_cl)
        (le_of_not_gt (by simpa [OpenD2, mem_ball_zero_iff] using hu_not_open))
    exact Metric.thickening_mono (by linarith) _ (swarmW04G_coreParam_bdry_mem_thickening hr hr4 hu_norm)
  have hball_p : Metric.ball p r_e ⊆ parabLensInt2D :=
    swarmW04H2_ball_subset_parabLensInt2D_of_not_thickening hr hp hnot
  have hray_not_thick : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • p ∉ Metric.thickening r_e parabLensBdry2D := by
    intro t ht hthick
    obtain ⟨q, hq_bdry, hdist⟩ := Metric.mem_thickening_iff.mp hthick
    let v : Euc 2 := q - t • p
    have hv_lt : ‖v‖ < r_e := by rwa [dist_comm, dist_eq_norm] at hdist
    have hv_half : v ∈ Metric.ball (0 : Euc 2) (1 / 2) := by
      rw [mem_ball_zero_iff]; linarith
    have hpv : p + v ∈ Metric.ball p r_e := by
      rw [Metric.mem_ball, dist_eq_norm]; simpa [add_sub_cancel_left] using hv_lt
    have hq_eq : q = (1 - t) • v + t • (p + v) := by
      simp only [v, smul_sub, smul_add, sub_smul, one_smul]; abel
    have hq_int : q ∈ parabLensInt2D := by
      rw [hq_eq]
      exact swarmW04H2_parabLensInt2D_convex (swarmW04H2_ball_half_subset_parabLensInt2D hv_half)
        (hball_p hpv) (by linarith [ht.2]) ht.1 (by ring)
    rcases hq_bdry.2 with hF | hG
    · linarith [hq_int.2.1]
    · linarith [hq_int.2.2]
  -- Connectedness of `[0, 1]` along `t ↦ t • p`
  let γ : ℝ → Euc 2 := fun t => t • p
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let A : Set ℝ := γ ⁻¹' (f '' OpenD2)
  let B : Set ℝ := γ ⁻¹' (closure (f '' OpenD2))ᶜ
  have hA_open : IsOpen A := hU_open.preimage hγ_cont
  have hB_open : IsOpen B := isClosed_closure.isOpen_compl.preimage hγ_cont
  have hI_sub : Set.Icc (0 : ℝ) 1 ⊆ A ∪ B := by
    intro t ht
    by_cases hmem : γ t ∈ f '' OpenD2
    · exact Or.inl hmem
    · right
      intro hcl
      have hfr : γ t ∈ frontier (f '' OpenD2) := ⟨hcl, by rwa [hU_open.interior_eq]⟩
      exact hray_not_thick t ht (hfr_sub hfr)
  have hAB_disj : Set.Icc (0 : ℝ) 1 ∩ (A ∩ B) = ∅ := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hA hB; exact hB (subset_closure hA)
  have h0_in : (Set.Icc (0 : ℝ) 1 ∩ A).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [A, γ] using h0_mem⟩
  have hB_empty : ¬ (Set.Icc (0 : ℝ) 1 ∩ B).Nonempty := by
    intro hBne
    exact ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) A B hA_open hB_open hI_sub h0_in hBne).ne_empty hAB_disj
  have h1_mem : (1 : ℝ) ∈ A ∪ B := hI_sub ⟨zero_le_one, le_rfl⟩
  rcases h1_mem with h1A | h1B
  · simpa [A, γ] using h1A
  · exact absurd ⟨1, ⟨zero_le_one, le_rfl⟩, h1B⟩ hB_empty

lemma swarmW04H2_close2CollarEmbed_coords_zero_iff {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (x : Euc4) :
    close2CollarEmbed r_e x 0 = 0 ∧ close2CollarEmbed r_e x 3 = 0 ↔ (euc4ToEuc2Prod x).2 = 0 := by
  have hσ : close2SigmaV r_e ≠ 0 := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2.ne'
  have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
  have h0_eq : close2CollarEmbed r_e x 0 =
      close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 := by
    simp [close2CollarEmbed, close2ToStraightW, close2Straighten]
  have h3_eq : close2CollarEmbed r_e x 3 =
      close2SigmaV r_e * close2RadV close2EtaH (euc4ToEuc2Prod x).2 1 := by
    simp [close2CollarEmbed, close2ToStraightW, close2Straighten]
  rw [h0_eq, h3_eq]
  constructor
  · rintro ⟨h0, h3⟩
    have hr0 : close2RadV close2EtaH (euc4ToEuc2Prod x).2 0 = 0 := (mul_eq_zero.mp h0).resolve_left hσ
    have hr1 : close2RadV close2EtaH (euc4ToEuc2Prod x).2 1 = 0 := (mul_eq_zero.mp h3).resolve_left hσ
    have hreq : close2RadV close2EtaH (euc4ToEuc2Prod x).2 = close2RadV close2EtaH 0 := by
      rw [hv0]; ext i; fin_cases i <;> assumption
    exact injective_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const]) hreq
  · intro hv
    rw [hv, hv0]; simp

/-! ### Localized Interior Normal-Fiber Thinning (Fixing `{R ≤ ‖p.1‖}` Verbatim) -/

/-- Smooth radial normal-thinning weight: `= s` on `‖x‖² ≤ a`, `= 1` on `R² ≤ ‖x‖²`. -/
def swarmW04H2ThinWeight (s a R : ℝ) (x : Euc 2) : ℝ :=
  s + (1 - s) * Real.smoothTransition ((‖x‖ ^ 2 - a) / (R ^ 2 - a))

lemma swarmW04H2_thinWeight_contDiff (s a R : ℝ) :
    ContDiff ℝ ∞ (swarmW04H2ThinWeight s a R) := by
  unfold swarmW04H2ThinWeight
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)))

lemma swarmW04H2_thinWeight_eq_one {s a R : ℝ} (ha : a < R ^ 2) {x : Euc 2} (hx : R ^ 2 ≤ ‖x‖ ^ 2) :
    swarmW04H2ThinWeight s a R x = 1 := by
  unfold swarmW04H2ThinWeight
  have hden : 0 < R ^ 2 - a := by linarith
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hden]; linarith)]
  ring

lemma swarmW04H2_thinWeight_eq_s {s a R : ℝ} (ha : a < R ^ 2) {x : Euc 2} (hx : ‖x‖ ^ 2 ≤ a) :
    swarmW04H2ThinWeight s a R x = s := by
  unfold swarmW04H2ThinWeight
  have hden : 0 < R ^ 2 - a := by linarith
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)]
  ring

lemma swarmW04H2_thinWeight_bounds {s a R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (x : Euc 2) :
    0 < swarmW04H2ThinWeight s a R x ∧ s ≤ swarmW04H2ThinWeight s a R x ∧
      swarmW04H2ThinWeight s a R x ≤ 1 := by
  unfold swarmW04H2ThinWeight
  have h0 := Real.smoothTransition.nonneg ((‖x‖ ^ 2 - a) / (R ^ 2 - a))
  have h1 := Real.smoothTransition.le_one ((‖x‖ ^ 2 - a) / (R ^ 2 - a))
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Normal-fiber rescaling diffeomorphism `(x, w) ↦ (x, σ(x) • w)` fixing `{R ≤ ‖x‖}` verbatim. -/
def swarmW04H2ThinMap (s a R : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    swarmW04H2ThinWeight s a R (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)

def swarmW04H2ThinMapInv (s a R : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
    (swarmW04H2ThinWeight s a R (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)

lemma swarmW04H2_thinMap_contDiff (s a R : ℝ) : ContDiff ℝ ∞ (swarmW04H2ThinMap s a R) :=
  swarmW04C_contDiff_euc2ProdToEuc4.comp (swarmW04C_contDiff_fst.prodMk
    (((swarmW04H2_thinWeight_contDiff s a R).comp swarmW04C_contDiff_fst).smul swarmW04C_contDiff_snd))

lemma swarmW04H2_thinMap_bij {s a R : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (z : Euc4) :
    Function.Bijective (fderiv ℝ (swarmW04H2ThinMap s a R) z) := by
  have hinv_cd : ContDiff ℝ ∞ (swarmW04H2ThinMapInv s a R) :=
    swarmW04C_contDiff_euc2ProdToEuc4.comp (swarmW04C_contDiff_fst.prodMk
      ((((swarmW04H2_thinWeight_contDiff s a R).comp swarmW04C_contDiff_fst).inv
        fun _ => (swarmW04H2_thinWeight_bounds hs hs1 _).1.ne').smul swarmW04C_contDiff_snd))
  have hcomp : swarmW04H2ThinMapInv s a R ∘ swarmW04H2ThinMap s a R = id := by
    funext w
    unfold swarmW04H2ThinMapInv swarmW04H2ThinMap
    simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [smul_smul, inv_mul_cancel₀ (swarmW04H2_thinWeight_bounds hs hs1 _).1.ne', one_smul,
      Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    rfl
  have hc := fderiv_comp z (hinv_cd.differentiable (by simp) (swarmW04H2ThinMap s a R z))
    ((swarmW04H2_thinMap_contDiff s a R).differentiable (by simp) z)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (swarmW04H2ThinMap s a R) z).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₁) hc
    have h2 := congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ (swarmW04H2ThinMap s a R) z v₁ = fderiv ℝ (swarmW04H2ThinMap s a R) z v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [SecondCountableTopology M] in
set_option maxHeartbeats 400000 in
/-- **Band-Preserving Interior Normal Thinning**:
Given a regular framed disc `D`, a radius `0 < R ≤ 1`, and a closed set `Z` avoided by `D.core`
on `{‖x‖ ≤ R}` and by `D.framing` on `{R ≤ ‖p.1‖}`, produces a thinned regular framed disc `D'` on
the SAME boundary `b` with:
- `D'.core = D.core` everywhere;
- `D'.framing p = D.framing p` identically for ALL `R ≤ ‖p.1‖`;
- `Set.range D'.framing ⊆ Set.range D.framing`;
- `Disjoint (Set.range D'.framing) Z`! -/
theorem swarmW04H2_thin_disc_interior {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (hD_bij : SwarmW04EDiscBij D)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    {Z : Set M} (hZ_closed : IsClosed Z)
    (hcore : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ R → D.core x ∉ Z)
    (hband : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D.framing p ∉ Z) :
    ∃ D' : CInfFramedDisc b,
      D'.core = D.core ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = D.framing p) ∧
      Set.range D'.framing ⊆ Set.range D.framing ∧
      SwarmW04EDiscBij D' ∧
      Disjoint (Set.range D'.framing) Z := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Compactness finds `0 < a < R²` such that `{a ≤ ‖p.1‖²}` already avoids `Z`
  have ha_ex : ∃ a : ℝ, 0 < a ∧ a < R ^ 2 ∧
      ∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ ^ 2 → D.framing p ∉ Z := by
    let B : Set StandardHandle := D.framing ⁻¹' Z
    have hB_cpt : IsCompact B := (hZ_closed.preimage D.framing.continuous).isCompact
    by_cases hne : B.Nonempty
    · obtain ⟨pm, hpm_in, hpm_max⟩ :=
        hB_cpt.exists_isMaxOn hne ((continuous_subtype_val.comp continuous_fst).norm.pow 2).continuousOn
      have hpm_lt : ‖(pm.1 : Euc 2)‖ < R := by
        by_contra hge; push Not at hge
        exact hband pm hge hpm_in
      have hpm_sq_lt : ‖(pm.1 : Euc 2)‖ ^ 2 < R ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (pm.1 : Euc 2)]) hpm_lt
      set a : ℝ := (‖(pm.1 : Euc 2)‖ ^ 2 + R ^ 2) / 2 with ha_def
      refine ⟨a, by nlinarith [ha_def, sq_nonneg ‖(pm.1 : Euc 2)‖, sq_pos_of_pos hR_pos],
        by linarith [ha_def], fun p hp hpZ => ?_⟩
      have hle : ‖(p.1 : Euc 2)‖ ^ 2 ≤ ‖(pm.1 : Euc 2)‖ ^ 2 := hpm_max hpZ
      linarith [ha_def]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨R ^ 2 / 2, by positivity, by nlinarith [sq_pos_of_pos hR_pos], fun p _ hpZ => ?_⟩
      have : p ∈ (∅ : Set StandardHandle) := hne ▸ hpZ
      exact this
  obtain ⟨a, ha_pos, ha_lt, ha_avoid⟩ := ha_ex
  -- Step 2: Compactness finds `0 < s ≤ 1` such that `D.framing (u, s • v) ∉ Z` for `‖u‖² ≤ a`
  let A_base : Set ClosedD2 := {u : ClosedD2 | ‖(u : Euc 2)‖ ^ 2 ≤ a}
  have hA_cpt : IsCompact A_base :=
    (isClosed_le ((continuous_subtype_val.norm).pow 2) continuous_const).isCompact
  have hs_ex : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ (u : ClosedD2) (v : ClosedD2), ‖(u : Euc 2)‖ ^ 2 ≤ a →
        D.extMap (euc2ProdToEuc4 ((u : Euc 2), s • (v : Euc 2))) ∉ Z := by
    let F : (ClosedD2 × ClosedD2) × ℝ → M := fun p =>
      D.extMap (euc2ProdToEuc4 ((p.1.1 : Euc 2), p.2 • (p.1.2 : Euc 2)))
    have hF_cont : Continuous F :=
      D.contMDiff_extMap.continuous.comp (swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_snd.smul (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))))
    let K_uv : Set (ClosedD2 × ClosedD2) := A_base ×ˢ Set.univ
    have hK_cpt : IsCompact K_uv := hA_cpt.prod isCompact_univ
    have hslice : K_uv ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ F ⁻¹' Zᶜ := by
      rintro ⟨⟨u, v⟩, t⟩ ⟨⟨hu, _⟩, rfl⟩
      change D.extMap (euc2ProdToEuc4 ((u : Euc 2), (0 : ℝ) • (v : Euc 2))) ∉ Z
      rw [zero_smul]
      change discCoreMap4D D u.1 ∉ Z
      rw [discCoreMap4D_eq_core D u]
      have huR : ‖(u : Euc 2)‖ ≤ R := by
        have hsq : ‖(u : Euc 2)‖ ^ 2 ≤ R ^ 2 := hu.trans ha_lt.le
        nlinarith [norm_nonneg (u : Euc 2), hR_pos]
      exact hcore u huR
    obtain ⟨U, V, _, hV_open, hKU, h0V, hUV⟩ :=
      generalized_tube_lemma hK_cpt isCompact_singleton (hZ_closed.isOpen_compl.preimage hF_cont) hslice
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open 0 (h0V rfl)
    let s : ℝ := min (δ / 2) 1
    refine ⟨s, lt_min (half_pos hδ_pos) zero_lt_one, min_le_right _ _, fun u v hu => ?_⟩
    have hs_mem : s ∈ V := hδ_sub (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hδ_pos) zero_lt_one)]
      linarith [min_le_left (δ / 2) 1])
    have hmem_U : (u, v) ∈ U := hKU (Set.mk_mem_prod hu (Set.mem_univ v))
    exact hUV (Set.mk_mem_prod hmem_U hs_mem)
  obtain ⟨s, hs_pos, hs_le1, hs_avoid⟩ := hs_ex
  -- Step 3: Build thinned disc `D'` with `extMap := D.extMap ∘ swarmW04H2ThinMap s a R`
  let thinH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨swarmW04H2ThinWeight s a R (p.1 : Euc 2) • (p.2 : Euc 2), by
      have hb := swarmW04H2_thinWeight_bounds (a := a) (R := R) hs_pos hs_le1 p.1.1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hb.1]
      nlinarith [norm_le_one_of_closedD2 p.2, norm_nonneg (p.2 : Euc 2)]⟩)
  have hthinH_eq : ∀ p : StandardHandle,
      swarmW04H2ThinMap s a R (handleToEuc4 p) = handleToEuc4 (thinH p) := fun p => by
    unfold swarmW04H2ThinMap thinH; rw [euc4ToEuc2Prod_handleToEuc4]; rfl
  have hthinH_inj : Function.Injective thinH := fun p q hEq => by
    have h1 : p.1 = q.1 := (Prod.mk.inj hEq).1
    have h2 : swarmW04H2ThinWeight s a R (p.1 : Euc 2) • (p.2 : Euc 2) =
        swarmW04H2ThinWeight s a R (q.1 : Euc 2) • (q.2 : Euc 2) :=
      congrArg Subtype.val (Prod.mk.inj hEq).2
    rw [h1] at h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2)
      (swarmW04H2_thinWeight_bounds (a := a) (R := R) hs_pos hs_le1 q.1.1).1.ne' h2))
  have hthinH_cont : Continuous thinH :=
    continuous_fst.prodMk (Continuous.subtype_mk
      (((swarmW04H2_thinWeight_contDiff s a R).continuous.comp
        (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)) _)
  let D' : CInfFramedDisc b := {
    framing := ⟨fun p => D.framing (thinH p), D.framing.continuous.comp hthinH_cont⟩
    agrees_boundary := fun p => by
      have hw1 : swarmW04H2ThinWeight s a R (p.1.1 : Euc 2) = 1 := by
        refine swarmW04H2_thinWeight_eq_one ha_lt ?_
        have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        rw [h1, one_pow]; nlinarith [hR_pos, hR_le]
      have htp : thinH p.1 = p.1 :=
        Prod.ext rfl (Subtype.ext (by change _ • _ = _; rw [hw1, one_smul]))
      change D.framing (thinH p.1) = b.map p
      rw [htp]; exact D.agrees_boundary p
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨thinH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := D.locally_injective (thinH p)
      exact ⟨thinH ⁻¹' U, hthinH_cont.continuousAt.preimage_mem_nhds hU,
        fun q₁ h₁ q₂ h₂ hEq => hthinH_inj (hUinj h₁ h₂ hEq)⟩
    extMap := D.extMap ∘ swarmW04H2ThinMap s a R
    contMDiff_extMap := D.contMDiff_extMap.comp (swarmW04H2_thinMap_contDiff s a R).contMDiff
    extMap_eq := fun p => by
      change D.extMap (swarmW04H2ThinMap s a R (handleToEuc4 p)) = D.framing (thinH p)
      rw [hthinH_eq p, D.extMap_eq]
  }
  refine ⟨D', ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change D.framing (thinH (x, ⟨0, _⟩)) = D.framing (x, ⟨0, _⟩)
    congr 1
    exact Prod.ext rfl (Subtype.ext (by change _ • (0 : Euc 2) = 0; rw [smul_zero]))
  · intro p hp
    have hw1 : swarmW04H2ThinWeight s a R (p.1 : Euc 2) = 1 :=
      swarmW04H2_thinWeight_eq_one ha_lt (by nlinarith [hR_pos])
    have htp : thinH p = p :=
      Prod.ext rfl (Subtype.ext (by change _ • _ = _; rw [hw1, one_smul]))
    change D.framing (thinH p) = D.framing p; rw [htp]
  · rintro _ ⟨p, rfl⟩; exact ⟨thinH p, rfl⟩
  · intro p
    have hval : (D'.extMap (handleToEuc4 p)) = D.extMap (handleToEuc4 (thinH p)) := by
      change D.extMap (swarmW04H2ThinMap s a R (handleToEuc4 p)) = _; rw [hthinH_eq p]
    have hd_thin := (swarmW04H2_thinMap_contDiff s a R).differentiable (by simp) (handleToEuc4 p)
    have hbij_D : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (swarmW04H2ThinMap s a R (handleToEuc4 p))) ∘ D.extMap)
          (swarmW04H2ThinMap s a R (handleToEuc4 p))) := by
      rw [hthinH_eq p]; exact hD_bij (thinH p)
    exact swarmW04D_bij_comp (D.contMDiff_extMap _) hbij_D hd_thin
      (swarmW04H2_thinMap_bij hs_pos hs_le1 (handleToEuc4 p))
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hpZ
    by_cases hle : ‖(p.1 : Euc 2)‖ ^ 2 ≤ a
    · have hws : swarmW04H2ThinWeight s a R (p.1 : Euc 2) = s :=
        swarmW04H2_thinWeight_eq_s ha_lt hle
      have hEq : D'.framing p = D.extMap (euc2ProdToEuc4 ((p.1 : Euc 2), s • (p.2 : Euc 2))) := by
        rw [← D'.extMap_eq p]
        change D.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
          swarmW04H2ThinWeight s a R (euc4ToEuc2Prod (handleToEuc4 p)).1 •
            (euc4ToEuc2Prod (handleToEuc4 p)).2)) = _
        rw [euc4ToEuc2Prod_handleToEuc4, hws]
      exact hs_avoid p.1 p.2 hle (hEq ▸ hpZ)
    · push Not at hle
      exact ha_avoid (thinH p) hle.le hpZ

/-! ### Reusable Open-Cover Lens Splicing Engine -/

lemma swarmW04H2_handleMapLin_bij {r_in : ℝ} (hr : 0 < r_in) (hr4 : r_in ≤ 1 / 4) :
    ContDiff ℝ ∞ (swarmW04GHandleMapLin r_in) ∧
    Function.Injective (swarmW04GHandleMapLin r_in) ∧
    ∀ z : Euc4, Function.Bijective (fderiv ℝ (swarmW04GHandleMapLin r_in) z) := by
  let halfL : Euc4 →L[ℝ] Euc4 :=
    (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
      ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)).prodMap
        (ContinuousLinearMap.id ℝ (Euc 2))).comp (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))
  have hhalf_bij : Function.Bijective halfL := by
    have hs : Function.Bijective ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) := by
      refine ⟨fun x y h => smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) (by simpa using h),
        fun y => ⟨(2 : ℝ) • y, by simp [smul_smul]⟩⟩
    have hprod : Function.Bijective
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ContinuousLinearMap.id ℝ (Euc 2))) := by
      rw [ContinuousLinearMap.coe_prodMap']
      exact hs.prodMap ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    exact euc4ProdCLE.symm.bijective.comp (hprod.comp euc4ProdCLE.bijective)
  have hEq : swarmW04GHandleMapLin r_in = close2CollarEmbed r_in ∘ halfL := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hEq]; exact (contDiff_close2CollarEmbed hr hr4).comp halfL.contDiff
  · rw [hEq]; exact (injective_close2CollarEmbed hr hr4).comp hhalf_bij.1
  · intro z
    rw [hEq]
    have hd1 := (contDiff_close2CollarEmbed hr hr4).differentiable (by simp) (halfL z)
    have hd2 := halfL.differentiableAt (x := z)
    rw [fderiv_comp z hd1 hd2, halfL.fderiv, ContinuousLinearMap.coe_comp]
    exact (bijective_fderiv_close2CollarEmbed hr hr4 _).comp hhalf_bij

omit [SecondCountableTopology M] in
/-- **Open-Cover Lens Splice**:
Given any smooth regular lens map `Ψ_old` on `Metric.thickening r_W parabLens4D` and a smooth regular
framed disc `D_new` agreeing with `Ψ_old ∘ swarmW04GHandleMap r_in` on `{R_mod ≤ ‖p.1‖}`
(`0 < R_mod < 1`), glues `D_new` into `Ψ_old` to produce `(r_W_new, r_top_new, Ψ_new)` that:
- is `C^∞` and regular (`bij_fderiv`) on `Metric.thickening r_W_new parabLens4D`,
- equals `Ψ_old` identically on `Metric.thickening r_top_new parabLensBdry4D`,
- equals `D_new.core ⟨u, _⟩` at `swarmW04LensLift (swarmW04GCoreParam r_in u)` for every `u ∈ OpenD2`,
- equals `Ψ_old (swarmW04LensLift p)` for every `p ∈ parabLensInt2D \ swarmW04GCoreParam r_in '' OpenD2`,
- satisfies `Ψ_new '' Metric.thickening r_W_new parabLens4D ⊆ Ψ_old '' Metric.thickening r_W parabLens4D ∪ Set.range D_new.framing`! -/
theorem swarmW04H2_splice_disc_into_lens
    {K : Set M} {b : FramedDiskBoundary M K}
    {r_W r_in R_mod : ℝ} (hrW : 0 < r_W) (hr_in : 0 < r_in) (hr_in4 : r_in ≤ 1 / 4)
    (_hR_pos : 0 < R_mod) (hR_lt1 : R_mod < 1)
    (Ψ_old : Euc4 → M)
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_old (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_old z) ∘ Ψ_old) z))
    (D_new : CInfFramedDisc b) (hD_bij : SwarmW04EDiscBij D_new)
    (hD_agree : ∀ p : StandardHandle, R_mod ≤ ‖(p.1 : Euc 2)‖ →
      D_new.framing p = Ψ_old (swarmW04GHandleMap r_in (handleToEuc4 p))) :
    ∃ (r_W_new r_top_new : ℝ) (Ψ_new : Euc4 → M),
      0 < r_W_new ∧ r_W_new ≤ r_W ∧
      0 < r_top_new ∧ r_top_new ≤ min r_W_new r_in ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_new (Metric.thickening r_W_new parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_W_new parabLens4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_new z) ∘ Ψ_new) z)) ∧
      (∀ z ∈ Metric.thickening r_top_new parabLensBdry4D, Ψ_new z = Ψ_old z) ∧
      (∀ u : Euc 2, ∀ hu : u ∈ OpenD2,
        Ψ_new (swarmW04LensLift (swarmW04GCoreParam r_in u)) =
          D_new.core ⟨u, Metric.ball_subset_closedBall hu⟩) ∧
      (∀ p ∈ parabLensInt2D, p ∉ swarmW04GCoreParam r_in '' OpenD2 →
        Ψ_new (swarmW04LensLift p) = Ψ_old (swarmW04LensLift p)) ∧
      Ψ_new '' Metric.thickening r_W_new parabLens4D ⊆
        Ψ_old '' Metric.thickening r_W parabLens4D ∪ Set.range D_new.framing := by
  classical
  let H : Euc4 → Euc4 := swarmW04GHandleMapLin r_in
  obtain ⟨hH_cd, hH_inj, hH_bij⟩ := swarmW04H2_handleMapLin_bij hr_in hr_in4
  obtain ⟨e_H, he_max, he_src_img, he_tgt, he_symm, he_left⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv (M := Euc4) isOpen_univ
      hH_cd.contMDiff.contMDiffOn (fun _ _ _ _ h => hH_inj h)
      (fun z _ => by simpa [chartAt, Function.comp_def] using hH_bij z)
  have he_src : e_H.source = Set.range H := by
    simpa [Set.image_univ] using he_src_img
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_H e_H.source :=
    contMDiffOn_of_mem_maximalAtlas he_max
  have he_inv : ∀ z : Euc4, e_H (H z) = z := fun z => he_left z trivial
  have he_cdOn : ContDiffOn ℝ ∞ e_H e_H.source := contMDiffOn_iff_contDiffOn.mp he_sm
  have he_bij' : ∀ y ∈ e_H.source, Function.Bijective (fderiv ℝ e_H y) := fun y hy => by
    have hcomp : H ∘ e_H =ᶠ[𝓝 y] id := by
      filter_upwards [e_H.open_source.mem_nhds hy] with w hw
      change swarmW04GHandleMapLin r_in (e_H w) = w
      rw [← he_symm (e_H w) trivial]
      exact e_H.left_inv hw
    have hfd := fderiv_comp y (hH_cd.differentiable (by simp) (e_H y))
      ((he_cdOn.contDiffAt (e_H.open_source.mem_nhds hy)).differentiableAt (by simp))
    rw [hcomp.fderiv_eq, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ e_H y) := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  -- Open inner bidisc image `U_in`, compact core `K_core`, compact shell `K_shell`
  let B_open : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
  have hB_open : IsOpen B_open :=
    (isOpen_lt swarmW04C_contDiff_fst.continuous.norm continuous_const).inter
      (isOpen_lt swarmW04C_contDiff_snd.continuous.norm continuous_const)
  let U_in : Set Euc4 := H '' B_open
  have hU_in_open : IsOpen U_in := by
    have hEq : U_in = e_H.symm '' B_open := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, he_symm z trivial⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (he_symm z trivial).symm⟩
    rw [hEq]
    exact (e_H.symm.isOpen_image_iff_of_subset_source (by rw [e_H.symm_source, he_tgt]; exact Set.subset_univ _)).mpr hB_open
  have hU_sub_src : U_in ⊆ e_H.source := by
    rw [he_src]; rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  let K_core_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ R_mod ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 / 2}
  let K_shell_dom : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ R_mod ∧
    1 / 2 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hK_core_cpt : IsCompact (H '' K_core_dom) := by
    have hdom : IsCompact K_core_dom := by
      have hEq : K_core_dom = euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) R_mod ×ˢ Metric.closedBall (0 : Euc 2) (1 / 2)) := by
        ext z; constructor
        · intro ⟨h1, h2⟩
          exact ⟨euc4ToEuc2Prod z, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).1‖ ≤ R_mod ∧
            ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, v))).2‖ ≤ 1 / 2
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact ⟨mem_closedBall_zero_iff.mp hu, mem_closedBall_zero_iff.mp hv⟩
      rw [hEq]
      exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
        swarmW04C_contDiff_euc2ProdToEuc4.continuous
    exact hdom.image hH_cd.continuous
  have hK_shell_cpt : IsCompact (H '' K_shell_dom) := by
    have hdom : IsCompact K_shell_dom := by
      have hsub : K_shell_dom ⊆ euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) R_mod ×ˢ Metric.closedBall (0 : Euc 2) 1) := by
        intro z ⟨h1, _, h3⟩
        exact ⟨euc4ToEuc2Prod z, ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h3⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      have hcl : IsClosed K_shell_dom :=
        (isClosed_le swarmW04C_contDiff_fst.continuous.norm continuous_const).inter
          ((isClosed_le continuous_const swarmW04C_contDiff_snd.continuous.norm).inter
            (isClosed_le swarmW04C_contDiff_snd.continuous.norm continuous_const))
      exact (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
        swarmW04C_contDiff_euc2ProdToEuc4.continuous).of_isClosed_subset hcl hsub
    exact hdom.image hH_cd.continuous
  have hK_core_sub_U : H '' K_core_dom ⊆ U_in := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨z, ⟨h1.trans_lt hR_lt1, by linarith⟩, rfl⟩
  -- `parabLens4D` avoids `H '' K_shell_dom`, and `parabLensBdry4D` avoids `H '' K_core_dom`!
  have hShell_disj : parabLens4D ⊆ (H '' K_shell_dom)ᶜ := by
    intro y hy ⟨z, ⟨_, h2lo, _⟩, hzy⟩
    have h03 : close2CollarEmbed r_in (euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) 0 = 0 ∧
        close2CollarEmbed r_in (euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) 3 = 0 := by
      change H z 0 = 0 ∧ H z 3 = 0; rw [hzy]; exact ⟨hy.1, hy.2.1⟩
    have hv0 := (swarmW04H2_close2CollarEmbed_coords_zero_iff hr_in hr_in4 _).mp h03
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0
    rw [hv0, norm_zero] at h2lo; linarith
  have hCore_disj : parabLensBdry4D ⊆ (H '' K_core_dom)ᶜ := by
    intro y hy ⟨z, ⟨h1le, _⟩, hzy⟩
    have h03 : close2CollarEmbed r_in (euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) 0 = 0 ∧
        close2CollarEmbed r_in (euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) 3 = 0 := by
      change H z 0 = 0 ∧ H z 3 = 0; rw [hzy]; exact ⟨hy.1, hy.2.1⟩
    have hv0 := (swarmW04H2_close2CollarEmbed_coords_zero_iff hr_in hr_in4 _).mp h03
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0
    have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
      rw [← hv0, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hΩ : z ∈ swarmW04GHandleOmega := ⟨h1le.trans_lt (by linarith), by rw [hv0, norm_zero]; norm_num⟩
    have hy_lift : y = swarmW04LensLift (swarmW04GCoreParam r_in (euc4ToEuc2Prod z).1) := by
      rw [← hzy, show H z = swarmW04GHandleMap r_in z from (swarmW04G_handleMap_eq_lin hΩ).symm]
      nth_rw 1 [hz_eq]
      exact swarmW04G_handleMap_core (h1le.trans hR_lt1.le)
    have hint := swarmW04G_coreParam_mem_intLens hr_in hr_in4 (h1le.trans hR_lt1.le)
    set p0 : Euc 2 := swarmW04GCoreParam r_in (euc4ToEuc2Prod z).1
    rw [hy_lift] at hy
    have hF_coord : (swarmW04LensLift p0) 1 = p0 0 ∧ (swarmW04LensLift p0) 2 = p0 1 := ⟨rfl, rfl⟩
    rcases hy.2.2.2 with hF | hG
    · rw [hF_coord.1, hF_coord.2] at hF; linarith [hint.2.1]
    · rw [hF_coord.1, hF_coord.2] at hG; linarith [hint.2.2]
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    swarmW04H2_isCompact_parabLens4D.exists_thickening_subset_open hK_shell_cpt.isClosed.isOpen_compl hShell_disj
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hK_core_cpt.isClosed.isOpen_compl hCore_disj
  let r_W_new : ℝ := min r₁ r_W
  let r_top_new : ℝ := min r₂ (min r_W_new r_in)
  have hrW_new_pos : 0 < r_W_new := lt_min hr₁_pos hrW
  have hrW_new_le : r_W_new ≤ r_W := min_le_right _ _
  have hrtop_new_pos : 0 < r_top_new := lt_min hr₂_pos (lt_min hrW_new_pos hr_in)
  have hrtop_new_le : r_top_new ≤ min r_W_new r_in := min_le_right _ _
  let Ψ_new : Euc4 → M := fun y => if y ∈ U_in then D_new.extMap (e_H y) else Ψ_old y
  have hΨ_eq_in : ∀ y ∈ U_in, Ψ_new y = D_new.extMap (e_H y) := fun y hy => ite_eq_left hy
  have hΨ_eq_out : ∀ y ∈ Metric.thickening r_W_new parabLens4D, y ∉ H '' K_core_dom →
      Ψ_new y = Ψ_old y := fun y hy hnot => by
    dsimp only [Ψ_new]
    split_ifs with hin
    · obtain ⟨z, hzB, rfl⟩ := hin
      have hnot_shell : H z ∉ H '' K_shell_dom := hr₁_sub (Metric.thickening_mono (min_le_left _ _) _ hy)
      have hz1_ge : R_mod ≤ ‖(euc4ToEuc2Prod z).1‖ := by
        by_contra hlt; push Not at hlt
        rcases le_or_gt ‖(euc4ToEuc2Prod z).2‖ (1 / 2 : ℝ) with hv | hv
        · exact hnot ⟨z, ⟨hlt.le, hv⟩, rfl⟩
        · exact hnot_shell ⟨z, ⟨hlt.le, hv.le, hzB.2.le⟩, rfl⟩
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzB.1.le⟩,
         ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzB.2.le⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [he_inv z, ← hpz, D_new.extMap_eq p, hD_agree p hz1_ge,
        swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p), hpz]
    · rfl
  refine ⟨r_W_new, r_top_new, Ψ_new, hrW_new_pos, hrW_new_le, hrtop_new_pos, hrtop_new_le,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ContMDiffOn` on `Metric.thickening r_W_new parabLens4D`
    intro y hy
    by_cases hin : y ∈ U_in
    · have hsm_in : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D_new.extMap ∘ e_H) U_in :=
        D_new.contMDiff_extMap.comp_contMDiffOn (he_sm.mono hU_sub_src)
      exact ((hsm_in.contMDiffAt (hU_in_open.mem_nhds hin)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_in_open.mem_nhds hin) fun w hw => hΨ_eq_in w hw)).contMDiffWithinAt
    · have hnot : y ∉ H '' K_core_dom := fun h => hin (hK_core_sub_U h)
      let V : Set Euc4 := Metric.thickening r_W_new parabLens4D ∩ (H '' K_core_dom)ᶜ
      have hVo : IsOpen V := Metric.isOpen_thickening.inter hK_core_cpt.isClosed.isOpen_compl
      have hsm_old : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_old V :=
        hΨ_sm.mono (Set.inter_subset_left.trans (Metric.thickening_mono hrW_new_le parabLens4D))
      exact ((hsm_old.contMDiffAt (hVo.mem_nhds ⟨hy, hnot⟩)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hVo.mem_nhds ⟨hy, hnot⟩) fun w hw => hΨ_eq_out w hw.1 hw.2)).contMDiffWithinAt
  · -- `bij_fderiv` on `Metric.thickening r_W_new parabLens4D`
    intro y hy
    by_cases hin : y ∈ U_in
    · have hev : Ψ_new =ᶠ[𝓝 y] D_new.extMap ∘ e_H :=
        Filter.eventually_of_mem (hU_in_open.mem_nhds hin) fun w hw => hΨ_eq_in w hw
      have hval : Ψ_new y = D_new.extMap (e_H y) := hev.self_of_nhds
      rw [hval, (hev.fun_comp (chartAt Euc4 (D_new.extMap (e_H y)))).fderiv_eq]
      obtain ⟨z, hzB, rfl⟩ := hin
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzB.1.le⟩,
         ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzB.2.le⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hD_at : Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D_new.extMap (e_H (H z))) ∘ D_new.extMap) (e_H (H z))) := by
        rw [he_inv z, ← hpz]; exact hD_bij p
      exact swarmW04D_bij_comp (D_new.contMDiff_extMap _) hD_at
        ((he_cdOn.contDiffAt (e_H.open_source.mem_nhds (hU_sub_src ⟨z, hzB, rfl⟩))).differentiableAt (by simp))
        (he_bij' _ (hU_sub_src ⟨z, hzB, rfl⟩))
    · have hnot : y ∉ H '' K_core_dom := fun h => hin (hK_core_sub_U h)
      let V : Set Euc4 := Metric.thickening r_W_new parabLens4D ∩ (H '' K_core_dom)ᶜ
      have hVo : IsOpen V := Metric.isOpen_thickening.inter hK_core_cpt.isClosed.isOpen_compl
      have hev : Ψ_new =ᶠ[𝓝 y] Ψ_old :=
        Filter.eventually_of_mem (hVo.mem_nhds ⟨hy, hnot⟩) fun w hw => hΨ_eq_out w hw.1 hw.2
      rw [hev.self_of_nhds, (hev.fun_comp (chartAt Euc4 (Ψ_old y))).fderiv_eq]
      exact hΨ_bij y (Metric.thickening_mono hrW_new_le _ hy)
  · -- Agreement with `Ψ_old` on `Metric.thickening r_top_new parabLensBdry4D`
    intro y hy
    have hnot : y ∉ H '' K_core_dom := hr₂_sub (Metric.thickening_mono (min_le_left _ _) _ hy)
    have hth : y ∈ Metric.thickening r_W_new parabLens4D :=
      Metric.thickening_subset_of_subset r_W_new (fun (x : Euc4) hx => by
        rcases hx with ⟨h0, h3, h1, h2⟩
        have h1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
        exact ⟨h0, h3, h1, by rcases h2 with h | h <;> linarith, by rcases h2 with h | h <;> linarith⟩)
        (Metric.thickening_mono (hrtop_new_le.trans (min_le_left _ _)) _ hy)
    exact hΨ_eq_out y hth hnot
  · -- Core formula on `swarmW04GCoreParam r_in '' OpenD2`
    intro u hu
    let z : Euc4 := euc2ProdToEuc4 (u, 0)
    have hzB : z ∈ B_open := by
      refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · exact mem_ball_zero_iff.mp hu
      · rw [norm_zero]; norm_num
    have hΩ : z ∈ swarmW04GHandleOmega := by
      refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · linarith [mem_ball_zero_iff.mp hu]
      · rw [norm_zero]; norm_num
    have hHz : H z = swarmW04LensLift (swarmW04GCoreParam r_in u) := by
      rw [show H z = swarmW04GHandleMap r_in z from (swarmW04G_handleMap_eq_lin hΩ).symm]
      exact swarmW04G_handleMap_core (mem_ball_zero_iff.mp hu).le
    rw [← hHz, hΨ_eq_in (H z) ⟨z, hzB, rfl⟩, he_inv z]
    exact discCoreMap4D_eq_core D_new ⟨u, Metric.ball_subset_closedBall hu⟩
  · -- Core formula off `swarmW04GCoreParam r_in '' OpenD2`
    intro p _ hp_not
    have hnot_in : swarmW04LensLift p ∉ U_in := by
      rintro ⟨z, hzB, hEq⟩
      have h03 : close2CollarEmbed r_in (euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) 0 = 0 ∧
          close2CollarEmbed r_in (euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) 3 = 0 := by
        change H z 0 = 0 ∧ H z 3 = 0; rw [hEq]; exact ⟨rfl, rfl⟩
      have hv0 := (swarmW04H2_close2CollarEmbed_coords_zero_iff hr_in hr_in4 _).mp h03
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0
      have hz_eq : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) := by
        rw [← hv0, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hΩ : z ∈ swarmW04GHandleOmega := ⟨by linarith [hzB.1], by rw [hv0, norm_zero]; norm_num⟩
      have hlift_eq : swarmW04LensLift (swarmW04GCoreParam r_in (euc4ToEuc2Prod z).1) = swarmW04LensLift p := by
        rw [← swarmW04G_handleMap_core hzB.1.le, ← hz_eq, swarmW04G_handleMap_eq_lin hΩ]; exact hEq
      have hp_eq : swarmW04GCoreParam r_in (euc4ToEuc2Prod z).1 = p := by
        ext i; fin_cases i
        · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 1) hlift_eq
        · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 2) hlift_eq
      exact hp_not ⟨(euc4ToEuc2Prod z).1, mem_ball_zero_iff.mpr hzB.1, hp_eq⟩
    exact ite_eq_right hnot_in
  · -- Range bound on `Metric.thickening r_W_new parabLens4D`
    rintro _ ⟨y, hy, rfl⟩
    by_cases hin : y ∈ U_in
    · right
      rw [hΨ_eq_in y hin]
      obtain ⟨z, hzB, rfl⟩ := hin
      let p : StandardHandle :=
        (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzB.1.le⟩,
         ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzB.2.le⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [he_inv z, ← hpz, D_new.extMap_eq p]
      exact ⟨p, rfl⟩
    · left
      dsimp only [Ψ_new]
      rw [ite_eq_right hin]
      exact ⟨y, Metric.thickening_mono hrW_new_le _ hy, rfl⟩

/-! ### Auxiliary Tubing & Transversality Helpers -/

omit [SecondCountableTopology M] in
lemma swarmW04H2_spherePt_ne_u0 {K : Set M} {b : FramedDiskBoundary M K}
    {D : CInfFramedDisc b} {g : CInfFramedSphere M K}
    (T : SmoothPipeTubingData D g) (x : Euc 2) :
    (⟨swarmW04CSpherePt T x, swarmW04C_spherePt_mem T x⟩ : SphereS2) ≠ T.u₀ := by
  intro hEq
  have hval : sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀)))) =
      (T.u₀ : Euc 3) := congrArg Subtype.val hEq
  set w : Euc 2 := (2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀))
  let np : Euc 3 := WithLp.toLp 2 ![(0 : ℝ), 0, 1]
  have hnp_eq : sphereReflectTo T.u₀ np = (T.u₀ : Euc 3) := sphereReflectTo_northPole T.u₀
  have h1 : @inner ℝ (Euc 3) _ (sphereS2HemisphereMinus w) np =
      @inner ℝ (Euc 3) _ (T.u₀ : Euc 3) (T.u₀ : Euc 3) := by
    calc @inner ℝ (Euc 3) _ (sphereS2HemisphereMinus w) np
        = @inner ℝ (Euc 3) _ (sphereReflectTo T.u₀ (sphereS2HemisphereMinus w)) (sphereReflectTo T.u₀ np) :=
          (sphereReflectTo_inner T.u₀ _ _).symm
      _ = @inner ℝ (Euc 3) _ (T.u₀ : Euc 3) (T.u₀ : Euc 3) := by rw [hval, hnp_eq]
  have hu_norm : @inner ℝ (Euc 3) _ (T.u₀ : Euc 3) (T.u₀ : Euc 3) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp T.u₀.2, one_pow]
  have h2 : @inner ℝ (Euc 3) _ (sphereS2HemisphereMinus w) np =
      (w 0 ^ 2 + w 1 ^ 2 - 1) / stereoDenom w := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [sphereS2HemisphereMinus, np]
  rw [h2, hu_norm] at h1
  have hden : 0 < stereoDenom w := by unfold stereoDenom; positivity
  have hmul : w 0 ^ 2 + w 1 ^ 2 - 1 = 1 + w 0 ^ 2 + w 1 ^ 2 := by
    have := (div_eq_one_iff_eq hden.ne').mp h1
    simpa [stereoDenom] using this
  linarith

omit [SecondCountableTopology M] in
lemma swarmW04H2_tr_transport (orient : SmoothOrientation4D M)
    {r_W r_e : ℝ} (hrW : 0 < r_W) (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {Ψ : Euc4 → M}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.thickening r_W parabLens4D))
    {β : Euc 2 → M} {z y : Euc 2} (hz : ‖z‖ ≤ 1)
    (hEq : Ψ (swarmW04LensLift (swarmW04GCoreParam r_e z)) = β y)
    (htr : IsManifoldTransverseAt 4 (fun p => Ψ (swarmW04LensLift p)) β (swarmW04GCoreParam r_e z) y) :
    manifoldTransverseSign4D orient (fun v => Ψ (swarmW04LensLift (swarmW04GCoreParam r_e v))) β z y ≠ 0 := by
  obtain ⟨hd, hb⟩ := swarmW04G_bijective_fderiv_coreParam hr hr4 z
  have hint := swarmW04G_coreParam_mem_intLens hr hr4 hz
  have hlens : swarmW04LensLift (swarmW04GCoreParam r_e z) ∈ Metric.thickening r_W parabLens4D :=
    Metric.self_subset_thickening hrW _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hw_diff : DifferentiableAt ℝ (chartAt Euc4 (Ψ (swarmW04LensLift (swarmW04GCoreParam r_e z))) ∘
      (fun p => Ψ (swarmW04LensLift p))) (swarmW04GCoreParam r_e z) := by
    have hsm_core : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p => Ψ (swarmW04LensLift p))
        (swarmW04GCoreParam r_e z) :=
      (hΨ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hlens)).comp _
        swarmW04_contDiff_lensLift.contMDiff.contMDiffAt
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (Ψ (swarmW04LensLift (swarmW04GCoreParam r_e z))))
        (Ψ (swarmW04LensLift (swarmW04GCoreParam r_e z))) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Ψ (swarmW04LensLift (swarmW04GCoreParam r_e z)))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (swarmW04GCoreParam r_e z) hsm_core)).differentiableAt (by simp)
  have hfun : (fun v => Ψ (swarmW04LensLift (swarmW04GCoreParam r_e v))) =
      (fun p => Ψ (swarmW04LensLift p)) ∘ swarmW04GCoreParam r_e := rfl
  rw [hfun, manifoldTransverseSign4D_comp_diffeo_left orient
    (h := swarmW04GCoreParam r_e) (x := z) hw_diff hd (det_ne_zero_of_bijective_euc2 hb)]
  refine mul_ne_zero ?_ ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr)
  split_ifs <;> norm_num

/-- **Automatic Self-DP Margin From Boundary Agreement + Clean Interior**:
Any lens map `Ψ` agreeing with `Φ_col ∘ topTwistDiffeo m` on `Metric.thickening r_top parabLensBdry4D`
and mapping `parabLensInt2D` outside `stage3WhitneyObstacle P A.F` automatically has a positive
boundary margin `δ_dp > 0` free of self-double points! -/
lemma swarmW04H2_exists_self_dp_margin_of_clean
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ)
    {r_W r_top : ℝ} (hrW : 0 < r_W) (hrtop : 0 < r_top) (hrtop_le : r_top ≤ r_W)
    (hrtop_orig : r_top ≤ (F.W k).r_top)
    {Ψ : Euc4 → M}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ (Metric.thickening r_W parabLens4D))
    (hΨ_eq : ∀ z ∈ Metric.thickening r_top parabLensBdry4D, Ψ z = (F.W k).Ψ_W z)
    (hΨ_clean : ∀ p ∈ parabLensInt2D, Ψ (swarmW04LensLift p) ∉ stage3WhitneyObstacle P A.F) :
    ∃ δ_dp : ℝ, 0 < δ_dp ∧ δ_dp ≤ r_top / 2 ∧
      ∀ p ∈ Metric.thickening δ_dp parabLensBdry2D, p ∈ parabLens2D →
        ∀ q ∈ parabLens2D, p ≠ q → Ψ (swarmW04LensLift p) ≠ Ψ (swarmW04LensLift q) := by
  have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
  have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, _, htw_maps, htw_inv, htw_inj⟩ :=
    topTwistDiffeo_inv_on_thickening (F.W k).m hρlim0 hρlim_lt
  let r_bd : ℝ := min (r_top / 2) (ρ'_top / 2)
  have hr_bd_pos : 0 < r_bd := lt_min (half_pos hrtop) (half_pos hρ'_pos)
  let K_in : Set (Euc 2) := parabLens2D \ Metric.thickening r_bd parabLensBdry2D
  have hK_in_cpt : IsCompact K_in :=
    isCompact_parabLens2D.diff Metric.isOpen_thickening
  have hK_in_int : K_in ⊆ parabLensInt2D := by
    rintro p ⟨⟨h0, h1, h2⟩, hnot⟩
    have hnot_bdry : p ∉ parabLensBdry2D := fun hb => hnot (Metric.self_subset_thickening hr_bd_pos _ hb)
    have h1lt : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne h1 fun heq => hnot_bdry ⟨h0, Or.inl heq.symm⟩
    have h2lt : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne h2 fun heq => hnot_bdry ⟨h0, Or.inr heq⟩
    have h0lt : |p 0| < 1 := by
      have : p 0 ^ 2 < 1 := by linarith
      rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
    exact ⟨h0lt, h1lt, h2lt⟩
  have hK_in_sub_th : swarmW04LensLift '' K_in ⊆ Metric.thickening r_W parabLens4D := by
    rintro _ ⟨p, hp, rfl⟩
    exact Metric.self_subset_thickening hrW _ ⟨rfl, rfl, hp.1.1, hp.1.2.1, hp.1.2.2⟩
  have hC_in_cpt : IsCompact ((fun p => Ψ (swarmW04LensLift p)) '' K_in) := by
    have hcont : ContinuousOn (fun p => Ψ (swarmW04LensLift p)) K_in :=
      hΨ_sm.continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn
        (fun p hp => hK_in_sub_th ⟨p, hp, rfl⟩)
    exact hK_in_cpt.image_of_continuousOn hcont
  let Φtw : Euc4 → M := F.Φ_col k ∘ topTwistDiffeo (F.W k).m
  have hΦtw_inj : Set.InjOn Φtw (Metric.thickening ρ'_top parabLensBdry4D) := fun z₁ hz₁ z₂ hz₂ hEq =>
    htw_inj hz₁ hz₂ (F.Φ_inj k
      (Metric.thickening_mono (F.ρ_cl_le k) _ (Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨z₁, hz₁, rfl⟩)))
      (Metric.thickening_mono (F.ρ_cl_le k) _ (Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨z₂, hz₂, rfl⟩)))
      hEq)
  have hΨ_eq_Φtw : ∀ z ∈ Metric.thickening r_bd parabLensBdry4D, Ψ z = Φtw z := fun z hz => by
    have hz_top : z ∈ Metric.thickening r_top parabLensBdry4D :=
      Metric.thickening_mono ((min_le_left _ _).trans (by linarith)) _ hz
    rw [hΨ_eq z hz_top]
    exact (F.W k).eq_topTwist_near_bdry z (Metric.thickening_mono hrtop_orig _ hz_top)
  have hbdry_obs : ∀ z ∈ parabLensBdry4D, Ψ z ∈ stage3WhitneyObstacle P A.F := by
    intro z hz
    have hz_bd : z ∈ Metric.thickening r_bd parabLensBdry4D := Metric.self_subset_thickening hr_bd_pos _ hz
    have hz_ρ' : z ∈ Metric.thickening ρ'_top parabLensBdry4D :=
      Metric.thickening_mono ((min_le_right _ _).trans (by linarith)) _ hz_bd
    rw [hΨ_eq_Φtw z hz_bd]
    change F.Φ_col k (topTwistDiffeo (F.W k).m z) ∈ stage3WhitneyObstacle P A.F
    rw [F.clean_sheets k _ (Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨z, hz_ρ', rfl⟩)),
      swarmW04G_topTwistDiffeo_mem_sheets_iff (F.W k).m (htw_inv z hz_ρ')]
    rcases hz.2.2.2 with hF | hG
    · left; refine ⟨WithLp.toLp 2 ![z 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, hz.1, hz.2.1, hF]
    · right; refine ⟨WithLp.toLp 2 ![0, z 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, hz.1, hz.2.1, hG]
  have hbdry_sub_th : Metric.thickening r_bd parabLensBdry4D ⊆ Metric.thickening r_W parabLens4D :=
    (Metric.thickening_mono ((min_le_left _ _).trans (by linarith)) parabLensBdry4D).trans
      (Metric.thickening_subset_of_subset r_W (fun (x : Euc4) hx => by
        rcases hx with ⟨h0, h3, h1, h2⟩
        have h1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1)]
        exact ⟨h0, h3, h1, by rcases h2 with h | h <;> linarith, by rcases h2 with h | h <;> linarith⟩))
  let V : Set Euc4 := Metric.thickening r_bd parabLensBdry4D ∩
    Ψ ⁻¹' ((fun p => Ψ (swarmW04LensLift p)) '' K_in)ᶜ
  have hV_open : IsOpen V :=
    (hΨ_sm.mono hbdry_sub_th).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening
      hC_in_cpt.isClosed.isOpen_compl
  have hbdry_sub_V : parabLensBdry4D ⊆ V := by
    intro z hz
    refine ⟨Metric.self_subset_thickening hr_bd_pos _ hz, ?_⟩
    rintro ⟨p, hpK, hEq⟩
    have hEq' : Ψ (swarmW04LensLift p) = Ψ z := hEq
    exact hΨ_clean p (hK_in_int hpK) (hEq'.symm ▸ hbdry_obs z hz)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hV_open hbdry_sub_V
  refine ⟨min δ₁ r_bd, lt_min hδ₁_pos hr_bd_pos, (min_le_right _ _).trans (min_le_left _ _),
    fun p hpT _ q hq hne hEq => ?_⟩
  have hp4_V : swarmW04LensLift p ∈ V :=
    hδ₁_sub ((swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr
      (Metric.thickening_mono (min_le_left _ _) _ hpT))
  have hq_not_Kin : q ∉ K_in := fun hqK => hp4_V.2 ⟨q, hqK, hEq.symm⟩
  have hq_th : q ∈ Metric.thickening r_bd parabLensBdry2D := by
    by_contra hnot; exact hq_not_Kin ⟨hq, hnot⟩
  have hp4_bd : swarmW04LensLift p ∈ Metric.thickening r_bd parabLensBdry4D := hp4_V.1
  have hq4_bd : swarmW04LensLift q ∈ Metric.thickening r_bd parabLensBdry4D :=
    (swarmW04H2_lensLift_mem_thickening_bdry_iff q).mpr hq_th
  rw [hΨ_eq_Φtw _ hp4_bd, hΨ_eq_Φtw _ hq4_bd] at hEq
  have hlift_eq := hΦtw_inj
    (Metric.thickening_mono ((min_le_right _ _).trans (by linarith)) _ hp4_bd)
    (Metric.thickening_mono ((min_le_right _ _).trans (by linarith)) _ hq4_bd) hEq
  refine hne ?_
  ext i; fin_cases i
  · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 1) hlift_eq
  · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 2) hlift_eq

end GeometryThinAndSplice

/-! ## Section 2: Per-Pair Band-Localized DP Avoidance, Tubing & Lens Splicing -/

section PerPairCleanTube

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Helper: given finitely many distinct points `y : Fin n → ClosedD2` strictly inside `ball 0 R`,
produces pairwise-disjoint closed balls `closedBall (y j) (ρ_cap j) ⊆ ball 0 R`. -/
private lemma swarmW04H2_exists_disjoint_caps_in_ball {n : ℕ} {R : ℝ}
    (y : Fin n → ClosedD2) (hy_inj : Function.Injective y)
    (hy_lt : ∀ j : Fin n, ‖(y j : Euc 2)‖ < R) :
    ∃ ρ_cap : Fin n → ℝ,
      (∀ j, 0 < ρ_cap j) ∧
      (∀ j, ‖(y j : Euc 2)‖ + ρ_cap j < R) ∧
      Pairwise fun j l : Fin n =>
        Disjoint (Metric.closedBall (y j : Euc 2) (ρ_cap j))
          (Metric.closedBall (y l : Euc 2) (ρ_cap l)) := by
  classical
  have h_one : ∀ j : Fin n, ∃ ρ : ℝ, 0 < ρ ∧ ‖(y j : Euc 2)‖ + ρ < R ∧
      ∀ l : Fin n, l ≠ j → 3 * ρ < dist (y j : Euc 2) (y l : Euc 2) := by
    intro j
    let S : Finset (Fin n) := Finset.univ.erase j
    set m_rad : ℝ := (R - ‖(y j : Euc 2)‖) / 2 with hm_def
    have hm_pos : 0 < m_rad := half_pos (sub_pos.mpr (hy_lt j))
    by_cases hS : S.Nonempty
    · let d_min : ℝ := S.inf' hS fun l => dist (y j : Euc 2) (y l : Euc 2)
      have hd_pos : 0 < d_min := (Finset.lt_inf'_iff hS).mpr fun l hl =>
        dist_pos.mpr fun hEq => (Finset.ne_of_mem_erase hl) (hy_inj (Subtype.ext hEq)).symm
      refine ⟨min m_rad (d_min / 4), lt_min hm_pos (by positivity),
        by linarith [hm_def, min_le_left m_rad (d_min / 4)], fun l hl => ?_⟩
      have hle : d_min ≤ dist (y j : Euc 2) (y l : Euc 2) :=
        Finset.inf'_le (f := fun l => dist (y j : Euc 2) (y l : Euc 2)) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩)
      linarith [min_le_right m_rad (d_min / 4)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨m_rad, hm_pos, by linarith [hm_def], fun l hl => ?_⟩
      have hmem : l ∈ S := Finset.mem_erase.mpr ⟨hl, Finset.mem_univ _⟩
      rw [hS] at hmem; exact (Finset.notMem_empty l hmem).elim
  choose ρ_cap hρ_pos hρ_ball hρ_sep using h_one
  refine ⟨ρ_cap, hρ_pos, hρ_ball, fun j l hjl => ?_⟩
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro z hzj hzl
  have h1 : dist z (y j : Euc 2) ≤ ρ_cap j := Metric.mem_closedBall.mp hzj
  have h2 : dist z (y l : Euc 2) ≤ ρ_cap l := Metric.mem_closedBall.mp hzl
  have htri : dist (y j : Euc 2) (y l : Euc 2) ≤ ρ_cap j + ρ_cap l := by
    calc dist (y j : Euc 2) (y l : Euc 2) ≤ dist (y j : Euc 2) z + dist z (y l : Euc 2) :=
          dist_triangle _ _ _
      _ = dist z (y j : Euc 2) + dist z (y l : Euc 2) := by rw [dist_comm]
      _ ≤ ρ_cap j + ρ_cap l := add_le_add h1 h2
  have hs1 := hρ_sep j l hjl.symm
  have hs2 := hρ_sep l j hjl
  rw [dist_comm] at hs2
  linarith [hρ_pos j, hρ_pos l]

private structure SwarmW04H2PerPairGPData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) where
  r_aux : ℝ
  b_aux : FramedDiskBoundary M K
  D_aux : CInfFramedDisc b_aux
  D₁ : CInfFramedDisc b_aux
  hr_aux0 : 0 < r_aux
  hr_aux4 : r_aux ≤ 1 / 4
  hr_aux_top : r_aux ≤ (F.W k).r_top
  hr_aux_W : r_aux ≤ (F.W k).r_W
  hW_clean_near : ∀ p ∈ parabLensInt2D, p ∈ Metric.thickening r_aux parabLensBdry2D →
    (F.W k).wCore p ∉ stage3WhitneyObstacle P A.F
  hD_aux_eq : ∀ p : StandardHandle, D_aux.framing p = (F.W k).Ψ_W (swarmW04GHandleMap r_aux (handleToEuc4 p))
  hrange_aux : Set.range D_aux.framing ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D
  hD₁_rng : Set.range D₁.framing ⊆ Set.range D_aux.framing
  hD₁_col : ∀ p : StandardHandle, (3 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = D_aux.framing p
  hD₁_E_lt : ∀ (x : ClosedD2) (l : ι) (w : ClosedD2), D₁.core x = (A.F l).core w → ‖(x : Euc 2)‖ < 3 / 8
  hGP : SwarmW04EDiscGP A D₁

set_option maxHeartbeats 800000 in
private theorem swarmW04H2_perPair_gp_disc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) :
    Nonempty (SwarmW04H2PerPairGPData F k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let Φ := F.Φ_col k
  let W := F.W k
  -- Step 1: Choose `r_aux` below twist-inverse radius, `W.r_top`, `1/4`, and `δ_dp`
  have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
  have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, htw_inj⟩ :=
    topTwistDiffeo_inv_on_thickening W.m hρlim0 hρlim_lt
  obtain ⟨δ_dp, hδ_dp_pos, hδ_dp⟩ := swarmW04G_exists_dp_margin W
  let r_aux : ℝ := min (δ_dp / 2) (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4)))
  have hr_aux0 : 0 < r_aux := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by linarith [W.hrtop_pos]) (by norm_num)))
  have hr_aux4 : r_aux ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_aux_dp : r_aux ≤ δ_dp := (min_le_left _ _).trans (by linarith)
  have hr_aux_ρ' : r_aux ≤ ρ'_top := (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  have hr_aux_top : r_aux ≤ W.r_top :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith [W.hrtop_pos])))
  have hr_aux_W : r_aux ≤ W.r_W := hr_aux_top.trans W.hrtop_le
  have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_right _ _)) (by norm_num)
  -- Clean collar avoidance on `Metric.thickening r_aux parabLensBdry2D ∩ parabLensInt2D`
  have htw_sub_cl : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening (F.ρ_cl k) parabLensBdry4D) := fun y hy =>
    Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨y, hy, rfl⟩)
  have htw_sub_ρc : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
      (Metric.thickening (F.ρ_c k) parabLensBdry4D) := fun y hy =>
    Metric.thickening_mono (F.ρ_cl_le k) _ (htw_sub_cl hy)
  have hW_clean_near : ∀ p ∈ parabLensInt2D, p ∈ Metric.thickening r_aux parabLensBdry2D →
      W.wCore p ∉ stage3WhitneyObstacle P A.F := by
    intro p hp hp_th hobs
    have hp4 : swarmW04LensLift p ∈ Metric.thickening r_aux parabLensBdry4D :=
      (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr hp_th
    have hp4_ρ' : swarmW04LensLift p ∈ Metric.thickening ρ'_top parabLensBdry4D :=
      Metric.thickening_mono hr_aux_ρ' _ hp4
    have hweq : W.wCore p = Φ (topTwistDiffeo W.m (swarmW04LensLift p)) :=
      W.eq_topTwist_near_bdry _ (Metric.thickening_mono hr_aux_top _ hp4)
    rw [hweq, F.clean_sheets k _ (htw_sub_cl hp4_ρ'),
      swarmW04G_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ hp4_ρ')] at hobs
    rcases hobs with ⟨w, hw⟩ | ⟨w, hw⟩
    · have h1 : w 0 = p 0 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun x : Euc4 => x 1) hw
      have h2 : w 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun x : Euc4 => x 2) hw
      rw [h1] at h2; linarith [hp.2.1]
    · have h1 : w 1 = p 0 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun x : Euc4 => x 1) hw
      have h2 : 1 - w 1 ^ 2 = p 1 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun x : Euc4 => x 2) hw
      rw [h1] at h2; linarith [hp.2.2]
  -- Step 2: Build initial framed disc `D_aux` on `b_aux`
  let collarExt : Euc4 → M := fun z => Φ (topTwistDiffeo W.m (close2CollarEmbed r_aux z))
  have hce_th : Set.MapsTo (close2CollarEmbed r_aux) close2CollarDomain
      (Metric.thickening ρ'_top parabLensBdry4D) := fun z hz =>
    Metric.thickening_mono hr_aux_ρ' _ (close2CollarEmbed_mem_thickening hr_aux0 hr_aux4 hz)
  have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain :=
    ((F.Φ_smooth k).comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc).comp
      (contDiff_close2CollarEmbed hr_aux0 hr_aux4).contMDiff.contMDiffOn hce_th
  have hce_inj : Set.InjOn collarExt close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
    injective_close2CollarEmbed hr_aux0 hr_aux4
      (htw_inj (hce_th hz₁) (hce_th hz₂)
        (F.Φ_inj k (htw_sub_ρc (hce_th hz₁)) (htw_sub_ρc (hce_th hz₂)) hEq))
  have hce_sub_N : collarExt '' close2CollarDomain ⊆ interior (F.N k) := by
    rintro _ ⟨z, hz, rfl⟩
    exact F.Φ_sub k ⟨topTwistDiffeo W.m (close2CollarEmbed r_aux z), htw_sub_ρc (hce_th hz), rfl⟩
  have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_aux z) :=
    fun z hz =>
      (W.eq_topTwist_near_bdry (close2CollarEmbed r_aux z)
        (Metric.thickening_mono hr_aux_top _ (close2CollarEmbed_mem_thickening hr_aux0 hr_aux4 hz))).symm
  have hce_obs_iff : ∀ z ∈ close2CollarDomain,
      collarExt z ∈ stage3WhitneyObstacle P A.F ↔
        close2CollarEmbed r_aux z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := fun z hz => by
    change Φ (topTwistDiffeo W.m (close2CollarEmbed r_aux z)) ∈ stage3WhitneyObstacle P A.F ↔ _
    rw [F.clean_sheets k _ (htw_sub_cl (hce_th hz)),
      swarmW04G_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ (hce_th hz))]
  have hAtt_sub_dom : ∀ p : attachingRegion,
      handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
    · change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    · linarith [norm_le_one_of_closedD2 p.1.2]
  let b_aux : FramedDiskBoundary M K := {
    map := fun p => collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
        mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
    isEmbedding := by
      have hcont : Continuous (fun p : attachingRegion =>
          collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
              mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
        change Continuous (fun p : attachingRegion =>
          collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1.1 : Euc 2), (p.1.2 : Euc 2))))
        refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
        exact continuous_euc2ProdToEuc4.comp
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
      have h2 := isEmbedding_handleToEuc4.injective (hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq)
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
          (congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2)
      · exact (Prod.mk.inj h2).2
    disjoint_obstacle :=
      ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, hAtt_sub_dom p, rfl⟩))
  }
  have hb_aux_avoid_obs : Disjoint (Set.range b_aux.map) (stage3WhitneyObstacle P A.F) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hmem
    rw [hce_obs_iff _ (hAtt_sub_dom p)] at hmem
    refine close2CollarEmbed_inner_disj_sheets hr_aux0 hr_aux4 ?_ hmem
    rw [euc4ToEuc2Prod_handleToEuc4]
    change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ ≤ 1 / 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
  have hb_aux_avoid_G : ∀ (q : attachingRegion) (l : ι) (u : SphereS2), b_aux.map q ≠ (A.G l).core u :=
    fun q l u h => Set.disjoint_left.mp (F.N_avoid k)
      (interior_subset (hce_sub_N ⟨_, hAtt_sub_dom q, rfl⟩)) (Or.inr (mem_iUnion.mpr ⟨l, u, h.symm⟩))
  let ext_aux : Euc4 → M := W.Ψ_W ∘ swarmW04GHandleMap r_aux
  have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_aux z ∈ Metric.thickening W.r_W parabLens4D :=
    fun z => Metric.thickening_mono hr_aux_W _ (swarmW04G_handleMap_mem_thickening hr_aux0 hr_aux4 z)
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_aux := fun z =>
    (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
      (swarmW04G_contDiff_handleMap hr_aux0 hr_aux4).contMDiff.contMDiffAt
  have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (ext_aux z) ∘ ext_aux) z) := fun z hz => by
    obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hr_aux0 hr_aux4 hz
    exact swarmW04D_bij_comp
      (W.contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
      (W.bij_fderiv_Ψ _ (hmem_W z)) hd hb
  have hrange_aux : Set.range (fun p : StandardHandle => ext_aux (handleToEuc4 p)) ⊆
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W _, rfl⟩
  let D_aux : CInfFramedDisc b_aux := {
    framing := ⟨fun p => ext_aux (handleToEuc4 p),
      hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      change W.Ψ_W (swarmW04GHandleMap r_aux (handleToEuc4 p.1)) = b_aux.map p
      rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p.1)]
      unfold swarmW04GHandleMapLin
      rw [euc4ToEuc2Prod_handleToEuc4]
      exact (hce_eq_W _ (hAtt_sub_dom p)).symm
    disjoint_K := (W.disj_K.mono_right Set.subset_union_left).mono_left hrange_aux
    locally_injective := fun p => by
      obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
        swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
        swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
      exact ⟨handleToEuc4 ⁻¹' V,
        isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
        fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
    extMap := ext_aux
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl
  }
  have hD_aux_bij : SwarmW04EDiscBij D_aux := fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p)
  have hD_aux_core : ∀ x : ClosedD2, D_aux.core x = W.wCore (swarmW04GCoreParam r_aux x.1) := fun x => by
    change W.Ψ_W (swarmW04GHandleMap r_aux (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
    rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]; rfl
  have hK_core_cpt : IsCompact (swarmW04GCoreParam r_aux '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall _ _).image (swarmW04G_contDiff_coreParam hr_aux0 hr_aux4).continuous
  have hK_core_sub : swarmW04GCoreParam r_aux '' Metric.closedBall (0 : Euc 2) 1 ⊆
      swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := by
    rintro _ ⟨u, hu, rfl⟩
    have hint := swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (mem_closedBall_zero_iff.mp hu)
    exact Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hD_aux_fin_core : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
      (∀ p ∈ parabLensInt2D, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore f p y) →
      {pq : ClosedD2 × ClosedD2 | D_aux.core pq.1 = f pq.2.1}.Finite := by
    intro f hf htr
    have hfin2 : {pq : Euc 2 × Euc 2 |
        pq.1 ∈ swarmW04GCoreParam r_aux '' Metric.closedBall (0 : Euc 2) 1 ∧
        pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore pq.1 = f pq.2}.Finite :=
      finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
        hK_core_cpt
        (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hK_core_sub
        (swarmW04_wCore_contMDiffOn W)
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        hf.contMDiffOn (fun x hx y hy => by
          obtain ⟨u, hu, rfl⟩ := hx
          exact htr _ (swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (mem_closedBall_zero_iff.mp hu)) y hy)
    refine Set.Finite.of_finite_image
      (f := fun pq : ClosedD2 × ClosedD2 => (swarmW04GCoreParam r_aux pq.1.1, pq.2.1))
      (hfin2.subset ?_) ?_
    · rintro _ ⟨pq, hpq, rfl⟩
      refine ⟨⟨pq.1.1, pq.1.2, rfl⟩, pq.2.2, ?_⟩
      have hpq' : D_aux.core pq.1 = f pq.2.1 := hpq
      rwa [hD_aux_core] at hpq'
    · intro pq _ pq' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam hr_aux0 hr_aux4 h.1))
        (Subtype.ext h.2)
  have hD_aux_hitG_fin : ∀ l : ι, {q : ClosedD2 × SphereS2 | D_aux.core q.1 = (A.G l).core q.2}.Finite := by
    intro l
    have hGPlus_tr : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G l)) p u := by
      intro p hp u hu
      have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
      rw [swarmW04E_sphereLocalCoreMap4D_eq] at h
      simpa using h
    have hGMinus_tr : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G l)) p u := by
      intro p hp u hu
      have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
      rw [swarmW04E_sphereLocalCoreMap4D_eq] at h
      have hneg : ¬ (0 : ℝ) ≤ (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) 2 := by
        change ¬ (0 : ℝ) ≤ -1; norm_num
      rw [ite_eq_right hneg] at h
      exact h
    refine (((hD_aux_fin_core _ (swarmW04E_contMDiff_GPlus _) hGPlus_tr).image
      (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemispherePlus pq.2.1,
        sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)))).union
      ((hD_aux_fin_core _ (swarmW04E_contMDiff_GMinus _) hGMinus_tr).image
      (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemisphereMinusOriented pq.2.1,
        sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2))))).subset ?_
    rintro ⟨z, u⟩ hEq
    have hEq' : D_aux.core z = (A.G l).core u := hEq
    have hcore := swarmW04E_core_eq_hemi (A.G l) u
    have hpar := sphereLocalParam4D_sphereLocalCoord4D u
    have hu := swarmW04E_sphereLocalCoord4D_norm_le u
    unfold sphereLocalParam4D at hpar
    by_cases hu2 : 0 ≤ (u : Euc 3) 2
    · rw [ite_eq_left hu2] at hcore hpar
      refine Or.inl ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩),
        hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
    · rw [ite_eq_right hu2] at hcore hpar
      refine Or.inr ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩),
        hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
  have hD_aux_disj_K_bdy : Disjoint (Set.range D_aux.framing) (K ∪ ⋃ l, Set.range (P.boundary l).map) :=
    W.disj_K.mono_left hrange_aux
  -- Every point with `3/8 ≤ ‖x‖` maps into `Metric.thickening (r_aux / 2) parabLensBdry2D`!
  have hband_th : ∀ x : ClosedD2, (3 / 8 : ℝ) ≤ ‖(x : Euc 2)‖ →
      swarmW04GCoreParam r_aux x.1 ∈ Metric.thickening (r_aux / 2) parabLensBdry2D := by
    intro x hx
    have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • (x : Euc 2)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr_aux0 hr_aux4 (norm_close2RadU_quarter_ge h12)
    exact Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩
  have hD_aux_self_central : ∀ x y : ClosedD2, x ≠ y → D_aux.core x = D_aux.core y →
      ‖(x : Euc 2)‖ < 3 / 8 ∧ ‖(y : Euc 2)‖ < 3 / 8 := by
    intro x y hne hEq
    rw [hD_aux_core, hD_aux_core] at hEq
    have hne' : swarmW04GCoreParam r_aux x.1 ≠ swarmW04GCoreParam r_aux y.1 :=
      fun h => hne (Subtype.ext (swarmW04G_injective_coreParam hr_aux0 hr_aux4 h))
    have h1 := parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (norm_le_one_of_closedD2 x))
    have h2 := parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (norm_le_one_of_closedD2 y))
    constructor
    · by_contra hge; push Not at hge
      exact hδ_dp _ (Metric.thickening_mono (by linarith) _ (hband_th x hge)) h1 _ h2 hne' hEq
    · by_contra hge; push Not at hge
      exact hδ_dp _ (Metric.thickening_mono (by linarith) _ (hband_th y hge)) h2 _ h1 hne'.symm hEq.symm
  have hD_aux_outer_clean : ∀ x : ClosedD2, (3 / 8 : ℝ) ≤ ‖(x : Euc 2)‖ →
      D_aux.core x ∉ stage3WhitneyObstacle P A.F := fun x hx => by
    rw [hD_aux_core]
    exact hW_clean_near _ (swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (norm_le_one_of_closedD2 x))
      (Metric.thickening_mono (by linarith) _ (hband_th x hx))
  -- Step 3: Relevant finite Casson index set `I_rel` and thinned dual spheres `Gt`
  have hI_rel_fin : {l : ι | ((Set.range (A.F l).framing ∪ Set.range (A.G l).framing) ∩
      Set.range D_aux.framing).Nonempty}.Finite :=
    A.FG_lf.finite_nonempty_inter_compact (swarmW04E_isCompact_range_disc D_aux)
  let I_rel : Finset ι := hI_rel_fin.toFinset
  have hI_rel_mem : ∀ l, l ∈ I_rel ↔
      ((Set.range (A.F l).framing ∪ Set.range (A.G l).framing) ∩ Set.range D_aux.framing).Nonempty :=
    fun l => hI_rel_fin.mem_toFinset
  let m : ℕ := Fintype.card {l // l ∈ I_rel}
  let eI : Fin m ≃ {l // l ∈ I_rel} := (Fintype.equivFin {l // l ∈ I_rel}).symm
  obtain ⟨Gt, hGt_core, hGt_loc, hGt_rng, hGt_bij, hGt_b⟩ :=
    swarmW04E_exists_thinDuals A (isCompact_range b_aux.isEmbedding.continuous)
      (fun l u hu => by obtain ⟨q, hq⟩ := hu; exact hb_aux_avoid_G q l u hq)
  let S_arr : Fin m → CInfFramedSphere M K := fun j => Gt (eI j).1
  let E_arr : ∀ j : Fin m, CInfFramedDisc (P.boundary (eI j).1) := fun j => A.F (eI j).1
  let Z_dp : Set M := swarmW04ECassonDP A (I_rel : Set ι)
  have hZ_dp_fin : Z_dp.Finite := swarmW04E_cassonDP_finite A I_rel.finite_toSet
  let ClosedAvoid : Set M := K ∪ ⋃ l, Set.range (P.boundary l).map
  have hD_aux_S_tr : ∀ (j : Fin m) (x : ClosedD2) (y : SphereS2), D_aux.core x = (S_arr j).core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_aux) (sphereLocalCoreMap4D (S_arr j) y)
        x.1 (sphereLocalCoord4D y) ≠ 0 := by
    intro j x y hxy
    have hx_open : (x : Euc 2) ∈ OpenD2 :=
      swarmW04E_core_open_of_not_bdy D_aux fun ⟨q, hq⟩ =>
        hb_aux_avoid_G q (eI j).1 y (hq.trans (hxy.trans (hGt_core (eI j).1 y)))
    have hgerm : discCoreMap4D D_aux =ᶠ[𝓝 (x : Euc 2)] (fun v => W.wCore (swarmW04GCoreParam r_aux v)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx_open] with v hv
      rw [discCoreMap4D_eq_core D_aux ⟨v, Metric.ball_subset_closedBall hv⟩]
      exact hD_aux_core ⟨v, Metric.ball_subset_closedBall hv⟩
    rw [swarmW04E_sign_congr_nhds P.orient hgerm]
    change manifoldTransverseSign4D P.orient (fun v => W.wCore (swarmW04GCoreParam r_aux v))
      (sphereLocalCoreMap4D (Gt (eI j).1) y) x.1 (sphereLocalCoord4D y) ≠ 0
    rw [hGt_loc (eI j).1]
    have hEq : W.Ψ_W (swarmW04LensLift (swarmW04GCoreParam r_aux x.1)) =
        sphereLocalCoreMap4D (A.G (eI j).1) y (sphereLocalCoord4D y) := by
      rw [swarmW04E_sphereLocalCoreMap4D_coord]; exact (hD_aux_core x).symm.trans (hxy.trans (hGt_core (eI j).1 y))
    exact swarmW04H2_tr_transport P.orient W.hrW_pos hr_aux0 hr_aux4 W.contMDiffOn_Ψ
      (norm_le_one_of_closedD2 x) hEq
      (F.whole_G_tr k (eI j).1 y _ (swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (norm_le_one_of_closedD2 x)) _
        (mem_closedBall_zero_iff.mpr (swarmW04E_sphereLocalCoord4D_norm_le y)))
  -- Step 4: 3-stage `09B1` collar-preserving GP chain at `R = 3 / 8` → `D₁` with `SwarmW04EDiscGP A D₁`
  obtain ⟨r₁, hr₁_pos, hr₁_lt, φ₁, hφ₁_cd, hφ₁_supp, hφ₁_bd, -, hst_self_c, hst_self_tr, hst_cl, hst_S⟩ :=
    swarmW09B_disc_make_self_transverse_collar P.orient S_arr (fun j => hGt_b (eI j).1)
      D_aux (R := 3 / 8) (by norm_num) (by norm_num) hD_aux_bij hD_aux_self_central
      P.isClosed_K_union_bdy (fun x _ => Set.disjoint_left.mp hD_aux_disj_K_bdy (D_aux.range_core_subset ⟨x, rfl⟩))
      hD_aux_S_tr (ε_bound := 1) one_pos
  let D_st : CInfFramedDisc b_aux :=
    collarShearDisc D_aux hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hD_aux_bij
  have hDst_rng : Set.range D_st.framing ⊆ Set.range D_aux.framing :=
    collarShearDisc_range_subset D_aux hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hD_aux_bij
  have hDst_col : ∀ p : StandardHandle, (3 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D_st.framing p = D_aux.framing p :=
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D_aux hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hD_aux_bij hp
  have hDst_bij : SwarmW04EDiscBij D_st :=
    collarShearDisc_bijective_fderiv D_aux hr₁_pos hr₁_lt (by norm_num) φ₁ hφ₁_cd hφ₁_supp hφ₁_bd hD_aux_bij
  have hDst_S_tr : ∀ (j : Fin m) (x : ClosedD2) (y : SphereS2), D_st.core x = (S_arr j).core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_st) (sphereLocalCoreMap4D (S_arr j) y)
        x.1 (sphereLocalCoord4D y) ≠ 0 := by
    intro j x y hxy
    obtain ⟨eS, heS⟩ := hst_S j
    let p0 := eS.symm ⟨(x, y), hxy⟩
    have hp_eq := heS p0
    simp only [p0, Equiv.apply_symm_apply] at hp_eq
    rw [hp_eq]
    exact hD_aux_S_tr j p0.1.1 p0.1.2 p0.2
  have hDst_E_central : ∀ (j : Fin m) (x y : ClosedD2), D_st.core x = (E_arr j).core y →
      ‖(x : Euc 2)‖ < 3 / 8 ∧ ‖(y : Euc 2)‖ < 1 := by
    intro j x y hxy
    have hx_lt : ‖(x : Euc 2)‖ < 3 / 8 := by
      by_contra hge; push Not at hge
      have hcore_eq : D_st.core x = D_aux.core x := hDst_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      exact hD_aux_outer_clean x hge (Or.inr (mem_iUnion.mpr ⟨(eI j).1, y, (hcore_eq.symm.trans hxy).symm⟩))
    refine ⟨hx_lt, lt_of_le_of_ne (norm_le_one_of_closedD2 y) fun hy1 => ?_⟩
    have hy_bdy : (E_arr j).core y ∈ ClosedAvoid := Or.inr (mem_iUnion.mpr ⟨(eI j).1,
      ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩,
      ((E_arr j).agrees_boundary _).symm⟩)
    exact hst_cl x hx_lt (hxy ▸ hy_bdy)
  have hDst_Z_central : ∀ x : ClosedD2, D_st.core x ∈ Z_dp → ‖(x : Euc 2)‖ < 3 / 8 := by
    intro x hxZ
    by_contra hge; push Not at hge
    have hcore_eq : D_st.core x = D_aux.core x := hDst_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
    rw [hcore_eq, hD_aux_core] at hxZ
    obtain ⟨a, b', hab, _, _, ha, hb'⟩ := hxZ
    exact F.whole_avoid_dp k _ (swarmW04G_coreParam_mem_intLens hr_aux0 hr_aux4 (norm_le_one_of_closedD2 x))
      a b' hab (ha.trans hb'.symm) ha.symm
  obtain ⟨r₂, hr₂_pos, hr₂_lt, φ₂, hφ₂_cd, hφ₂_supp, hφ₂_bd, -,
      htr_self_c, htr_E_c, htr_cl, htr_Z, htr_e_self, htr_S, htr_E_tr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar P.orient S_arr E_arr hZ_dp_fin
      D_st (R := 3 / 8) (by norm_num) (by norm_num) (fun j => hGt_b (eI j).1)
      hDst_bij hst_self_c hDst_E_central
      (fun j => (hD_aux_disj_K_bdy.mono_right (Set.subset_union_right.trans' (Set.subset_iUnion _ _))).mono_left hDst_rng)
      hDst_Z_central P.isClosed_K_union_bdy hst_cl hst_self_tr hDst_S_tr (ε_bound := 1) one_pos
  let D_tr : CInfFramedDisc b_aux :=
    collarShearDisc D_st hr₂_pos hr₂_lt (by norm_num) φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hDst_bij
  have hDtr_rng : Set.range D_tr.framing ⊆ Set.range D_aux.framing :=
    (collarShearDisc_range_subset D_st hr₂_pos hr₂_lt (by norm_num) φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hDst_bij).trans hDst_rng
  have hDtr_col : ∀ p : StandardHandle, (3 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D_tr.framing p = D_aux.framing p :=
    fun p hp => (collarShearDisc_framing_eq_of_norm_ge D_st hr₂_pos hr₂_lt (by norm_num) φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hDst_bij hp).trans
      (hDst_col p hp)
  have hDtr_bij : SwarmW04EDiscBij D_tr :=
    collarShearDisc_bijective_fderiv D_st hr₂_pos hr₂_lt (by norm_num) φ₂ hφ₂_cd hφ₂_supp hφ₂_bd hDst_bij
  have hDtr_self_tr : ∀ x y : ClosedD2, x ≠ y → D_tr.core x = D_tr.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_tr) (discCoreMap4D D_tr) x.1 y.1 ≠ 0 := by
    intro x y hne hxy
    obtain ⟨es, hes⟩ := htr_e_self
    let p0 := es.symm ⟨(x, y), ⟨hne, hxy⟩⟩
    have hp_eq := hes p0
    simp only [p0, Equiv.apply_symm_apply] at hp_eq
    rw [hp_eq]; exact hst_self_tr p0.1.1 p0.1.2 p0.2.1 p0.2.2
  have hDtr_S_tr : ∀ (j : Fin m) (x : ClosedD2) (y : SphereS2), D_tr.core x = (S_arr j).core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_tr) (sphereLocalCoreMap4D (S_arr j) y)
        x.1 (sphereLocalCoord4D y) ≠ 0 := by
    intro j x y hxy
    obtain ⟨eS, heS⟩ := htr_S j
    let p0 := eS.symm ⟨(x, y), hxy⟩
    have hp_eq := heS p0
    simp only [p0, Equiv.apply_symm_apply] at hp_eq
    rw [hp_eq]; exact hDst_S_tr j p0.1.1 p0.1.2 p0.2
  obtain ⟨D₁, hD₁_rng_tr, _, _, hD₁_col_tr, _, hD₁_bij, hD₁_self_c, hD₁_E_c, hD₁_cl, hD₁_Z,
      hD₁_e_self, hD₁_e_S, hD₁_e_E, _, hD₁_no_tr_S, hD₁_no_tr_E⟩ :=
    swarmW09B_disc_eliminate_bad_self_dp_collar P.orient S_arr E_arr hZ_dp_fin
      D_tr (R := 3 / 8) (by norm_num) (by norm_num) (fun j => hGt_b (eI j).1)
      hDtr_bij htr_self_c htr_E_c
      (fun j => (hD_aux_disj_K_bdy.mono_right (Set.subset_union_right.trans' (Set.subset_iUnion _ _))).mono_left hDtr_rng)
      P.isClosed_K_union_bdy htr_cl htr_Z hDtr_self_tr hDtr_S_tr htr_E_tr (ε_dist := 1) one_pos
  have hD₁_rng : Set.range D₁.framing ⊆ Set.range D_aux.framing := hD₁_rng_tr.trans hDtr_rng
  have hD₁_col : ∀ p : StandardHandle, (3 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D₁.framing p = D_aux.framing p :=
    fun p hp => (hD₁_col_tr p hp).trans (hDtr_col p hp)
  have hD₁_self_tr : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := by
    intro x y hne hxy
    obtain ⟨es, hes⟩ := hD₁_e_self
    let p0 := es.symm ⟨(x, y), ⟨hne, hxy⟩⟩
    have hp_eq := hes p0; simp only [p0, Equiv.apply_symm_apply] at hp_eq
    rw [hp_eq]; exact hDtr_self_tr p0.1.1 p0.1.2 p0.2.1 p0.2.2
  have hD₁_hit_Irel : ∀ (x : ClosedD2) (l : ι),
      D₁.core x ∈ Set.range (A.F l).core ∪ Set.range (A.G l).core → l ∈ I_rel := by
    intro x l hl
    rw [hI_rel_mem]
    refine ⟨D₁.core x, ?_, hD₁_rng (D₁.range_core_subset ⟨x, rfl⟩)⟩
    rcases hl with ⟨w, hw⟩ | ⟨u, hu⟩
    · exact Or.inl (hw ▸ (A.F l).range_core_subset ⟨w, rfl⟩)
    · exact Or.inr (hu ▸ (A.G l).range_core_subset ⟨u, rfl⟩)
  have hD₁_E_tr_all : ∀ (x : ClosedD2) (l : ι) (w : ClosedD2), D₁.core x = (A.F l).core w →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (A.F l)) x.1 w.1 ≠ 0 := by
    intro x l w hEq
    have hl : l ∈ I_rel := hD₁_hit_Irel x l (Or.inl ⟨w, hEq.symm⟩)
    let j : Fin m := eI.symm ⟨l, hl⟩
    have hj : (eI j).1 = l := by simp [j]
    obtain ⟨eE, heE⟩ := hD₁_e_E j
    have hEq' : D₁.core x = (E_arr j).core w := by
      have : ∀ (l' : ι) (_ : l' = l), (A.F l').core w = (A.F l).core w := by rintro _ rfl; rfl
      exact hEq.trans (this (eI j).1 hj).symm
    let p0 := eE.symm ⟨(x, w), hEq'⟩
    have hp_eq := heE p0; simp only [p0, Equiv.apply_symm_apply] at hp_eq
    have htr_j : manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (E_arr j)) x.1 w.1 ≠ 0 := by
      rw [hp_eq]; exact htr_E_tr j p0.1.1 p0.1.2 p0.2
    have hEq_tr : ∀ (l' : ι) (_ : l' = l),
        manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (A.F l')) x.1 w.1 ≠ 0 →
        manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (A.F l)) x.1 w.1 ≠ 0 := by
      rintro _ rfl h; exact h
    exact hEq_tr (eI j).1 hj htr_j
  have hD₁_G_tr_all : ∀ (x : ClosedD2) (l : ι) (u : SphereS2), D₁.core x = (A.G l).core u →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (sphereLocalCoreMap4D (A.G l) u)
        x.1 (sphereLocalCoord4D u) ≠ 0 := by
    intro x l u hEq
    have hl : l ∈ I_rel := hD₁_hit_Irel x l (Or.inr ⟨u, hEq.symm⟩)
    let j : Fin m := eI.symm ⟨l, hl⟩
    have hj : (eI j).1 = l := by simp [j]
    obtain ⟨eS, heS⟩ := hD₁_e_S j
    have hEq' : D₁.core x = (S_arr j).core u := by
      change D₁.core x = (Gt (eI j).1).core u
      rw [hGt_core, hj]; exact hEq
    let p0 := eS.symm ⟨(x, u), hEq'⟩
    have hp_eq := heS p0; simp only [p0, Equiv.apply_symm_apply] at hp_eq
    have htr_j : manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (sphereLocalCoreMap4D (S_arr j) u)
        x.1 (sphereLocalCoord4D u) ≠ 0 := by
      rw [hp_eq]; exact hDtr_S_tr j p0.1.1 p0.1.2 p0.2
    change manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (sphereLocalCoreMap4D (Gt (eI j).1) u)
      x.1 (sphereLocalCoord4D u) ≠ 0 at htr_j
    rw [hGt_loc, hj] at htr_j; exact htr_j
  -- Assemble all 12 fields of `SwarmW04EDiscGP A D₁`
  have hD₁_dp_open : ∀ z₁ z₂ : ClosedD2, z₁ ≠ z₂ → D₁.core z₁ = D₁.core z₂ →
      (z₁ : Euc 2) ∈ OpenD2 ∧ (z₂ : Euc 2) ∈ OpenD2 := fun z₁ z₂ hne hEq => by
    obtain ⟨h1, h2⟩ := hD₁_self_c z₁ z₂ hne hEq
    exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
  have hD₁_dp_fin : {zz : ClosedD2 × ClosedD2 | zz.1 ≠ zz.2 ∧ D₁.core zz.1 = D₁.core zz.2}.Finite :=
    (disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant D₁ hD₁_bij
      (fun x y hne hEq => ⟨mem_ball_zero_iff.mp (hD₁_dp_open x y hne hEq).1,
        mem_ball_zero_iff.mp (hD₁_dp_open x y hne hEq).2⟩) hD₁_self_tr).1
  have hGP : SwarmW04EDiscGP A D₁ := {
    bij := hD₁_bij
    dp_fin := hD₁_dp_fin
    dp_open := hD₁_dp_open
    bdy_avoid := fun z hz => by
      by_cases hlt : ‖(z : Euc 2)‖ < 3 / 8
      · exact hD₁_cl z hlt (Or.inr hz)
      · push Not at hlt
        have hEq : D₁.core z = D_aux.core z := hD₁_col (z, ⟨0, mem_closedBall_self zero_le_one⟩) hlt
        exact Set.disjoint_left.mp hD_aux_disj_K_bdy (hEq ▸ D_aux.range_core_subset ⟨z, rfl⟩) (Or.inr hz)
    b_avoid_F := fun q l w h =>
      Set.disjoint_left.mp hb_aux_avoid_obs ⟨q, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨l, w, h.symm⟩))
    b_avoid_G := hb_aux_avoid_G
    hitF_fin := by
      refine (I_rel.finite_toSet.biUnion fun l _ =>
        (finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
          (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _)
          (swarmW03_contMDiff_discCoreMap4D D₁).contMDiffOn
          (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _)
          (swarmW03_contMDiff_discCoreMap4D (A.F l)).contMDiffOn
          (fun x hx y hy hEq => by
            have hEq' : D₁.core ⟨x, hx⟩ = (A.F l).core ⟨y, hy⟩ := by
              rwa [discCoreMap4D_eq_core D₁ ⟨x, hx⟩, discCoreMap4D_eq_core (A.F l) ⟨y, hy⟩] at hEq
            exact ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
              (hD₁_E_tr_all ⟨x, hx⟩ l ⟨y, hy⟩ hEq')) hEq)).image
          (fun pq : Euc 2 × Euc 2 => if h : pq.1 ∈ ClosedD2 ∧ pq.2 ∈ ClosedD2 then
            ((⟨pq.1, h.1⟩ : ClosedD2), l, (⟨pq.2, h.2⟩ : ClosedD2)) else
            ((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2), l,
              (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))).subset ?_
      rintro ⟨z, l, w⟩ hEq
      have hl : l ∈ I_rel := hD₁_hit_Irel z l (Or.inl ⟨w, hEq.symm⟩)
      refine mem_iUnion₂.mpr ⟨l, hl, ⟨(z.1, w.1), ⟨z.2, w.2, ?_⟩, ?_⟩⟩
      · rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
      · dsimp only; rw [dite_eq_left ⟨z.2, w.2⟩]
    hitF_tr := hD₁_E_tr_all
    hitG_fin := fun l => by
      by_cases hl : l ∈ I_rel
      · let j : Fin m := eI.symm ⟨l, hl⟩
        have hj : (eI j).1 = l := by simp [j]
        obtain ⟨e1, _⟩ := hst_S j
        obtain ⟨e2, _⟩ := htr_S j
        obtain ⟨e3, _⟩ := hD₁_e_S j
        have hEq_aux : {q : ClosedD2 × SphereS2 | D_aux.core q.1 = (S_arr j).core q.2} =
            {q : ClosedD2 × SphereS2 | D_aux.core q.1 = (A.G l).core q.2} := by
          ext ⟨x, u⟩
          change D_aux.core x = (Gt (eI j).1).core u ↔ D_aux.core x = (A.G l).core u
          rw [hGt_core, hj]
        have hfin_aux : {q : ClosedD2 × SphereS2 | D_aux.core q.1 = (S_arr j).core q.2}.Finite := by
          rw [hEq_aux]; exact hD_aux_hitG_fin l
        have hfin_D₁ : {q : ClosedD2 × SphereS2 | D₁.core q.1 = (S_arr j).core q.2}.Finite :=
          swarmW04E_finite_of_equiv hfin_aux ⟨e1.trans (e2.trans e3)⟩
        have hEq_D₁ : {q : ClosedD2 × SphereS2 | D₁.core q.1 = (A.G l).core q.2} =
            {q : ClosedD2 × SphereS2 | D₁.core q.1 = (S_arr j).core q.2} := by
          ext ⟨x, u⟩
          change D₁.core x = (A.G l).core u ↔ D₁.core x = (Gt (eI j).1).core u
          rw [hGt_core, hj]
        rw [hEq_D₁]; exact hfin_D₁
      · suffices hEq : {q : ClosedD2 × SphereS2 | D₁.core q.1 = (A.G l).core q.2} = ∅ by
          rw [hEq]; exact Set.finite_empty
        ext ⟨x, u⟩
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hEq
        exact hl (hD₁_hit_Irel x l (Or.inr ⟨u, hEq.symm⟩))
    hitG_tr := hD₁_G_tr_all
    avoid_dp := fun z a b' hab hEq hza => by
      have ha_in : swarmW04ESheetIdx a ∈ I_rel := by
        cases a with
        | inl p => exact hD₁_hit_Irel z p.1 (Or.inl ⟨p.2, hza.symm⟩)
        | inr p => exact hD₁_hit_Irel z p.1 (Or.inr ⟨p.2, hza.symm⟩)
      have hb_in : swarmW04ESheetIdx b' ∈ I_rel := by
        cases b' with
        | inl p => exact hD₁_hit_Irel z p.1 (Or.inl ⟨p.2, (hza.trans hEq).symm⟩)
        | inr p => exact hD₁_hit_Irel z p.1 (Or.inr ⟨p.2, (hza.trans hEq).symm⟩)
      exact Set.disjoint_left.mp hD₁_Z ⟨z, rfl⟩ ⟨a, b', hab, ha_in, hb_in, hza.symm, (hza.trans hEq).symm⟩
    dp_avoid := fun z₁ z₂ hne hEq a hza => by
      cases a with
      | inl p =>
        have hl : p.1 ∈ I_rel := hD₁_hit_Irel z₁ p.1 (Or.inl ⟨p.2, hza.symm⟩)
        let j : Fin m := eI.symm ⟨p.1, hl⟩
        have hj : (eI j).1 = p.1 := by simp [j]
        have hza' : D₁.core z₁ = (E_arr j).core p.2 := by
          have : ∀ (l' : ι) (_ : l' = p.1), (A.F l').core p.2 = (A.F p.1).core p.2 := by rintro _ rfl; rfl
          exact hza.trans (this (eI j).1 hj).symm
        exact hD₁_no_tr_E j z₁ z₂ p.2 hne hEq hza'
      | inr p =>
        have hl : p.1 ∈ I_rel := hD₁_hit_Irel z₁ p.1 (Or.inr ⟨p.2, hza.symm⟩)
        let j : Fin m := eI.symm ⟨p.1, hl⟩
        have hj : (eI j).1 = p.1 := by simp [j]
        have hza' : D₁.core z₁ = (S_arr j).core p.2 := by
          change D₁.core z₁ = (Gt (eI j).1).core p.2
          rw [hGt_core, hj]; exact hza
        exact hD₁_no_tr_S j z₁ z₂ p.2 hne hEq hza'
  }
  have hD₁_E_lt : ∀ (x : ClosedD2) (l : ι) (w : ClosedD2), D₁.core x = (A.F l).core w → ‖(x : Euc 2)‖ < 3 / 8 := by
    intro x l w hEq
    have hl : l ∈ I_rel := hD₁_hit_Irel x l (Or.inl ⟨w, hEq.symm⟩)
    let jI : Fin m := eI.symm ⟨l, hl⟩
    have hjI : (eI jI).1 = l := by simp [jI]
    have hEq' : D₁.core x = (E_arr jI).core w := by
      have : ∀ (l' : ι) (_ : l' = l), (A.F l').core w = (A.F l).core w := by rintro _ rfl; rfl
      exact hEq.trans (this (eI jI).1 hjI).symm
    exact (hD₁_E_c jI x w hEq').1
  exact ⟨{
    r_aux := r_aux
    b_aux := b_aux
    D_aux := D_aux
    D₁ := D₁
    hr_aux0 := hr_aux0
    hr_aux4 := hr_aux4
    hr_aux_top := hr_aux_top
    hr_aux_W := hr_aux_W
    hW_clean_near := hW_clean_near
    hD_aux_eq := fun _ => rfl
    hrange_aux := hrange_aux
    hD₁_rng := hD₁_rng
    hD₁_col := hD₁_col
    hD₁_E_lt := hD₁_E_lt
    hGP := hGP
  }⟩

set_option maxHeartbeats 1600000 in
/-- **Per-Pair Band-Localized DP Avoidance + Tubing + Open-Cover Lens Splice**:
For each Whitney pair `k` of `F : SwarmW04GWholeFamily A`, constructs a clean smooth regular lens
map `Ψ'` agreeing with `(F.W k).Ψ_W` near `parabLensBdry4D`, mapping ALL of `parabLensInt2D`
outside `stage3WhitneyObstacle P A.F`, with `stage4PieceRadius_A3`-small image and a positive
self-double-point margin `δ_dp' > 0`! -/
theorem swarmW04H2_exists_perPair_cleanLens
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) :
    ∃ (r_W' r_top' δ_dp' : ℝ) (Ψ' : Euc4 → M),
      0 < r_W' ∧ r_W' ≤ (F.W k).r_W ∧
      0 < r_top' ∧ r_top' ≤ min r_W' (F.W k).r_top ∧
      0 < δ_dp' ∧ δ_dp' ≤ r_top' / 2 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ' (Metric.thickening r_W' parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_W' parabLens4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ' z) ∘ Ψ') z)) ∧
      (∀ z ∈ Metric.thickening r_top' parabLensBdry4D, Ψ' z = (F.W k).Ψ_W z) ∧
      Disjoint (Ψ' '' Metric.thickening r_W' parabLens4D) K ∧
      (∀ p ∈ parabLensInt2D, Ψ' (swarmW04LensLift p) ∉ stage3WhitneyObstacle P A.F) ∧
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Ψ' '' Metric.thickening r_W' parabLens4D) ∧
      (∀ p ∈ Metric.thickening δ_dp' parabLensBdry2D, p ∈ parabLens2D →
        ∀ q ∈ parabLens2D, p ≠ q → Ψ' (swarmW04LensLift p) ≠ Ψ' (swarmW04LensLift q)) := by
  classical
  let W := F.W k
  obtain ⟨G⟩ := swarmW04H2_perPair_gp_disc F k
  let r_aux := G.r_aux
  let b_aux := G.b_aux
  let D_aux := G.D_aux
  let D₁ := G.D₁
  have hr_aux0 : 0 < r_aux := G.hr_aux0
  have hr_aux4 : r_aux ≤ 1 / 4 := G.hr_aux4
  have hr_aux_top : r_aux ≤ W.r_top := G.hr_aux_top
  have hW_clean_near := G.hW_clean_near
  have hrange_aux := G.hrange_aux
  have hD₁_rng := G.hD₁_rng
  have hD₁_col := G.hD₁_col
  have hGP := G.hGP
  have hD₁_bij : SwarmW04EDiscBij D₁ := hGP.bij
  -- Step 5: Band-localized simultaneous multi-pipe tubing inside `{‖u‖ < 3 / 8}` → `D₂`!
  obtain ⟨S_t, n, T, hgb, hgs⟩ := swarmW04E_exists_tubeData A hGP
  have hTy_lt : ∀ j : Fin n, ‖(T.y j : Euc 2)‖ < 3 / 8 := fun j =>
    G.hD₁_E_lt (T.y j) (T.i j) (T.x j) (T.hit_eq j)
  obtain ⟨ρ_cap, hρ_pos, hρ_ball, hdisj_cap⟩ :=
    swarmW04H2_exists_disjoint_caps_in_ball T.y T.y_inj hTy_lt
  -- Build pipe data for each hit `j : Fin n`
  have hpipe_j : ∀ j : Fin n,
      ∃ (D_loc : CInfFramedDisc b_aux) (g_m : CInfFramedSphere M K)
        (T_loc : SmoothPipeTubingData D_loc g_m) (r_supp r_out : ℝ) (K_arc : Set (Euc 2)),
        T_loc.x₀ = (T.y j : Euc 2) ∧ T_loc.ρ₀ < r_supp ∧ r_supp < ρ_cap j ∧
        T_loc.u₀ = T.u j ∧ T_loc.η ≤ swarmW04CEtaTube ∧
        D_loc.core = D₁.core ∧
        Set.range D_loc.framing ⊆ Set.range D₁.framing ∧
        (∀ x w : Euc 2, r_supp ≤ ‖x - (T.y j : Euc 2)‖ →
          D_loc.extMap (euc2ProdToEuc4 (x, w)) = D₁.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
        SwarmW04EDiscBij D_loc ∧
        (∀ y : SphereS2, ∃ y' : SphereS2, (y' = T.u j ↔ y = T.u j) ∧ g_m.core y = (T.g j).core y') ∧
        Set.range g_m.framing ⊆ Set.range (T.g j).framing ∧
        SwarmW04ESphereBij g_m ∧
        T_loc.pipeChart.imgBall ⊆ (A.F (T.i j)).framing '' handleInterior ∧
        Disjoint T_loc.pipeChart.imgBall (⋃ l ∈ S_t.erase (T.i j), Set.range (A.F l).core) ∧
        Set.range (A.F (T.i j)).core ∩ T_loc.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
          T_loc.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    intro j
    let l₀ := T.i j
    let F₀ := A.F l₀
    let Zdp : Set (Euc 2) := (fun ww : ClosedD2 × ClosedD2 => (ww.1 : Euc 2)) ''
      {ww | ww.1 ≠ ww.2 ∧ F₀.core ww.1 = F₀.core ww.2}
    let ZFF : Set (Euc 2) := ⋃ l ∈ S_t.erase l₀, (fun ww : ClosedD2 × ClosedD2 => (ww.1 : Euc 2)) ''
      {ww | F₀.core ww.1 = (A.F l).core ww.2}
    let Zg : Set (Euc 2) := (fun q : Fin n => (T.xe q : Euc 2)) '' {q | q ≠ j ∧ T.i q = l₀}
    let ZD : Set (Euc 2) := (fun q : Fin n => (T.x q : Euc 2)) '' {q | q ≠ j ∧ T.i q = l₀}
    let Z : Set (Euc 2) := Zdp ∪ ZFF ∪ Zg ∪ ZD
    have hZ_fin : Z.Finite :=
      (((T.F_dp_fin l₀).image _).union ((Finset.finite_toSet _).biUnion fun l hl =>
        (T.F_F_fin l₀ l (Finset.ne_of_mem_erase hl).symm).image _)).union
        ((Set.toFinite _).image _) |>.union ((Set.toFinite _).image _)
    have hxs_Z : (T.x j : Euc 2) ∉ Z := by
      rintro (((h | h) | h) | h)
      · obtain ⟨ww, ⟨hne, heq⟩, hw1⟩ := h
        have h1 : ww.1 = T.x j := Subtype.ext hw1; rw [h1] at hne heq
        exact T.hit_simple j l₀ ww.2 (fun h => hne (congrArg Prod.snd h).symm) (heq.symm.trans (T.hit_eq j).symm)
      · obtain ⟨l, hl, ww, heq, hw1⟩ := mem_iUnion₂.mp h
        have h1 : ww.1 = T.x j := Subtype.ext hw1
        have heq' : F₀.core ww.1 = (A.F l).core ww.2 := heq
        rw [h1] at heq'
        exact T.hit_simple j l ww.2 (fun h => Finset.ne_of_mem_erase hl (congrArg Prod.fst h))
          (heq'.symm.trans (T.hit_eq j).symm)
      · obtain ⟨q, ⟨_, hqi⟩, hqe⟩ := h
        have h1 : T.xe q = T.x j := Subtype.ext hqe
        exact T.g_avoid_hits j q (T.u q) (by rw [T.g_hit q, hqi, h1, ← T.hit_eq j])
      · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
        have h1 : T.x q = T.x j := Subtype.ext hqe
        have hyne : T.y q ≠ T.y j := fun h => hq (T.y_inj h)
        have h2 : D₁.core (T.y q) = D₁.core (T.y j) := by rw [T.hit_eq q, T.hit_eq j, hqi, h1]
        exact T.D₀_dp_F (T.y q) (T.y j) l₀ (T.x j) hyne h2 (h2.trans (T.hit_eq j))
    have hxe_Z : (T.xe j : Euc 2) ∉ Z := by
      rintro (((h | h) | h) | h)
      · obtain ⟨ww, ⟨hne, heq⟩, hw1⟩ := h
        have h1 : ww.1 = T.xe j := Subtype.ext hw1; rw [h1] at hne heq
        exact T.xe_simple_F j l₀ ww.2 (fun h => hne (congrArg Prod.snd h).symm) (heq.symm.trans (T.g_hit j).symm)
      · obtain ⟨l, hl, ww, heq, hw1⟩ := mem_iUnion₂.mp h
        have h1 : ww.1 = T.xe j := Subtype.ext hw1
        have heq' : F₀.core ww.1 = (A.F l).core ww.2 := heq
        rw [h1] at heq'
        exact T.xe_simple_F j l ww.2 (fun h => Finset.ne_of_mem_erase hl (congrArg Prod.fst h))
          (heq'.symm.trans (T.g_hit j).symm)
      · obtain ⟨q, ⟨hq, hqi⟩, hqe⟩ := h
        have h1 : T.xe q = T.xe j := Subtype.ext hqe
        exact T.xe_simple_g j q (T.u q) hq (by rw [T.g_hit q, T.g_hit j, hqi, h1])
      · obtain ⟨q, ⟨_, hqi⟩, hqe⟩ := h
        have h1 : T.x q = T.xe j := Subtype.ext hqe
        exact T.xe_simple_D j (T.y q) (by rw [T.hit_eq q, T.g_hit j, hqi, h1])
    have hx_ne : (T.x j : Euc 2) ≠ (T.xe j : Euc 2) := fun h =>
      T.g_avoid_hits j j (T.u j) (by rw [T.g_hit j, ← Subtype.ext h, T.hit_eq j])
    have hF_strong : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F₀.core x₂ = discCoreMap4D F₀ x₁ →
        (x₂ : Euc 2) = x₁ := by
      rintro x₁ ⟨hx1o, hx1Z⟩ x₂ heq
      by_contra hne
      rw [discCoreMap4D_eq_core F₀ ⟨x₁, Metric.ball_subset_closedBall hx1o⟩] at heq
      exact hx1Z (Or.inl (Or.inl (Or.inl ⟨(⟨x₁, Metric.ball_subset_closedBall hx1o⟩, x₂),
        ⟨fun h => hne (congrArg Subtype.val h).symm, heq.symm⟩, rfl⟩)))
    have hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
        discCoreMap4D F₀ x₁ = discCoreMap4D F₀ x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ heq =>
      hF_strong x₂ hx₂ ⟨x₁, Metric.ball_subset_closedBall hx₁.1⟩
        (by rw [← discCoreMap4D_eq_core F₀ ⟨x₁, Metric.ball_subset_closedBall hx₁.1⟩]; exact heq)
    let C_av : Set M := ⋃ l ∈ S_t.erase l₀, Set.range (A.F l).core
    have hC_cpt : IsCompact C_av :=
      (Finset.finite_toSet _).isCompact_biUnion fun l _ => isCompact_range (A.F l).core.continuous
    have hC_disj : Disjoint (discCoreMap4D F₀ '' (OpenD2 \ Z)) C_av := by
      rw [Set.disjoint_left]
      rintro _ ⟨w, ⟨hwo, hwZ⟩, rfl⟩ hC
      rw [discCoreMap4D_eq_core F₀ ⟨w, Metric.ball_subset_closedBall hwo⟩] at hC
      obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.mp hC
      exact hwZ (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr
        ⟨l, hl, ⟨(⟨w, Metric.ball_subset_closedBall hwo⟩, v), hv.symm, rfl⟩⟩))))
    have hDF_eq : discCoreMap4D D₁ (T.y j : Euc 2) = discCoreMap4D F₀ (T.x j : Euc 2) := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact T.hit_eq j
    have hgF_eq : (T.g j).core (T.u j) = discCoreMap4D F₀ (T.xe j : Euc 2) := by
      rw [discCoreMap4D_eq_core]; exact T.g_hit j
    obtain ⟨D_loc, g_m, T_loc, r_supp, r_out, K_arc,
        hTx, hTρ, hr_cap, hTu, _, hTη, hDm_core, hDm_rng, _, hDm_ext, _, hDm_bij,
        _, hgm_pt, hgm_rng, hgm_bij, _, hK_sub, _, _, _, hro_le, hImg_sub, hC_disj', hPlaneA⟩ :=
      swarmW07_exists_pipeData_along_arc P.orient F₀ (T.F_bij l₀) D₁ hD₁_bij (T.g j) (T.g_bij j)
        (T.x_open j) (T.xe_open j) hx_ne hZ_fin hxs_Z hxe_Z (T.y_open j)
        hDF_eq (T.hit_tr j) (T.u j) hgF_eq (T.g_tr j) hF_arc_inj hC_cpt hC_disj
        (r_tube_max := 1) one_pos (hρ_pos j)
    have hImg_int : T_loc.pipeChart.imgBall ⊆ F₀.framing '' handleInterior := by
      refine hImg_sub.trans ?_
      rintro _ ⟨_, ⟨⟨xF, bF⟩, ⟨hxF, hbF⟩, rfl⟩, rfl⟩
      have hxo : xF ∈ OpenD2 := (hK_sub hxF).1
      have hbo : bF ∈ OpenD2 := by
        rw [mem_ball_zero_iff] at hbF ⊢
        linarith [hro_le.trans (min_le_left _ _)]
      exact ⟨(⟨xF, Metric.ball_subset_closedBall hxo⟩, ⟨bF, Metric.ball_subset_closedBall hbo⟩),
        ⟨hxo, hbo⟩, (F₀.extMap_eq _).symm⟩
    exact ⟨D_loc, g_m, T_loc, r_supp, r_out, K_arc, hTx, hTρ, hr_cap, hTu, hTη, hDm_core, hDm_rng,
      hDm_ext, hDm_bij, hgm_pt, hgm_rng, hgm_bij, hImg_int, hC_disj'.mono_left hImg_sub, hPlaneA hF_strong⟩
  choose D_loc g_m T_loc r_supp r_out K_arc
    hTx hTρ hr_cap hTu hTη hDm_core hDm_rng hDm_ext hDm_bij hgm_pt hgm_rng hgm_bij hImg_int hImg_C hPlaneA
    using hpipe_j
  obtain ⟨D_all, T_all, hDall_core, hDall_rng, hDall_out, hDall_bij, hdisj_all, hTall_eq⟩ :=
    swarmW07_glue_disjoint_pipeData D₁ n (fun j => (T.y j : Euc 2)) ρ_cap hdisj_cap hD₁_bij
      D_loc g_m T_loc hTx (fun j => (hTρ j).trans (hr_cap j)) hDm_core hDm_bij
      (fun j => ⟨r_supp j, hTρ j, hr_cap j, hDm_ext j⟩) hDm_rng
  have hη_all : ∀ j : Fin n, (T_all j).η ≤ swarmW04CEtaTube := fun j => by
    rw [(hTall_eq j).2.2.2.2.1]; exact hTη j
  let D₂ : CInfFramedDisc b_aux := swarmW04CMultiTube T_all hdisj_all hη_all
  have hD₂_bij : SwarmW04EDiscBij D₂ := fun p =>
    swarmW07_multiExt_bijective_fderiv hDall_bij hgm_bij T_all hdisj_all hη_all p
  have hD₂_col : ∀ p : StandardHandle, (3 / 8 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D₂.framing p = D_aux.framing p := by
    intro p hp
    have hout_cap : ∀ j : Fin n, ρ_cap j ≤ ‖(p.1 : Euc 2) - (T.y j : Euc 2)‖ := fun j => by
      have htri : ‖(p.1 : Euc 2)‖ ≤ ‖(p.1 : Euc 2) - (T.y j : Euc 2)‖ + ‖(T.y j : Euc 2)‖ := by
        simpa using norm_add_le ((p.1 : Euc 2) - (T.y j : Euc 2)) (T.y j : Euc 2)
      linarith [hρ_ball j]
    have hout_T : ∀ j : Fin n, (T_all j).ρ₀ ≤ ‖(p.1 : Euc 2) - (T_all j).x₀‖ := fun j => by
      rw [(hTall_eq j).1, (hTall_eq j).2.1, hTx j]
      linarith [hout_cap j, hTρ j, hr_cap j]
    rw [swarmW04CMultiTube_framing_outside (T := T_all) (hdisj := hdisj_all) (hη := hη_all) hout_T,
      hDall_out p hout_cap, hD₁_col p hp]
  -- `D₂.core` avoids `stage3WhitneyObstacle P A.F` EVERYWHERE!
  have hD₂_clean : ∀ x : ClosedD2, D₂.core x ∉ stage3WhitneyObstacle P A.F := by
    intro x hobs
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hex : ∃ j : Fin n, ‖(x : Euc 2) - (T_all j).x₀‖ ≤ (T_all j).ρ₀
    · obtain ⟨j, hj⟩ := hex
      by_cases hdual : ‖(x : Euc 2) - (T_all j).x₀‖ ≤ 1 / 2 * (T_all j).ρ₀
      · have hval : D₂.core x = (g_m j).core ⟨swarmW04CSpherePt (T_all j) x.1, swarmW04C_spherePt_mem _ _⟩ := by
          have h1 : D₂.framing p0 =
              (g_m j).extMap (swarmW04CSpherePt (T_all j) x.1, swarmW04CFlip (0 : Euc 2)) :=
            swarmW04CMultiTube_framing_dual (T := T_all) (hdisj := hdisj_all) (hη := hη_all) j (p := p0) hdual
          have hfl0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext i; fin_cases i <;> simp [swarmW04CFlip]
          change D₂.framing p0 = _
          rw [h1, hfl0]
          exact (g_m j).extMap_eq ⟨swarmW04CSpherePt (T_all j) x.1, swarmW04C_spherePt_mem _ _⟩
            ⟨0, mem_closedBall_self zero_le_one⟩
        obtain ⟨y', hy'_iff, hy'_eq⟩ := hgm_pt j ⟨swarmW04CSpherePt (T_all j) x.1, swarmW04C_spherePt_mem _ _⟩
        have hy'_ne : y' ≠ T.u j := by
          intro hEq_u
          have hne0 := swarmW04H2_spherePt_ne_u0 (T_all j) x.1
          rw [(hTall_eq j).2.2.1, hTu j] at hne0
          exact hne0 (hy'_iff.mp hEq_u)
        rw [hval, hy'_eq] at hobs
        rcases hobs with (hK | hB) | hF
        · exact Set.disjoint_left.mp (T.g j).disjoint_K ((T.g j).range_core_subset ⟨y', rfl⟩) hK
        · exact hgb j y' hB
        · obtain ⟨l, z, hz⟩ := mem_iUnion.mp hF
          exact hy'_ne (T.g_unique j l y' z hz.symm).2.1
      · push Not at hdual
        have hval : D₂.core x = (T_all j).pipeChart.scaledEmbed (modelFramedTube4D (T_all j).η
            (euc2ProdToEuc4 ((T_all j).ρ₀⁻¹ • ((x : Euc 2) - (T_all j).x₀), 0))) := by
          change D₂.framing p0 = _
          exact swarmW04CMultiTube_framing_tube (T := T_all) (hdisj := hdisj_all) (hη := hη_all) j (p := p0) hdual.le hj
        have hmem_t := swarmW04C_tube_handle_mem (T_all j) (q := p0) hdual.le hj
        have hpc_eq : (T_all j).pipeChart = (T_loc j).pipeChart := (hTall_eq j).2.2.2.2.2
        have hmem_img : D₂.core x ∈ (T_loc j).pipeChart.imgBall := by
          rw [hval, ← hpc_eq]
          exact (T_all j).pipeChart.scaledEmbed_subset_imgBall (T_all j).pipe_scale.le ⟨_, hmem_t.1, rfl⟩
        have hmem_int : D₂.core x ∈ (A.F (T.i j)).framing '' handleInterior := hImg_int j hmem_img
        rcases hobs with (hK | hB) | hF
        · exact Set.disjoint_left.mp (A.F (T.i j)).disjoint_K (Set.image_subset_range _ _ hmem_int) hK
        · obtain ⟨l, hl⟩ := mem_iUnion.mp hB
          by_cases hli : l = T.i j
          · rw [hli] at hl; exact Set.disjoint_left.mp (A.F_int_disj_bdy (T.i j)) hmem_int hl
          · exact Set.disjoint_left.mp (A.F_disj_bdy_ne (T.i j) l (Ne.symm hli))
              (Set.image_subset_range _ _ hmem_int) hl
        · obtain ⟨l, z, hz⟩ := mem_iUnion.mp hF
          by_cases hli : l = T.i j
          · subst hli
            have hpt_mem : D₂.core x ∈ Set.range (A.F (T.i j)).core ∩
                (T_loc j).pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
              ⟨⟨z, hz⟩, by rw [hval, ← hpc_eq]; exact ⟨_, hmem_t.1, rfl⟩⟩
            obtain ⟨a, ⟨haA, ha2⟩, hae⟩ := hPlaneA j hpt_mem
            rw [hval, ← hpc_eq] at hae
            have heq_a := (T_all j).pipeChart.scaledEmbed_injOn (T_all j).pipe_scale.le ha2 hmem_t.1 hae
            exact hmem_t.2 (heq_a ▸ haA)
          · by_cases hlS : l ∈ S_t
            · exact Set.disjoint_left.mp (hImg_C j) hmem_img
                (mem_iUnion₂.mpr ⟨l, Finset.mem_erase.mpr ⟨hli, hlS⟩, z, hz⟩)
            · exact Set.disjoint_left.mp (T.S_rel j l hlS) ⟨z, hz⟩ (Set.image_subset_range _ _ hmem_int)
    · push Not at hex
      have hval : D₂.core x = D₁.core x := by
        have hout : D₂.framing p0 = D_all.framing p0 :=
          swarmW04CMultiTube_framing_outside (T := T_all) (hdisj := hdisj_all) (hη := hη_all) (p := p0)
            (fun j => (hex j).le)
        change D₂.framing p0 = D₁.core x
        rw [hout]
        change D_all.core x = D₁.core x
        rw [hDall_core]
      rw [hval] at hobs
      rcases hobs with (hK | hB) | hF
      · exact Set.disjoint_left.mp D₁.disjoint_K (D₁.range_core_subset ⟨x, rfl⟩) hK
      · exact hGP.bdy_avoid x hB
      · obtain ⟨l, z, hz⟩ := mem_iUnion.mp hF
        obtain ⟨j, rfl⟩ := T.hit_all x l z hz.symm
        have hle := hex j
        rw [(hTall_eq j).1, hTx j, sub_self, norm_zero] at hle
        linarith [(T_all j).ρ₀_pos]
  -- Range containment for `D₂`
  have hD₂_rng : Set.range D₂.framing ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∪
      ⋃ l ∈ Set.range T.i, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
    intro v hv
    rcases swarmW04CMultiTube_range_subset hv with (h | h) | h
    · exact Or.inl (hrange_aux (hD₁_rng (hDall_rng h)))
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      rw [(hTall_eq j).2.2.2.2.2] at hj
      exact Or.inr (mem_iUnion₂.mpr ⟨T.i j, ⟨j, rfl⟩, Or.inl (Set.image_subset_range _ _ (hImg_int j hj))⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion₂.mpr ⟨T.i j, ⟨j, rfl⟩, Or.inr (hgs j (hgm_rng j hj))⟩)
  -- Step 6: Splice `D₂` back into `W.Ψ_W` via `swarmW04H2_splice_disc_into_lens` (`R_mod = 7 / 16`)!
  obtain ⟨r_W', r_top', Ψ', hrW'_pos, hrW'_le, hrtop'_pos, hrtop'_le,
      hΨ'_sm, hΨ'_bij, hΨ'_eq, hΨ'_core_in, hΨ'_core_out, hΨ'_rng⟩ :=
    swarmW04H2_splice_disc_into_lens W.hrW_pos hr_aux0 hr_aux4
      (R_mod := 7 / 16) (by norm_num) (by norm_num)
      W.Ψ_W W.contMDiffOn_Ψ W.bij_fderiv_Ψ D₂ hD₂_bij
      (fun p hp => (hD₂_col p (by linarith)).trans (G.hD_aux_eq p))
  have hΨ'_rng_full : Ψ' '' Metric.thickening r_W' parabLens4D ⊆
      W.Ψ_W '' Metric.thickening W.r_W parabLens4D ∪
        ⋃ l ∈ Set.range T.i, (Set.range (A.F l).framing ∪ Set.range (A.G l).framing) := by
    intro v hv
    rcases hΨ'_rng hv with h | h
    · exact Or.inl h
    · exact hD₂_rng h
  have hΨ'_small : HasControlDiameter r (stage4PieceRadius_A3 η_fill)
      (Ψ' '' Metric.thickening r_W' parabLens4D) :=
    swarmW04E_small_of_range A W.small (fun l hl => by
      obtain ⟨j, hj⟩ := hl
      subst hj
      exact ⟨D₁.core (T.y j), by rw [T.hit_eq j]; exact (A.F (T.i j)).range_core_subset ⟨_, rfl⟩,
        hrange_aux (hD₁_rng (D₁.range_core_subset ⟨_, rfl⟩))⟩) hΨ'_rng_full
  have hΨ'_disj_K : Disjoint (Ψ' '' Metric.thickening r_W' parabLens4D) K := by
    rw [Set.disjoint_left]
    intro v hv hK
    rcases hΨ'_rng hv with h | h
    · exact Set.disjoint_left.mp (W.disj_K.mono_right Set.subset_union_left) h hK
    · exact Set.disjoint_left.mp D₂.disjoint_K h hK
  have hΨ'_clean : ∀ p ∈ parabLensInt2D, Ψ' (swarmW04LensLift p) ∉ stage3WhitneyObstacle P A.F := by
    intro p hp
    by_cases hin : p ∈ swarmW04GCoreParam r_aux '' OpenD2
    · obtain ⟨u, hu, rfl⟩ := hin
      rw [hΨ'_core_in u hu]
      exact hD₂_clean ⟨u, Metric.ball_subset_closedBall hu⟩
    · rw [hΨ'_core_out p hp hin]
      have hp_th : p ∈ Metric.thickening r_aux parabLensBdry2D := by
        by_contra hnot
        exact hin (swarmW04H2_coreParam_surj_away_from_bdry hr_aux0 hr_aux4 hp hnot)
      exact hW_clean_near p hp hp_th
  have hrtop'_orig : r_top' ≤ W.r_top := (hrtop'_le.trans (min_le_right _ _)).trans hr_aux_top
  obtain ⟨δ_dp', hδ_dp'_pos, hδ_dp'_le, hδ_dp'⟩ :=
    swarmW04H2_exists_self_dp_margin_of_clean F k hrW'_pos hrtop'_pos
      (hrtop'_le.trans (min_le_left _ _)) hrtop'_orig hΨ'_sm hΨ'_eq hΨ'_clean
  exact ⟨r_W', r_top', δ_dp', Ψ', hrW'_pos, hrW'_le, hrtop'_pos,
    le_min (hrtop'_le.trans (min_le_left _ _)) hrtop'_orig, hδ_dp'_pos, hδ_dp'_le,
    hΨ'_sm, hΨ'_bij, hΨ'_eq, hΨ'_disj_K, hΨ'_clean, hΨ'_small, hδ_dp'⟩

end PerPairCleanTube

/-! ## Section 3: Family-Wide `CrossGeneric_v4` Lens Family (`09B1` + Splice) -/

section GlobalCrossGeneric

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Global Clean `CrossGeneric_v4` Whitney Lens Family**:
Extends `SwarmW04GWholeFamily A` with smooth regular lens maps `Ψ k` agreeing identically with
`(F.W k).Ψ_W` near `parabLensBdry4D`, mapping ALL of `parabLensInt2D` outside
`stage3WhitneyObstacle P A.F`, with `stage4PieceRadius_A3`-small images, globally `LocallyFinite`,
and satisfying FULL FAMILY-WIDE `CrossGeneric_v4` (`cross_transverse`, `cross_finite_dp`,
`cross_no_triple`) across all `k, l` and all interior points `p, q ∈ parabLensInt2D`! -/
structure SwarmW04H2CleanCrossFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  F : SwarmW04GWholeFamily A
  r_W : F.D.κ → ℝ
  r_top : F.D.κ → ℝ
  Ψ : F.D.κ → Euc4 → M
  hrW_pos : ∀ k, 0 < r_W k
  hrtop_pos : ∀ k, 0 < r_top k
  hrtop_le : ∀ k, r_top k ≤ r_W k
  hrW_le : ∀ k, r_W k ≤ (F.W k).r_W
  hrtop_le_orig : ∀ k, r_top k ≤ (F.W k).r_top
  contMDiffOn_Ψ : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ k) (Metric.thickening (r_W k) parabLens4D)
  bij_fderiv_Ψ : ∀ k, ∀ z ∈ Metric.thickening (r_W k) parabLens4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ k z) ∘ Ψ k) z)
  eq_orig_near_bdry : ∀ k, ∀ z ∈ Metric.thickening (r_top k) parabLensBdry4D,
    Ψ k z = (F.W k).Ψ_W z
  disj_K : ∀ k, Disjoint (Ψ k '' Metric.thickening (r_W k) parabLens4D) K
  clean_int : ∀ k, ∀ p ∈ parabLensInt2D,
    Ψ k (swarmW04LensLift p) ∉ stage3WhitneyObstacle P A.F
  small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    (Ψ k '' Metric.thickening (r_W k) parabLens4D)
  lf : LocallyFinite (fun k => Ψ k '' Metric.thickening (r_W k) parabLens4D)
  cross_transverse : ∀ k l, ∀ p ∈ parabLensInt2D, ∀ q ∈ parabLensInt2D,
    (k, p) ≠ (l, q) →
    IsManifoldTransverseAt 4 (fun u => Ψ k (swarmW04LensLift u))
      (fun u => Ψ l (swarmW04LensLift u)) p q
  cross_finite_dp : ∀ k l,
    {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLensInt2D ∧ pq.2 ∈ parabLensInt2D ∧
      (k, pq.1) ≠ (l, pq.2) ∧ Ψ k (swarmW04LensLift pq.1) = Ψ l (swarmW04LensLift pq.2)}.Finite
  cross_no_triple : ∀ k l m, ∀ p ∈ parabLensInt2D, ∀ q ∈ parabLensInt2D, ∀ s ∈ parabLensInt2D,
    (k, p) ≠ (l, q) → (k, p) ≠ (m, s) → (l, q) ≠ (m, s) →
    Ψ k (swarmW04LensLift p) = Ψ l (swarmW04LensLift q) →
    Ψ k (swarmW04LensLift p) ≠ Ψ m (swarmW04LensLift s)

private structure SwarmW04H2MidFamilyData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A)
    (r_W' r_top' δ_dp' : F.D.κ → ℝ) (Ψ' : F.D.κ → Euc4 → M) where
  ρ'_top : F.D.κ → ℝ
  r_mid : F.D.κ → ℝ
  b_mid : F.D.κ → FramedDiskBoundary M K
  D_mid : ∀ k, CInfFramedDisc (b_mid k)
  ε_self : F.D.κ → ℝ
  hρ'_pos : ∀ k, 0 < ρ'_top k
  hΦtw_inj : ∀ k, Set.InjOn (F.Φ_col k ∘ topTwistDiffeo (F.W k).m) (Metric.thickening (ρ'_top k) parabLensBdry4D)
  hr_mid_pos : ∀ k, 0 < r_mid k
  hr_mid4 : ∀ k, r_mid k ≤ 1 / 4
  hr_mid_top : ∀ k, r_mid k ≤ r_top' k / 2
  hr_mid_dp : ∀ k, r_mid k ≤ δ_dp' k / 2
  hr_mid_ρ' : ∀ k, r_mid k ≤ ρ'_top k / 2
  hcl_th_sub_N : ∀ k,
    (F.Φ_col k ∘ topTwistDiffeo (F.W k).m) '' Metric.cthickening (r_mid k) parabLensBdry4D ⊆ F.N k
  hDmid_band : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D_mid k).framing p = Ψ' k (swarmW04GHandleMap (r_mid k) (handleToEuc4 p)) ∧
    (D_mid k).framing p ∈ (F.Φ_col k ∘ topTwistDiffeo (F.W k).m) '' Metric.cthickening (r_mid k) parabLensBdry4D
  hDmid_core : ∀ k (x : ClosedD2),
    (D_mid k).core x = Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) x.1))
  hDmid_rng : ∀ k, Set.range (D_mid k).framing ⊆ Ψ' k '' Metric.thickening (r_W' k) parabLens4D
  hDmid_bij : ∀ k, SwarmW04EDiscBij (D_mid k)
  hDmid_disj : ∀ k l, l ≠ k →
    Disjoint (Set.range (D_mid k).framing)
      ((F.Φ_col l ∘ topTwistDiffeo (F.W l).m) '' Metric.cthickening (r_mid l) parabLensBdry4D)
  hbmid_cl : ∀ k (p : attachingRegion),
    (b_mid k).map p ∈ (F.Φ_col k ∘ topTwistDiffeo (F.W k).m) '' Metric.cthickening (r_mid k) parabLensBdry4D
  hε_self_pos : ∀ k, 0 < ε_self k
  hε_self_avoid : ∀ k (x : ClosedD2) (y : M), ‖(x : Euc 2)‖ ≤ 7 / 16 → dist y ((D_mid k).core x) < ε_self k →
    y ∉ (fun p => Ψ' k (swarmW04LensLift p)) '' (parabLens2D \ swarmW04GCoreParam (r_mid k) '' OpenD2)

set_option maxHeartbeats 800000 in
private theorem swarmW04H2_exists_r_avoid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A)
    {r_W' r_top' : F.D.κ → ℝ} {Ψ' : F.D.κ → Euc4 → M}
    (hrW'_pos : ∀ k, 0 < r_W' k)
    (hrtop'_pos : ∀ k, 0 < r_top' k)
    (hΨ'_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ' k) (Metric.thickening (r_W' k) parabLens4D))
    (hΨ'_eq : ∀ k, ∀ z ∈ Metric.thickening (r_top' k) parabLensBdry4D, Ψ' k z = (F.W k).Ψ_W z)
    (hΨ'_clean : ∀ k, ∀ p ∈ parabLensInt2D, Ψ' k (swarmW04LensLift p) ∉ stage3WhitneyObstacle P A.F)
    (hlf' : LocallyFinite (fun k => Ψ' k '' Metric.thickening (r_W' k) parabLens4D)) :
    ∃ (ρ'_top r_avoid : F.D.κ → ℝ),
      (∀ k, 0 < ρ'_top k) ∧
      (∀ k, ρ'_top k < 1 / 4) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.Φ_col k ∘ topTwistDiffeo (F.W k).m)
        (Metric.thickening (ρ'_top k) parabLensBdry4D)) ∧
      (∀ k, Set.InjOn (F.Φ_col k ∘ topTwistDiffeo (F.W k).m)
        (Metric.thickening (ρ'_top k) parabLensBdry4D)) ∧
      (∀ k, (F.Φ_col k ∘ topTwistDiffeo (F.W k).m) '' Metric.thickening (ρ'_top k) parabLensBdry4D ⊆
        interior (F.N k)) ∧
      (∀ l, 0 < r_avoid l) ∧
      (∀ l, r_avoid l ≤ min (r_top' l / 2) (ρ'_top l / 2)) ∧
      (∀ l k, k ≠ l →
        Disjoint ((F.Φ_col l ∘ topTwistDiffeo (F.W l).m) '' Metric.thickening (r_avoid l) parabLensBdry4D)
          ((fun p => Ψ' k (swarmW04LensLift p)) '' parabLens2D)) := by
  classical
  have htw_ex : ∀ k, ∃ ρ'_top : ℝ, 0 < ρ'_top ∧ ρ'_top < 1 / 4 ∧
      (∀ z ∈ Metric.thickening ρ'_top parabLensBdry4D,
        topTwistDiffeo (F.W k).m z ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ'_top parabLensBdry4D,
        topTwistDiffeo (-(F.W k).m) (topTwistDiffeo (F.W k).m z) = z) ∧
      Set.InjOn (topTwistDiffeo (F.W k).m) (Metric.thickening ρ'_top parabLensBdry4D) := by
    intro k
    have h0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
    have h1 : min (F.ρ_cl k) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨ρ', hρ'0, hρ'le, hm, hi, hj⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m h0 h1
    exact ⟨ρ', hρ'0, lt_of_le_of_lt (hρ'le.trans (min_le_right _ _)) (by norm_num),
      fun z hz => Metric.thickening_mono (min_le_left _ _) parabLensBdry4D (hm ⟨z, hz, rfl⟩), hi, hj⟩
  choose ρ'_top hρ'_pos hρ'_lt4 htw_cl htw_inv htw_inj using htw_ex
  let Φtw (k : F.D.κ) : Euc4 → M := F.Φ_col k ∘ topTwistDiffeo (F.W k).m
  have htw_sub_ρc : ∀ k, Set.MapsTo (topTwistDiffeo (F.W k).m)
      (Metric.thickening (ρ'_top k) parabLensBdry4D) (Metric.thickening (F.ρ_c k) parabLensBdry4D) :=
    fun k z hz => Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D (htw_cl k z hz)
  have hΦtw_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φtw k)
      (Metric.thickening (ρ'_top k) parabLensBdry4D) := fun k =>
    (F.Φ_smooth k).comp (topTwistDiffeo_contDiffOn (F.W k).m (hρ'_lt4 k)).contMDiffOn (htw_sub_ρc k)
  have hΦtw_inj : ∀ k, Set.InjOn (Φtw k) (Metric.thickening (ρ'_top k) parabLensBdry4D) :=
    fun k z₁ hz₁ z₂ hz₂ hEq =>
      htw_inj k hz₁ hz₂ (F.Φ_inj k (htw_sub_ρc k hz₁) (htw_sub_ρc k hz₂) hEq)
  have hΦtw_sub_N : ∀ k, Φtw k '' Metric.thickening (ρ'_top k) parabLensBdry4D ⊆ interior (F.N k) := by
    intro k; rintro _ ⟨z, hz, rfl⟩
    exact F.Φ_sub k ⟨topTwistDiffeo (F.W k).m z, htw_sub_ρc k hz, rfl⟩
  have hΦtw_bdry_obs : ∀ k, ∀ z ∈ parabLensBdry4D, Φtw k z ∈ stage3WhitneyObstacle P A.F := by
    intro k z hz
    have hz' : z ∈ Metric.thickening (ρ'_top k) parabLensBdry4D :=
      Metric.self_subset_thickening (hρ'_pos k) _ hz
    change F.Φ_col k (topTwistDiffeo (F.W k).m z) ∈ stage3WhitneyObstacle P A.F
    rw [F.clean_sheets k (topTwistDiffeo (F.W k).m z) (htw_cl k z hz'),
      swarmW04G_topTwistDiffeo_mem_sheets_iff (F.W k).m (htw_inv k z hz')]
    rcases hz.2.2.2 with hF | hG
    · left; refine ⟨WithLp.toLp 2 ![z 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, hz.1, hz.2.1, hF]
    · right; refine ⟨WithLp.toLp 2 ![0, z 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, hz.1, hz.2.1, hG]
  have hΨ'_core_cpt : ∀ k, IsCompact ((fun p => Ψ' k (swarmW04LensLift p)) '' parabLens2D) := fun k =>
    isCompact_parabLens2D.image_of_continuousOn
      ((hΨ'_sm k).continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn fun p hp =>
        Metric.self_subset_thickening (hrW'_pos k) _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  have hr_avoid_ex : ∀ l : F.D.κ, ∃ r_av : ℝ, 0 < r_av ∧ r_av ≤ min (r_top' l / 2) (ρ'_top l / 2) ∧
      ∀ k : F.D.κ, k ≠ l →
        Disjoint (Φtw l '' Metric.thickening r_av parabLensBdry4D)
          ((fun p => Ψ' k (swarmW04LensLift p)) '' parabLens2D) := by
    intro l
    let r_b : ℝ := min (r_top' l / 2) (ρ'_top l / 2)
    have hr_b_pos : 0 < r_b := lt_min (half_pos (hrtop'_pos l)) (half_pos (hρ'_pos l))
    let B_cl : Set Euc4 := Metric.cthickening (r_b / 2) parabLensBdry4D
    have hB_cpt : IsCompact B_cl := isCompact_parabLensBdry4D.cthickening
    have hB_sub : B_cl ⊆ Metric.thickening r_b parabLensBdry4D :=
      Metric.cthickening_subset_thickening' hr_b_pos (by linarith) _
    have hB_sub_ρ' : B_cl ⊆ Metric.thickening (ρ'_top l) parabLensBdry4D :=
      hB_sub.trans (Metric.thickening_mono ((min_le_right _ _).trans (by linarith [hρ'_pos l])) parabLensBdry4D)
    have hC_l_cpt : IsCompact (Φtw l '' B_cl) :=
      hB_cpt.image_of_continuousOn ((hΦtw_sm l).continuousOn.mono hB_sub_ρ')
    have hNear_fin : {k : F.D.κ | (Ψ' k '' Metric.thickening (r_W' k) parabLens4D ∩
        (Φtw l '' B_cl)).Nonempty}.Finite :=
      hlf'.finite_nonempty_inter_compact hC_l_cpt
    let ForeignU : Set M := ⋃ k ∈ hNear_fin.toFinset.erase l,
      (fun p => Ψ' k (swarmW04LensLift p)) '' parabLens2D
    have hForeign_cpt : IsCompact ForeignU :=
      (Finset.finite_toSet _).isCompact_biUnion fun k _ => hΨ'_core_cpt k
    let V : Set Euc4 := Metric.thickening (ρ'_top l) parabLensBdry4D ∩ Φtw l ⁻¹' ForeignUᶜ
    have hV_open : IsOpen V :=
      (hΦtw_sm l).continuousOn.isOpen_inter_preimage Metric.isOpen_thickening
        hForeign_cpt.isClosed.isOpen_compl
    have hbdry_sub_V : parabLensBdry4D ⊆ V := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (hρ'_pos l) _ hz, ?_⟩
      intro hmem
      obtain ⟨k, hk_in, p, hp, hpEq⟩ := mem_iUnion₂.mp hmem
      have hkl : k ≠ l := Finset.ne_of_mem_erase hk_in
      have hpEq' : Ψ' k (swarmW04LensLift p) = Φtw l z := hpEq
      by_cases hp_int : p ∈ parabLensInt2D
      · exact hΨ'_clean k p hp_int (hpEq'.symm ▸ hΦtw_bdry_obs l z hz)
      · have hp_bdry : p ∈ parabLensBdry2D := by
          refine ⟨hp.1, ?_⟩
          by_contra hnot; push Not at hnot
          have h1lt : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnot.1)
          have h2lt : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnot.2
          have h0lt : |p 0| < 1 := by
            have : p 0 ^ 2 < 1 := by linarith
            rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
          exact hp_int ⟨h0lt, h1lt, h2lt⟩
        have hlift_b : swarmW04LensLift p ∈ parabLensBdry4D := ⟨rfl, rfl, hp_bdry.1, hp_bdry.2⟩
        have hmem_Nk : Ψ' k (swarmW04LensLift p) ∈ F.N k := by
          rw [hΨ'_eq k (swarmW04LensLift p) (Metric.self_subset_thickening (hrtop'_pos k) _ hlift_b),
            (F.W k).eq_topTwist_near_bdry (swarmW04LensLift p) (Metric.self_subset_thickening (F.W k).hrtop_pos _ hlift_b)]
          exact interior_subset (hΦtw_sub_N k ⟨swarmW04LensLift p, Metric.self_subset_thickening (hρ'_pos k) _ hlift_b, rfl⟩)
        have hmem_Nl : Φtw l z ∈ F.N l :=
          interior_subset (hΦtw_sub_N l ⟨z, Metric.self_subset_thickening (hρ'_pos l) _ hz, rfl⟩)
        exact Set.disjoint_left.mp (F.N_pw hkl) hmem_Nk (by rw [hpEq']; exact hmem_Nl)
    obtain ⟨δ_av, hδ_av_pos, hδ_av_sub⟩ :=
      isCompact_parabLensBdry4D.exists_thickening_subset_open hV_open hbdry_sub_V
    let r_av : ℝ := min δ_av (r_b / 2)
    refine ⟨r_av, lt_min hδ_av_pos (half_pos hr_b_pos),
      (min_le_right _ _).trans (by linarith), fun k hkl => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, hpEq⟩
    have hz_B : z ∈ B_cl :=
      Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (min_le_right _ _) _ hz)
    have hk_near : k ∈ hNear_fin.toFinset := by
      rw [hNear_fin.mem_toFinset]
      exact ⟨Φtw l z, ⟨swarmW04LensLift p,
        Metric.self_subset_thickening (hrW'_pos k) _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, hpEq⟩,
        ⟨z, hz_B, rfl⟩⟩
    have hz_V : z ∈ V := hδ_av_sub (Metric.thickening_mono (min_le_left _ _) _ hz)
    exact hz_V.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hkl, hk_near⟩, p, hp, hpEq⟩)
  choose r_avoid hr_av_pos hr_av_le hr_av_disj using hr_avoid_ex
  exact ⟨ρ'_top, r_avoid, hρ'_pos, hρ'_lt4, hΦtw_sm, hΦtw_inj, hΦtw_sub_N,
    hr_av_pos, hr_av_le, hr_av_disj⟩

set_option maxHeartbeats 1200000 in
private theorem swarmW04H2_build_mid_disc_family
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A)
    {r_W' r_top' δ_dp' : F.D.κ → ℝ} {Ψ' : F.D.κ → Euc4 → M}
    (hrW'_pos : ∀ k, 0 < r_W' k)
    (hrtop'_pos : ∀ k, 0 < r_top' k)
    (hrtop'_le_W : ∀ k, r_top' k ≤ r_W' k)
    (hrtop'_orig : ∀ k, r_top' k ≤ (F.W k).r_top)
    (hδ_dp'_pos : ∀ k, 0 < δ_dp' k)
    (hΨ'_sm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ' k) (Metric.thickening (r_W' k) parabLens4D))
    (hΨ'_bij : ∀ k, ∀ z ∈ Metric.thickening (r_W' k) parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ' k z) ∘ Ψ' k) z))
    (hΨ'_eq : ∀ k, ∀ z ∈ Metric.thickening (r_top' k) parabLensBdry4D, Ψ' k z = (F.W k).Ψ_W z)
    (hΨ'_disj_K : ∀ k, Disjoint (Ψ' k '' Metric.thickening (r_W' k) parabLens4D) K)
    (hΨ'_clean : ∀ k, ∀ p ∈ parabLensInt2D, Ψ' k (swarmW04LensLift p) ∉ stage3WhitneyObstacle P A.F)
    (hδ_dp' : ∀ k, ∀ p ∈ Metric.thickening (δ_dp' k) parabLensBdry2D, p ∈ parabLens2D →
      ∀ q ∈ parabLens2D, p ≠ q → Ψ' k (swarmW04LensLift p) ≠ Ψ' k (swarmW04LensLift q))
    (hlf' : LocallyFinite (fun k => Ψ' k '' Metric.thickening (r_W' k) parabLens4D)) :
    Nonempty (SwarmW04H2MidFamilyData F r_W' r_top' δ_dp' Ψ') := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  obtain ⟨ρ'_top, r_avoid, hρ'_pos, _, hΦtw_sm, hΦtw_inj, hΦtw_sub_N,
      hr_av_pos, hr_av_le, hr_av_disj⟩ :=
    swarmW04H2_exists_r_avoid F hrW'_pos hrtop'_pos hΨ'_sm hΨ'_eq hΨ'_clean hlf'
  let Φtw (k : F.D.κ) : Euc4 → M := F.Φ_col k ∘ topTwistDiffeo (F.W k).m
  -- Step 4: Build intermediate discs `D_pre_mid k` and thinned discs `D_mid k` at `r_mid k`
  let r_mid (k : F.D.κ) : ℝ :=
    min (1 / 4) (min (r_avoid k / 2) (min (r_top' k / 2) (min (δ_dp' k / 2) (ρ'_top k / 2))))
  have hr_mid_pos : ∀ k, 0 < r_mid k := fun k =>
    lt_min (by norm_num) (lt_min (half_pos (hr_av_pos k))
      (lt_min (half_pos (hrtop'_pos k)) (lt_min (half_pos (hδ_dp'_pos k)) (half_pos (hρ'_pos k)))))
  have hr_mid4 : ∀ k, r_mid k ≤ 1 / 4 := fun k => min_le_left _ _
  have hr_mid_av : ∀ k, r_mid k ≤ r_avoid k / 2 := fun k => (min_le_right _ _).trans (min_le_left _ _)
  have hr_mid_top : ∀ k, r_mid k ≤ r_top' k / 2 := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_mid_dp : ∀ k, r_mid k ≤ δ_dp' k / 2 := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_mid_ρ' : ∀ k, r_mid k ≤ ρ'_top k / 2 := fun k =>
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hr_mid_W : ∀ k, r_mid k ≤ r_W' k := fun k =>
    (hr_mid_top k).trans ((by linarith [hrtop'_pos k] : r_top' k / 2 ≤ r_top' k).trans (hrtop'_le_W k))
  -- Compact closed collars `cl_thick k ⊆ Φtw k '' Metric.thickening (r_avoid k) parabLensBdry4D ⊆ F.N k`
  let cl_thick (k : F.D.κ) : Set M := Φtw k '' Metric.cthickening (r_mid k) parabLensBdry4D
  have hcl_th_sub_av : ∀ k, cl_thick k ⊆ Φtw k '' Metric.thickening (r_avoid k) parabLensBdry4D := fun k =>
    Set.image_mono (Metric.cthickening_subset_thickening' (hr_av_pos k) (by linarith [hr_mid_av k, hr_av_pos k]) _)
  have hcl_th_sub_N : ∀ k, cl_thick k ⊆ F.N k := fun k =>
    (hcl_th_sub_av k).trans ((Set.image_mono (Metric.thickening_mono ((hr_av_le k).trans ((min_le_right _ _).trans
      (by linarith [hρ'_pos k]))) parabLensBdry4D)).trans ((hΦtw_sub_N k).trans interior_subset))
  have hcl_th_cpt : ∀ k, IsCompact (cl_thick k) := fun k =>
    isCompact_parabLensBdry4D.cthickening.image_of_continuousOn
      ((hΦtw_sm k).continuousOn.mono
        (Metric.cthickening_subset_thickening' (hρ'_pos k) (by linarith [hr_mid_ρ' k, hρ'_pos k]) _))
  have hcl_th_lf : LocallyFinite cl_thick := F.N_lf.subset hcl_th_sub_N
  -- Build `b_mid k` and `D_pre_mid k`
  have hMid_build : ∀ k : F.D.κ, ∃ (b_m : FramedDiskBoundary M K) (D_m : CInfFramedDisc b_m),
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D_m.framing p = Φtw k (close2CollarEmbed (r_mid k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))) ∧
        D_m.framing p = Ψ' k (swarmW04GHandleMap (r_mid k) (handleToEuc4 p)) ∧
        D_m.framing p ∈ cl_thick k) ∧
      (∀ x : ClosedD2, D_m.core x = Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) x.1))) ∧
      Set.range D_m.framing ⊆ Ψ' k '' Metric.thickening (r_W' k) parabLens4D ∧
      SwarmW04EDiscBij D_m ∧
      (∀ l : F.D.κ, l ≠ k → Disjoint (Set.range D_m.framing) (cl_thick l)) ∧
      (∀ p : attachingRegion, b_m.map p ∈ cl_thick k) := by
    intro k
    let colM : Euc4 → M := fun z => Φtw k (close2CollarEmbed (r_mid k) z)
    have hce_th : Set.MapsTo (close2CollarEmbed (r_mid k)) close2CollarDomain
        (Metric.thickening (ρ'_top k) parabLensBdry4D) := fun z hz =>
      Metric.thickening_mono ((hr_mid_ρ' k).trans (by linarith [hρ'_pos k])) _
        (close2CollarEmbed_mem_thickening (hr_mid_pos k) (hr_mid4 k) hz)
    have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ colM close2CollarDomain :=
      (hΦtw_sm k).comp (contDiff_close2CollarEmbed (hr_mid_pos k) (hr_mid4 k)).contMDiff.contMDiffOn hce_th
    have hce_inj : Set.InjOn colM close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
      injective_close2CollarEmbed (hr_mid_pos k) (hr_mid4 k) (hΦtw_inj k (hce_th hz₁) (hce_th hz₂) hEq)
    have hce_eq_Ψ' : ∀ z ∈ close2CollarDomain, colM z = Ψ' k (close2CollarEmbed (r_mid k) z) := fun z hz => by
      have hz_top : close2CollarEmbed (r_mid k) z ∈ Metric.thickening (r_top' k) parabLensBdry4D :=
        Metric.thickening_mono ((hr_mid_top k).trans (by linarith [hrtop'_pos k])) _
          (close2CollarEmbed_mem_thickening (hr_mid_pos k) (hr_mid4 k) hz)
      rw [hΨ'_eq k _ hz_top, (F.W k).eq_topTwist_near_bdry _ (Metric.thickening_mono (hrtop'_orig k) _ hz_top)]; rfl
    have hce_cl : ∀ z ∈ close2CollarDomain, colM z ∈ cl_thick k := fun z hz =>
      ⟨close2CollarEmbed (r_mid k) z,
        Metric.thickening_subset_cthickening _ _ (close2CollarEmbed_mem_thickening (hr_mid_pos k) (hr_mid4 k) hz), rfl⟩
    have hAtt_dom : ∀ p : attachingRegion,
        handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
      · change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
      · change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
      · linarith [norm_le_one_of_closedD2 p.1.2]
    let b_m : FramedDiskBoundary M K := {
      map := fun p => colM (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion =>
            colM (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
          change Continuous (fun p : attachingRegion =>
            colM (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1.1 : Euc 2), (p.1.2 : Euc 2))))
          exact hce_sm.continuousOn.comp_continuous
            (continuous_euc2ProdToEuc4.comp
              (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)).prodMk
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))) hAtt_dom
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        have h2 := isEmbedding_handleToEuc4.injective (hce_inj (hAtt_dom p₁) (hAtt_dom p₂) hEq)
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
            (congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2)
        · exact (Prod.mk.inj h2).2
      disjoint_obstacle :=
        ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
          (by rintro _ ⟨p, rfl⟩; exact hcl_th_sub_N k (hce_cl _ (hAtt_dom p)))
    }
    let ext_m : Euc4 → M := Ψ' k ∘ swarmW04GHandleMap (r_mid k)
    have hmem_W : ∀ z : Euc4, swarmW04GHandleMap (r_mid k) z ∈ Metric.thickening (r_W' k) parabLens4D :=
      fun z => Metric.thickening_mono (hr_mid_W k) _ (swarmW04G_handleMap_mem_thickening (hr_mid_pos k) (hr_mid4 k) z)
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_m := fun z =>
      ((hΨ'_sm k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
        (swarmW04G_contDiff_handleMap (hr_mid_pos k) (hr_mid4 k)).contMDiff.contMDiffAt
    have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ext_m z) ∘ ext_m) z) := fun z hz => by
      obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij (hr_mid_pos k) (hr_mid4 k) hz
      exact swarmW04D_bij_comp
        ((hΨ'_sm k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
        (hΨ'_bij k _ (hmem_W z)) hd hb
    have hrange_m : Set.range (fun p : StandardHandle => ext_m (handleToEuc4 p)) ⊆
        Ψ' k '' Metric.thickening (r_W' k) parabLens4D := by
      rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W _, rfl⟩
    let D_pre : CInfFramedDisc b_m := {
      framing := ⟨fun p => ext_m (handleToEuc4 p),
        hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change Ψ' k (swarmW04GHandleMap (r_mid k) (handleToEuc4 p.1)) = b_m.map p
        rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p.1)]
        unfold swarmW04GHandleMapLin
        rw [euc4ToEuc2Prod_handleToEuc4]
        exact (hce_eq_Ψ' _ (hAtt_dom p)).symm
      disjoint_K := (hΨ'_disj_K k).mono_left hrange_m
      locally_injective := fun p => by
        obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
          swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
          swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
        exact ⟨handleToEuc4 ⁻¹' V,
          isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
          fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
      extMap := ext_m
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl
    }
    have hD_pre_core : ∀ x : ClosedD2, D_pre.core x = Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) x.1)) :=
      fun x => by
        change Ψ' k (swarmW04GHandleMap (r_mid k) (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
        rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]
    have hD_pre_band : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        D_pre.framing p = colM (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) ∧
        D_pre.framing p = Ψ' k (swarmW04GHandleMap (r_mid k) (handleToEuc4 p)) ∧
        D_pre.framing p ∈ cl_thick k := by
      intro p hp
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 p.1]
        · linarith [norm_le_one_of_closedD2 p.2]
      have h1 : D_pre.framing p = colM (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) := by
        change Ψ' k (swarmW04GHandleMap (r_mid k) (handleToEuc4 p)) = _
        rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
        unfold swarmW04GHandleMapLin
        rw [euc4ToEuc2Prod_handleToEuc4]
        exact (hce_eq_Ψ' _ hdom).symm
      exact ⟨h1, rfl, h1 ▸ hce_cl _ hdom⟩
    -- Thin `D_pre` away from `Z_mid k := ⋃ l ≠ k, cl_thick l`, fixing `{7/16 ≤ ‖p.1‖}` verbatim!
    let Z_mid : Set M := ⋃ l ∈ {l : F.D.κ | l ≠ k}, cl_thick l
    have hZ_mid_closed : IsClosed Z_mid := by
      have hEq : Z_mid = ⋃ l : {l : F.D.κ // l ≠ k}, cl_thick l.1 := by
        ext v; simp [Z_mid]
      rw [hEq]
      exact (hcl_th_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l => (hcl_th_cpt l.1).isClosed
    have hcore_av : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 7 / 16 → D_pre.core x ∉ Z_mid := by
      intro x _ hmem
      obtain ⟨l, hlk, hl_mem⟩ := mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp (hr_av_disj l k (Ne.symm hlk)) (hcl_th_sub_av l hl_mem)
        ⟨swarmW04GCoreParam (r_mid k) x.1,
          parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (hr_mid_pos k) (hr_mid4 k) (norm_le_one_of_closedD2 x)),
          (hD_pre_core x).symm⟩
    have hband_av : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → D_pre.framing p ∉ Z_mid := by
      intro p hp hmem
      obtain ⟨l, hlk, hl_mem⟩ := mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp (F.N_pw (Ne.symm hlk)) (hcl_th_sub_N k (hD_pre_band p hp).2.2)
        (hcl_th_sub_N l hl_mem)
    obtain ⟨D_m, hDm_core, hDm_band, hDm_rng, hDm_bij, hDm_disj⟩ :=
      swarmW04H2_thin_disc_interior D_pre (fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p))
        (R := 7 / 16) (by norm_num) (by norm_num) hZ_mid_closed hcore_av hband_av
    refine ⟨b_m, D_m,
      fun p hp => by rw [hDm_band p hp]; exact hD_pre_band p hp,
      fun x => by rw [hDm_core]; exact hD_pre_core x,
      hDm_rng.trans hrange_m, hDm_bij,
      fun l hlk => hDm_disj.mono_right (fun v hv => mem_iUnion₂.mpr ⟨l, hlk, hv⟩),
      fun p => hce_cl _ (hAtt_dom p)⟩
  choose b_mid D_mid hDmid_band hDmid_core hDmid_rng hDmid_bij hDmid_disj hbmid_cl using hMid_build
  -- Step 5: `ε_self k > 0` separating `(D_mid k).core '' {‖x‖ ≤ 7/16}` from `Ψ' k '' (parabLens2D \ coreParam '' OpenD2)`
  have hε_self_ex : ∀ k : F.D.κ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ClosedD2) (y : M), ‖(x : Euc 2)‖ ≤ 7 / 16 → dist y ((D_mid k).core x) < ε →
        y ∉ (fun p => Ψ' k (swarmW04LensLift p)) '' (parabLens2D \ swarmW04GCoreParam (r_mid k) '' OpenD2) := by
    intro k
    let U_cp : Set (Euc 2) := swarmW04GCoreParam (r_mid k) '' OpenD2
    have hU_cp_open : IsOpen U_cp := swarmW04H2_isOpen_coreParam_image (hr_mid_pos k) (hr_mid4 k)
    let K_out : Set (Euc 2) := parabLens2D \ U_cp
    have hK_out_cpt : IsCompact K_out := isCompact_parabLens2D.diff hU_cp_open
    have hB_cpt : IsCompact ((fun p => Ψ' k (swarmW04LensLift p)) '' K_out) :=
      hK_out_cpt.image_of_continuousOn
        ((hΨ'_sm k).continuousOn.comp swarmW04_contDiff_lensLift.continuous.continuousOn fun p hp =>
          Metric.self_subset_thickening (hrW'_pos k) _ ⟨rfl, rfl, hp.1.1, hp.1.2.1, hp.1.2.2⟩)
    let A_set : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ 7 / 16}
    have hA_cpt : IsCompact ((D_mid k).core '' A_set) :=
      ((isClosed_le (continuous_subtype_val.norm) continuous_const).isCompact).image (D_mid k).core.continuous
    have hAB_disj : Disjoint ((D_mid k).core '' A_set) ((fun p => Ψ' k (swarmW04LensLift p)) '' K_out) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, hEq⟩
      rw [hDmid_core k x] at hEq
      have hpx_ne : p ≠ swarmW04GCoreParam (r_mid k) x.1 := fun h =>
        hp.2 ⟨x.1, mem_ball_zero_iff.mpr (lt_of_le_of_lt hx (by norm_num)), h.symm⟩
      have hp_th : p ∈ Metric.thickening (δ_dp' k) parabLensBdry2D := by
        by_cases hp_int : p ∈ parabLensInt2D
        · by_contra hnot
          exact hp.2 (swarmW04H2_coreParam_surj_away_from_bdry (hr_mid_pos k) (hr_mid4 k) hp_int
            (fun h => hnot (Metric.thickening_mono ((hr_mid_dp k).trans (by linarith [hδ_dp'_pos k])) _ h)))
        · have hp_bdry : p ∈ parabLensBdry2D := by
            refine ⟨hp.1.1, ?_⟩
            by_contra hnot; push Not at hnot
            have h1lt : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.1.2.1 (Ne.symm hnot.1)
            have h2lt : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.1.2.2 hnot.2
            have h0lt : |p 0| < 1 := by
              have : p 0 ^ 2 < 1 := by linarith
              rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
            exact hp_int ⟨h0lt, h1lt, h2lt⟩
          exact Metric.self_subset_thickening (hδ_dp'_pos k) _ hp_bdry
      exact hδ_dp' k p hp_th hp.1 _
        (parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (hr_mid_pos k) (hr_mid4 k) (norm_le_one_of_closedD2 x)))
        hpx_ne hEq
    obtain ⟨ε, hε_pos, hε_sub⟩ :=
      hA_cpt.exists_thickening_subset_open hB_cpt.isClosed.isOpen_compl hAB_disj.subset_compl_right
    refine ⟨ε, hε_pos, fun x y hx hdist => ?_⟩
    exact hε_sub (Metric.mem_thickening_iff.mpr ⟨(D_mid k).core x, ⟨x, hx, rfl⟩, hdist⟩)
  choose ε_self hε_self_pos hε_self_avoid using hε_self_ex
  exact ⟨{
    ρ'_top := ρ'_top
    r_mid := r_mid
    b_mid := b_mid
    D_mid := D_mid
    ε_self := ε_self
    hρ'_pos := hρ'_pos
    hΦtw_inj := hΦtw_inj
    hr_mid_pos := hr_mid_pos
    hr_mid4 := hr_mid4
    hr_mid_top := hr_mid_top
    hr_mid_dp := hr_mid_dp
    hr_mid_ρ' := hr_mid_ρ'
    hcl_th_sub_N := hcl_th_sub_N
    hDmid_band := fun k p hp => ⟨(hDmid_band k p hp).2.1, (hDmid_band k p hp).2.2⟩
    hDmid_core := hDmid_core
    hDmid_rng := hDmid_rng
    hDmid_bij := hDmid_bij
    hDmid_disj := hDmid_disj
    hbmid_cl := hbmid_cl
    hε_self_pos := hε_self_pos
    hε_self_avoid := hε_self_avoid
  }⟩

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL Global Clean `CrossGeneric_v4` Whitney Lens Family**:
Produces `SwarmW04H2CleanCrossFamily A` unconditionally for every piece-scale Casson datum `A`! -/
theorem swarmW04H2_exists_cleanCrossFamily
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW04H2CleanCrossFamily A) := by
  classical
  obtain ⟨F⟩ := swarmW04G_exists_wholeFamily A
  -- Step 1: Per-pair clean tubed lens maps `Ψ' k`
  choose r_W' r_top' δ_dp' Ψ' hrW'_pos hrW'_le hrtop'_pos hrtop'_le hδ_dp'_pos _
      hΨ'_sm hΨ'_bij hΨ'_eq hΨ'_disj_K hΨ'_clean hΨ'_small hδ_dp' using
    fun k => swarmW04H2_exists_perPair_cleanLens F k
  have hrtop'_le_W : ∀ k, r_top' k ≤ r_W' k := fun k => (hrtop'_le k).trans (min_le_left _ _)
  have hrtop'_orig : ∀ k, r_top' k ≤ (F.W k).r_top := fun k => (hrtop'_le k).trans (min_le_right _ _)
  -- Step 2: Global local finiteness of `Ψ' k '' Metric.thickening (r_W' k) parabLens4D`
  let p_anch : Euc4 := swarmW04LensLift (WithLp.toLp 2 ![0, 1])
  have hp_anch_bdry : p_anch ∈ parabLensBdry4D := by
    refine ⟨rfl, rfl, by simp [p_anch, swarmW04LensLift], Or.inr ?_⟩
    simp [p_anch, swarmW04LensLift]
  have hp_anch_lens : p_anch ∈ parabLens4D := by
    refine ⟨rfl, rfl, by simp [p_anch, swarmW04LensLift], ?_, ?_⟩ <;>
      simp [p_anch, swarmW04LensLift]
  have hlf' : LocallyFinite (fun k => Ψ' k '' Metric.thickening (r_W' k) parabLens4D) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := fun k => (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) F.W_lf
      (fun k => ?_) (stage4PieceRadius_A3 η_fill) hΨ'_small
    refine ⟨Ψ' k p_anch, ?_, ⟨p_anch, Metric.self_subset_thickening (hrW'_pos k) _ hp_anch_lens, rfl⟩⟩
    rw [hΨ'_eq k p_anch (Metric.self_subset_thickening (hrtop'_pos k) _ hp_anch_bdry)]
    exact ⟨p_anch, Metric.self_subset_thickening (F.W k).hrW_pos _ hp_anch_lens, rfl⟩
  -- Step 3-5: Intermediate disc family `D_mid`
  obtain ⟨Mid⟩ := swarmW04H2_build_mid_disc_family F hrW'_pos hrtop'_pos hrtop'_le_W hrtop'_orig
    hδ_dp'_pos hΨ'_sm hΨ'_bij hΨ'_eq hΨ'_disj_K hΨ'_clean hδ_dp' hlf'
  let Φtw (k : F.D.κ) : Euc4 → M := F.Φ_col k ∘ topTwistDiffeo (F.W k).m
  let ρ'_top := Mid.ρ'_top
  let r_mid := Mid.r_mid
  let cl_thick (k : F.D.κ) : Set M := Φtw k '' Metric.cthickening (r_mid k) parabLensBdry4D
  let D_mid := Mid.D_mid
  let ε_self := Mid.ε_self
  have hρ'_pos := Mid.hρ'_pos
  have hΦtw_inj := Mid.hΦtw_inj
  have hr_mid_pos := Mid.hr_mid_pos
  have hr_mid4 := Mid.hr_mid4
  have hr_mid_top := Mid.hr_mid_top
  have hr_mid_dp := Mid.hr_mid_dp
  have hr_mid_ρ' := Mid.hr_mid_ρ'
  have hcl_th_sub_N := Mid.hcl_th_sub_N
  have hDmid_band := Mid.hDmid_band
  have hDmid_core := Mid.hDmid_core
  have hDmid_rng := Mid.hDmid_rng
  have hDmid_bij := Mid.hDmid_bij
  have hDmid_disj := Mid.hDmid_disj
  have hbmid_cl := Mid.hbmid_cl
  have hε_self_pos := Mid.hε_self_pos
  have hε_self_avoid := Mid.hε_self_avoid
  -- Step 6: Call `09B1:2389` (`swarmW09B_exists_crossGeneric_v4_discFamily`) at `R = fun _ => 7/16`!
  have hDmid_self_central : ∀ k (x y : ClosedD2), x ≠ y → (D_mid k).core x = (D_mid k).core y →
      ‖(x : Euc 2)‖ < 7 / 16 ∧ ‖(y : Euc 2)‖ < 7 / 16 := by
    intro k x y hne hEq
    rw [hDmid_core k x, hDmid_core k y] at hEq
    have hne' : swarmW04GCoreParam (r_mid k) x.1 ≠ swarmW04GCoreParam (r_mid k) y.1 :=
      fun h => hne (Subtype.ext (swarmW04G_injective_coreParam (hr_mid_pos k) (hr_mid4 k) h))
    have hx_l := parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr_mid_pos k) (hr_mid4 k) (norm_le_one_of_closedD2 x))
    have hy_l := parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr_mid_pos k) (hr_mid4 k) (norm_le_one_of_closedD2 y))
    have hband_th : ∀ z : ClosedD2, (7 / 16 : ℝ) ≤ ‖(z : Euc 2)‖ →
        swarmW04GCoreParam (r_mid k) z.1 ∈ Metric.thickening (δ_dp' k) parabLensBdry2D := fun z hz => by
      have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • (z : Euc 2)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening (hr_mid_pos k) (hr_mid4 k) (norm_close2RadU_quarter_ge h12)
      exact Metric.thickening_mono ((by linarith [hr_mid_dp k, hδ_dp'_pos k] : r_mid k / 2 ≤ δ_dp' k)) parabLensBdry2D
        (Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩)
    constructor
    · by_contra hge; push Not at hge; exact hδ_dp' k _ (hband_th x hge) hx_l _ hy_l hne' hEq
    · by_contra hge; push Not at hge; exact hδ_dp' k _ (hband_th y hge) hy_l _ hx_l hne'.symm hEq.symm
  have hObs_closed : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  obtain ⟨D₃, hD₃_rng, _, _, hD₃_col, hD₃_dist, hD₃_bij, hD₃_central, hD₃_cl, _,
      hD₃_tr, hD₃_fin_dp, hD₃_no_tr, _, _⟩ :=
    swarmW09B_exists_crossGeneric_v4_discFamily P.orient (ιS := Empty) (K_S := K)
      D_mid (fun _ => 7 / 16) (fun _ => by norm_num) (fun _ => by norm_num)
      hDmid_bij (hlf'.subset hDmid_rng)
      (fun k l hkl => (hDmid_disj k l hkl.symm).mono_right (by rintro _ ⟨p, rfl⟩; exact hbmid_cl l p))
      (fun k l hkl => (hDmid_disj l k hkl).symm.mono_left
        (by rintro _ ⟨x, hx, rfl⟩; exact (hDmid_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx).2))
      hDmid_self_central
      (fun _ => stage3WhitneyObstacle P A.F) (fun _ => hObs_closed)
      (fun k x _ => by
        rw [hDmid_core k x]
        exact hΨ'_clean k _ (swarmW04G_coreParam_mem_intLens (hr_mid_pos k) (hr_mid4 k) (norm_le_one_of_closedD2 x)))
      (fun _ => ∅) (fun _ => Set.finite_empty) (fun _ _ h => h.elim)
      Empty.elim (fun _ => ⟨Set.univ, isOpen_univ.mem_nhds trivial, Set.toFinite _⟩)
      (fun _ i => i.elim) (fun _ i => i.elim)
      ε_self hε_self_pos
  -- Step 7: Splice `D₃ k` into `Ψ' k` via `swarmW04H2_splice_disc_into_lens` (`R_mod = 7 / 16`)!
  have hSplice3 : ∀ k : F.D.κ, ∃ (r_W'' r_top'' : ℝ) (Ψ'' : Euc4 → M),
      0 < r_W'' ∧ r_W'' ≤ r_W' k ∧
      0 < r_top'' ∧ r_top'' ≤ min r_W'' (r_mid k) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ'' (Metric.thickening r_W'' parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_W'' parabLens4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ'' z) ∘ Ψ'') z)) ∧
      (∀ z ∈ Metric.thickening r_top'' parabLensBdry4D, Ψ'' z = Ψ' k z) ∧
      (∀ u : Euc 2, ∀ hu : u ∈ OpenD2,
        Ψ'' (swarmW04LensLift (swarmW04GCoreParam (r_mid k) u)) =
          (D₃ k).core ⟨u, Metric.ball_subset_closedBall hu⟩) ∧
      (∀ p ∈ parabLensInt2D, p ∉ swarmW04GCoreParam (r_mid k) '' OpenD2 →
        Ψ'' (swarmW04LensLift p) = Ψ' k (swarmW04LensLift p)) ∧
      Ψ'' '' Metric.thickening r_W'' parabLens4D ⊆ Ψ' k '' Metric.thickening (r_W' k) parabLens4D := by
    intro k
    obtain ⟨r_W'', r_top'', Ψ'', hrW''0, hrW''le, hrtop''0, hrtop''le,
        hsm, hbij, heq, hcin, hcout, hrng⟩ :=
      swarmW04H2_splice_disc_into_lens (hrW'_pos k) (hr_mid_pos k) (hr_mid4 k)
        (R_mod := 7 / 16) (by norm_num) (by norm_num)
        (Ψ' k) (hΨ'_sm k) (hΨ'_bij k) (D₃ k) (hD₃_bij k)
        (fun p hp => (hD₃_col k p hp).trans (hDmid_band k p hp).1)
    exact ⟨r_W'', r_top'', Ψ'', hrW''0, hrW''le, hrtop''0, hrtop''le, hsm, hbij, heq, hcin, hcout,
      hrng.trans (Set.union_subset Set.Subset.rfl ((hD₃_rng k).trans (hDmid_rng k)))⟩
  choose r_W'' r_top'' Ψ'' hrW''_pos hrW''_le hrtop''_pos hrtop''_le
      hΨ''_sm hΨ''_bij hΨ''_eq' hΨ''_in hΨ''_out hΨ''_rng using hSplice3
  -- Crucial dichotomy: EVERY coincidence of `(Ψ'' k, Ψ'' l)` on `parabLensInt2D` MUST lie inside `coreParam '' OpenD2`!
  have hNo_outer_coinc : ∀ k l, ∀ p ∈ parabLensInt2D, ∀ q ∈ parabLensInt2D,
      (k, p) ≠ (l, q) → Ψ'' k (swarmW04LensLift p) = Ψ'' l (swarmW04LensLift q) →
      p ∈ swarmW04GCoreParam (r_mid k) '' OpenD2 := by
    intro k l p hp q hq hne hEq
    by_contra hp_not
    have hp_th : p ∈ Metric.thickening (r_mid k) parabLensBdry2D := by
      by_contra hnot; exact hp_not (swarmW04H2_coreParam_surj_away_from_bdry (hr_mid_pos k) (hr_mid4 k) hp hnot)
    have hp4_th : swarmW04LensLift p ∈ Metric.thickening (r_mid k) parabLensBdry4D :=
      (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr hp_th
    have hp_val : Ψ'' k (swarmW04LensLift p) = Φtw k (swarmW04LensLift p) := by
      rw [hΨ''_out k p hp hp_not,
        hΨ'_eq k (swarmW04LensLift p) (Metric.thickening_mono ((hr_mid_top k).trans (by linarith [hrtop'_pos k])) parabLensBdry4D hp4_th),
        (F.W k).eq_topTwist_near_bdry (swarmW04LensLift p) (Metric.thickening_mono
          (((hr_mid_top k).trans (by linarith [hrtop'_pos k])).trans (hrtop'_orig k)) parabLensBdry4D hp4_th)]
      rfl
    have hp_cl : Ψ'' k (swarmW04LensLift p) ∈ cl_thick k := by
      rw [hp_val]
      exact ⟨swarmW04LensLift p, Metric.thickening_subset_cthickening _ _ hp4_th, rfl⟩
    by_cases hkl : k = l
    · subst hkl
      by_cases hq_in : q ∈ swarmW04GCoreParam (r_mid k) '' OpenD2
      · obtain ⟨v, hv, rfl⟩ := hq_in
        rw [hΨ''_in k v hv] at hEq
        let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
        by_cases hv7 : (7 / 16 : ℝ) ≤ ‖v‖
        · have hv_eq : (D₃ k).core vcl = Ψ' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) v)) := by
            have hcol := hD₃_col k (vcl, ⟨0, mem_closedBall_self zero_le_one⟩) hv7
            exact hcol.trans (hDmid_core k vcl)
          have hq_th : swarmW04GCoreParam (r_mid k) v ∈ Metric.thickening (r_mid k) parabLensBdry2D := by
            have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
            obtain ⟨q0, hq0, hd0⟩ := close2Psi2_mem_thickening (hr_mid_pos k) (hr_mid4 k) (norm_close2RadU_quarter_ge h12)
            exact Metric.thickening_mono (by linarith [hr_mid_pos k]) parabLensBdry2D (Metric.mem_thickening_iff.mpr ⟨q0, hq0, hd0⟩)
          have hq4_th : swarmW04LensLift (swarmW04GCoreParam (r_mid k) v) ∈ Metric.thickening (r_mid k) parabLensBdry4D :=
            (swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hq_th
          have hq_val : (D₃ k).core vcl = Φtw k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) v)) := by
            rw [hv_eq, hΨ'_eq k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) v)) (Metric.thickening_mono ((hr_mid_top k).trans (by linarith [hrtop'_pos k])) parabLensBdry4D hq4_th),
              (F.W k).eq_topTwist_near_bdry (swarmW04LensLift (swarmW04GCoreParam (r_mid k) v)) (Metric.thickening_mono
                (((hr_mid_top k).trans (by linarith [hrtop'_pos k])).trans (hrtop'_orig k)) parabLensBdry4D hq4_th)]
            rfl
          rw [hp_val, hq_val] at hEq
          have hlift := hΦtw_inj k
            (Metric.thickening_mono ((hr_mid_ρ' k).trans (by linarith [hρ'_pos k])) parabLensBdry4D hp4_th)
            (Metric.thickening_mono ((hr_mid_ρ' k).trans (by linarith [hρ'_pos k])) parabLensBdry4D hq4_th) hEq
          have hpq : p = swarmW04GCoreParam (r_mid k) v := by
            ext i; fin_cases i
            · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 1) hlift
            · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 2) hlift
          exact hp_not ⟨v, hv, hpq.symm⟩
        · push Not at hv7
          have hnot_out := hε_self_avoid k vcl ((D₃ k).core vcl) hv7.le (hD₃_dist k vcl)
          exact hnot_out ⟨p, ⟨parabLensInt2D_subset_parabLens2D hp, hp_not⟩,
            (hΨ''_out k p hp hp_not).symm.trans hEq⟩
      · have hq_th : q ∈ Metric.thickening (r_mid k) parabLensBdry2D := by
          by_contra hnot; exact hq_in (swarmW04H2_coreParam_surj_away_from_bdry (hr_mid_pos k) (hr_mid4 k) hq hnot)
        have hq4_th : swarmW04LensLift q ∈ Metric.thickening (r_mid k) parabLensBdry4D :=
          (swarmW04H2_lensLift_mem_thickening_bdry_iff q).mpr hq_th
        have hq_val : Ψ'' k (swarmW04LensLift q) = Φtw k (swarmW04LensLift q) := by
          rw [hΨ''_out k q hq hq_in,
            hΨ'_eq k (swarmW04LensLift q) (Metric.thickening_mono ((hr_mid_top k).trans (by linarith [hrtop'_pos k])) parabLensBdry4D hq4_th),
            (F.W k).eq_topTwist_near_bdry (swarmW04LensLift q) (Metric.thickening_mono
              (((hr_mid_top k).trans (by linarith [hrtop'_pos k])).trans (hrtop'_orig k)) parabLensBdry4D hq4_th)]
          rfl
        rw [hp_val, hq_val] at hEq
        have hlift := hΦtw_inj k
          (Metric.thickening_mono ((hr_mid_ρ' k).trans (by linarith [hρ'_pos k])) parabLensBdry4D hp4_th)
          (Metric.thickening_mono ((hr_mid_ρ' k).trans (by linarith [hρ'_pos k])) parabLensBdry4D hq4_th) hEq
        have hpq : p = q := by
          ext i; fin_cases i
          · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 1) hlift
          · simpa [swarmW04LensLift] using congrArg (fun x : Euc4 => x 2) hlift
        exact hne (by rw [hpq])
    · by_cases hq_in : q ∈ swarmW04GCoreParam (r_mid l) '' OpenD2
      · obtain ⟨v, hv, rfl⟩ := hq_in
        rw [hΨ''_in l v hv] at hEq
        exact Set.disjoint_left.mp (hDmid_disj l k hkl)
          (hD₃_rng l ((D₃ l).range_core_subset ⟨⟨v, Metric.ball_subset_closedBall hv⟩, rfl⟩)) (by rw [← hEq]; exact hp_cl)
      · have hq_th : q ∈ Metric.thickening (r_mid l) parabLensBdry2D := by
          by_contra hnot; exact hq_in (swarmW04H2_coreParam_surj_away_from_bdry (hr_mid_pos l) (hr_mid4 l) hq hnot)
        have hq4_th : swarmW04LensLift q ∈ Metric.thickening (r_mid l) parabLensBdry4D :=
          (swarmW04H2_lensLift_mem_thickening_bdry_iff q).mpr hq_th
        have hq_val : Ψ'' l (swarmW04LensLift q) = Φtw l (swarmW04LensLift q) := by
          rw [hΨ''_out l q hq hq_in,
            hΨ'_eq l (swarmW04LensLift q) (Metric.thickening_mono ((hr_mid_top l).trans (by linarith [hrtop'_pos l])) parabLensBdry4D hq4_th),
            (F.W l).eq_topTwist_near_bdry (swarmW04LensLift q) (Metric.thickening_mono
              (((hr_mid_top l).trans (by linarith [hrtop'_pos l])).trans (hrtop'_orig l)) parabLensBdry4D hq4_th)]
          rfl
        have hq_cl : Ψ'' l (swarmW04LensLift q) ∈ cl_thick l := by
          rw [hq_val]
          exact ⟨swarmW04LensLift q, Metric.thickening_subset_cthickening _ _ hq4_th, rfl⟩
        exact Set.disjoint_left.mp (F.N_pw hkl) (hcl_th_sub_N k hp_cl) (hcl_th_sub_N l (by rw [hEq]; exact hq_cl))
  -- Assemble `SwarmW04H2CleanCrossFamily A`!
  refine ⟨{
    F := F
    r_W := r_W''
    r_top := r_top''
    Ψ := Ψ''
    hrW_pos := hrW''_pos
    hrtop_pos := hrtop''_pos
    hrtop_le := fun k => (hrtop''_le k).trans (min_le_left _ _)
    hrW_le := fun k => (hrW''_le k).trans (hrW'_le k)
    hrtop_le_orig := fun k =>
      ((hrtop''_le k).trans (min_le_right _ _)).trans
        ((hr_mid_top k).trans ((by linarith [hrtop'_pos k] : r_top' k / 2 ≤ r_top' k).trans (hrtop'_orig k)))
    contMDiffOn_Ψ := hΨ''_sm
    bij_fderiv_Ψ := hΨ''_bij
    eq_orig_near_bdry := fun k z hz => by
      rw [hΨ''_eq' k z hz]
      exact hΨ'_eq k z (Metric.thickening_mono
        (((hrtop''_le k).trans (min_le_right _ _)).trans
          ((hr_mid_top k).trans (by linarith [hrtop'_pos k]))) parabLensBdry4D hz)
    disj_K := fun k => (hΨ'_disj_K k).mono_left (hΨ''_rng k)
    clean_int := fun k p hp => by
      by_cases hin : p ∈ swarmW04GCoreParam (r_mid k) '' OpenD2
      · obtain ⟨u, hu, rfl⟩ := hin
        rw [hΨ''_in k u hu]
        by_cases hu7 : ‖u‖ < 7 / 16
        · exact hD₃_cl k ⟨u, Metric.ball_subset_closedBall hu⟩ hu7
        · push Not at hu7
          have hEq := hD₃_col k (⟨u, Metric.ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) hu7
          change (D₃ k).core ⟨u, _⟩ = (D_mid k).core ⟨u, _⟩ at hEq
          rw [hEq, hDmid_core k]; exact hΨ'_clean k _ hp
      · rw [hΨ''_out k p hp hin]; exact hΨ'_clean k p hp
    small := fun k => (hΨ'_small k).mono (hΨ''_rng k)
    lf := hlf'.subset hΨ''_rng
    cross_transverse := fun k l p hp q hq hne hEq => by
      obtain ⟨u, hu, rfl⟩ := hNo_outer_coinc k l p hp q hq hne hEq
      obtain ⟨v, hv, rfl⟩ := hNo_outer_coinc l k q hq _ hp hne.symm hEq.symm
      let ucl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
      let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
      have huv_ne : (k, ucl) ≠ (l, vcl) := fun h => hne (by
        obtain ⟨rfl, huv⟩ := Prod.mk.inj h
        have : u = v := congrArg Subtype.val huv
        rw [this])
      have hEq' : Ψ'' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) u)) =
          Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) v)) := hEq
      have hD₃_eq : (D₃ k).core ucl = (D₃ l).core vcl := by
        rwa [hΨ''_in k u hu, hΨ''_in l v hv] at hEq'
      have htr_D₃ : IsManifoldTransverseAt 4 (discCoreMap4D (D₃ k)) (discCoreMap4D (D₃ l)) u v :=
        hD₃_tr k l ucl vcl huv_ne
      have hD₃_disc_eq : discCoreMap4D (D₃ k) u = discCoreMap4D (D₃ l) v := by
        rw [discCoreMap4D_eq_core (D₃ k) ucl, discCoreMap4D_eq_core (D₃ l) vcl]; exact hD₃_eq
      have hsign_D₃ : manifoldTransverseSign4D P.orient (discCoreMap4D (D₃ k)) (discCoreMap4D (D₃ l)) u v ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hD₃_disc_eq).mpr htr_D₃
      have hgerm_k : discCoreMap4D (D₃ k) =ᶠ[𝓝 u]
          (fun w => Ψ'' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) w))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
        rw [discCoreMap4D_eq_core (D₃ k) ⟨w, Metric.ball_subset_closedBall hw⟩, hΨ''_in k w hw]
      have hgerm_l : discCoreMap4D (D₃ l) =ᶠ[𝓝 v]
          (fun w => Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) w))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
        rw [discCoreMap4D_eq_core (D₃ l) ⟨w, Metric.ball_subset_closedBall hw⟩, hΨ''_in l w hw]
      have hsign_1 : manifoldTransverseSign4D P.orient
          (fun w => Ψ'' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) w)))
          (fun w => Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) w))) u v ≠ 0 := by
        rw [← swarmW04E_sign_congr_nhds P.orient hgerm_k]
        have hEq_kl : discCoreMap4D (D₃ k) u = Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) v)) := by
          rw [hΨ''_in l v hv, discCoreMap4D_eq_core (D₃ k) ucl]; exact hD₃_eq
        rw [← manifoldTransverseSign4D_swap P.orient hEq_kl,
          ← swarmW04E_sign_congr_nhds P.orient hgerm_l,
          manifoldTransverseSign4D_swap P.orient hD₃_disc_eq]
        exact hsign_D₃
      have hdiff_k : DifferentiableAt ℝ (chartAt Euc4 (Ψ'' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) u))) ∘
          (fun w => Ψ'' k (swarmW04LensLift w))) (swarmW04GCoreParam (r_mid k) u) := by
        have hlens : swarmW04LensLift (swarmW04GCoreParam (r_mid k) u) ∈ Metric.thickening (r_W'' k) parabLens4D :=
          Metric.self_subset_thickening (hrW''_pos k) _ ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩
        have hsm_k : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w => Ψ'' k (swarmW04LensLift w))
            (swarmW04GCoreParam (r_mid k) u) :=
          ((hΨ''_sm k).contMDiffAt (Metric.isOpen_thickening.mem_nhds hlens)).comp _
            swarmW04_contDiff_lensLift.contMDiff.contMDiffAt
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Ψ'' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) u))))
            (Ψ'' k (swarmW04LensLift (swarmW04GCoreParam (r_mid k) u))) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (swarmW04GCoreParam (r_mid k) u) hsm_k)).differentiableAt (by simp)
      have hdiff_l : DifferentiableAt ℝ (chartAt Euc4 (Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) v))) ∘
          (fun w => Ψ'' l (swarmW04LensLift w))) (swarmW04GCoreParam (r_mid l) v) := by
        have hlens : swarmW04LensLift (swarmW04GCoreParam (r_mid l) v) ∈ Metric.thickening (r_W'' l) parabLens4D :=
          Metric.self_subset_thickening (hrW''_pos l) _ ⟨rfl, rfl, hq.1.le, hq.2.1.le, hq.2.2.le⟩
        have hsm_l : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w => Ψ'' l (swarmW04LensLift w))
            (swarmW04GCoreParam (r_mid l) v) :=
          ((hΨ''_sm l).contMDiffAt (Metric.isOpen_thickening.mem_nhds hlens)).comp _
            swarmW04_contDiff_lensLift.contMDiff.contMDiffAt
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) v))))
            (Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) v))) :=
          (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (swarmW04GCoreParam (r_mid l) v) hsm_l)).differentiableAt (by simp)
      obtain ⟨hdk, hbk⟩ := swarmW04G_bijective_fderiv_coreParam (hr_mid_pos k) (hr_mid4 k) u
      obtain ⟨hdl, hbl⟩ := swarmW04G_bijective_fderiv_coreParam (hr_mid_pos l) (hr_mid4 l) v
      have hsign_2 : manifoldTransverseSign4D P.orient
          (fun w => Ψ'' k (swarmW04LensLift w))
          (fun w => Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) w)))
          (swarmW04GCoreParam (r_mid k) u) v ≠ 0 := by
        have hcomp := manifoldTransverseSign4D_comp_diffeo_left P.orient
          (α := fun w => Ψ'' k (swarmW04LensLift w))
          (β := fun w => Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) w)))
          (h := swarmW04GCoreParam (r_mid k)) (x := u) (y := v)
          hdiff_k hdk (det_ne_zero_of_bijective_euc2 hbk)
        intro h0
        change manifoldTransverseSign4D P.orient ((fun w => Ψ'' k (swarmW04LensLift w)) ∘ swarmW04GCoreParam (r_mid k)) _ u v ≠ 0 at hsign_1
        rw [hcomp, h0, mul_zero] at hsign_1; exact hsign_1 rfl
      have hsign_3 : manifoldTransverseSign4D P.orient
          (fun w => Ψ'' k (swarmW04LensLift w)) (fun w => Ψ'' l (swarmW04LensLift w))
          (swarmW04GCoreParam (r_mid k) u) (swarmW04GCoreParam (r_mid l) v) ≠ 0 := by
        have hcomp := manifoldTransverseSign4D_comp_diffeo_left P.orient
          (α := fun w => Ψ'' l (swarmW04LensLift w))
          (β := fun w => Ψ'' k (swarmW04LensLift w))
          (h := swarmW04GCoreParam (r_mid l)) (x := v) (y := swarmW04GCoreParam (r_mid k) u)
          hdiff_l hdl (det_ne_zero_of_bijective_euc2 hbl)
        intro h0
        rw [← manifoldTransverseSign4D_swap P.orient
          (α := fun w => Ψ'' k (swarmW04LensLift w))
          (β := fun w => Ψ'' l (swarmW04LensLift w)) hEq'] at h0
        rw [← manifoldTransverseSign4D_swap P.orient
          (α := fun w => Ψ'' k (swarmW04LensLift w))
          (β := fun w => Ψ'' l (swarmW04LensLift (swarmW04GCoreParam (r_mid l) w))) hEq'] at hsign_2
        change manifoldTransverseSign4D P.orient
          ((fun w => Ψ'' l (swarmW04LensLift w)) ∘ swarmW04GCoreParam (r_mid l)) _ v _ ≠ 0 at hsign_2
        rw [hcomp, h0, mul_zero] at hsign_2; exact hsign_2 rfl
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
        (α := fun w => Ψ'' k (swarmW04LensLift w))
        (β := fun w => Ψ'' l (swarmW04LensLift w)) hEq').mp hsign_3 hEq'
    cross_finite_dp := fun k l => by
      refine ((hD₃_fin_dp k l).image fun pq : ClosedD2 × ClosedD2 =>
        (swarmW04GCoreParam (r_mid k) pq.1.1, swarmW04GCoreParam (r_mid l) pq.2.1)).subset ?_
      rintro ⟨p, q⟩ ⟨hp, hq, hne, hEq⟩
      obtain ⟨u, hu, rfl⟩ := hNo_outer_coinc k l p hp q hq hne hEq
      obtain ⟨v, hv, rfl⟩ := hNo_outer_coinc l k q hq _ hp hne.symm hEq.symm
      let ucl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
      let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
      refine ⟨(ucl, vcl), ⟨fun h => hne (by
        obtain ⟨rfl, huv⟩ := Prod.mk.inj h
        have : u = v := congrArg Subtype.val huv
        rw [this]), ?_⟩, rfl⟩
      rwa [hΨ''_in k u hu, hΨ''_in l v hv] at hEq
    cross_no_triple := fun k l m p hp q hq s hs hkl hkm hlm hEq hEq2 => by
      obtain ⟨u, hu, rfl⟩ := hNo_outer_coinc k l p hp q hq hkl hEq
      obtain ⟨v, hv, rfl⟩ := hNo_outer_coinc l k q hq _ hp hkl.symm hEq.symm
      obtain ⟨w, hw, rfl⟩ := hNo_outer_coinc m k s hs _ hp hkm.symm hEq2.symm
      let ucl : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu⟩
      let vcl : ClosedD2 := ⟨v, Metric.ball_subset_closedBall hv⟩
      let wcl : ClosedD2 := ⟨w, Metric.ball_subset_closedBall hw⟩
      rw [hΨ''_in k u hu, hΨ''_in l v hv] at hEq
      rw [hΨ''_in k u hu, hΨ''_in m w hw] at hEq2
      exact hD₃_no_tr k l m ucl vcl wcl
        (fun h => hkl (by obtain ⟨rfl, h1⟩ := Prod.mk.inj h; have h2 : u = v := congrArg Subtype.val h1; rw [h2]))
        (fun h => hkm (by obtain ⟨rfl, h1⟩ := Prod.mk.inj h; have h2 : u = w := congrArg Subtype.val h1; rw [h2]))
        (fun h => hlm (by obtain ⟨rfl, h1⟩ := Prod.mk.inj h; have h2 : v = w := congrArg Subtype.val h1; rw [h2]))
        hEq hEq2
  }⟩

end GlobalCrossGeneric

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H2_coreParam_surj_away_from_bdry
#print axioms Poincare4DModern.Core.swarmW04H2_thin_disc_interior
#print axioms Poincare4DModern.Core.swarmW04H2_splice_disc_into_lens
#print axioms Poincare4DModern.Core.swarmW04H2_exists_perPair_cleanLens
#print axioms Poincare4DModern.Core.swarmW04H2_exists_cleanCrossFamily

