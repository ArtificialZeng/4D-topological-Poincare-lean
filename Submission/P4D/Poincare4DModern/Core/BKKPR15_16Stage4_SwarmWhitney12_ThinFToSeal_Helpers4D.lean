import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_01D_ExcisionHomeo4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07B_PipeTubingEngine4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscAvoidingArcs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 12 — ThinF-to-Seal Geometric Helpers

Concise, self-contained smooth-topology primitives supporting `SwarmWhitney12_ThinFToSeal_*`:
1. Convex/clopen surjectivity of `swarmW04GCoreParam r_e` onto
   `parabLensInt2D \ Metric.thickening (r_e / 2) parabLensBdry2D`
   (`swarmW12_coreParam_surj_of_dist`).
2. Explicit global `C^∞` diffeomorphism shrinking any interior parabolic box
   `{|x| ≤ U, |y| ≤ V (1 - x²)}` into `Metric.ball 0 δ` while fixing the complement of
   `{|x| ≤ (1 + U)/2, |y| ≤ (1 + V)/2 (1 - x²)}` pointwise
   (`swarmW12_exists_lens_shrink_diffeo`).
3. Inner-supported normal-fiber thinning `swarmW12_thin_disc_inner` fixing `{R ≤ ‖p.1‖}`
   pointwise verbatim while preserving `.core` and `bij_fderiv`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Filter Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CoreParamSurjectivity

private lemma swarmW12_parabGauge_lt_iff (p : Euc 2) :
    p 0 ^ 2 + |p 1| < 1 ↔ p ∈ parabLensInt2D := by
  constructor
  · intro h
    have hxsq : p 0 ^ 2 < 1 := by linarith [abs_nonneg (p 1)]
    have hx : |p 0| < 1 := by
      rw [← sq_abs (p 0)] at hxsq; nlinarith [abs_nonneg (p 0)]
    have hy : |p 1| < 1 - p 0 ^ 2 := by linarith
    rw [abs_lt] at hy
    exact ⟨hx, by linarith, by linarith⟩
  · rintro ⟨_, hlo, hhi⟩
    have hy : |p 1| < 1 - p 0 ^ 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

private lemma swarmW12_parabGauge_eq_imp_bdry {p : Euc 2} (h : p 0 ^ 2 + |p 1| = 1) :
    p ∈ parabLensBdry2D := by
  have hxsq : p 0 ^ 2 ≤ 1 := by linarith [abs_nonneg (p 1)]
  have hx : |p 0| ≤ 1 := by
    rw [← sq_abs (p 0)] at hxsq; nlinarith [abs_nonneg (p 0)]
  refine ⟨hx, ?_⟩
  rcases le_or_gt 0 (p 1) with hpos | hneg
  · rw [abs_of_nonneg hpos] at h; exact Or.inr (by linarith)
  · rw [abs_of_neg hneg] at h; exact Or.inl (by linarith)

private lemma swarmW12_convex_parabLensInt2D : Convex ℝ parabLensInt2D := by
  intro x hx y hy a b ha hb hab
  have hx' := (swarmW12_parabGauge_lt_iff x).mpr hx
  have hy' := (swarmW12_parabGauge_lt_iff y).mpr hy
  rw [← swarmW12_parabGauge_lt_iff]
  change (a * x 0 + b * y 0) ^ 2 + |a * x 1 + b * y 1| < 1
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hdiff : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 := by
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq]; ring
    have : 0 ≤ a * b * (x 0 - y 0) ^ 2 := by positivity
    linarith
  have habs : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

private lemma swarmW12_ball_subset_parabLensInt2D_of_not_thick {p : Euc 2} {δ : ℝ}
    (hp : p ∈ parabLensInt2D) (hnt : p ∉ Metric.thickening δ parabLensBdry2D) :
    Metric.ball p δ ⊆ parabLensInt2D := by
  intro z hz
  by_contra hzn
  let γ : ℝ → Euc 2 := fun s => (1 - s) • p + s • z
  let g : ℝ → ℝ := fun s => (γ s) 0 ^ 2 + |(γ s) 1| - 1
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg_cont : Continuous g :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hγ_cont).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hγ_cont).abs)).sub
      continuous_const
  have hg0 : g 0 < 0 := by
    have hp' := (swarmW12_parabGauge_lt_iff p).mpr hp
    simp only [g, γ, sub_zero, one_smul, zero_smul, add_zero]; linarith
  have hg1 : 0 ≤ g 1 := by
    have hz' : ¬ z 0 ^ 2 + |z 1| < 1 := fun h => hzn ((swarmW12_parabGauge_lt_iff z).mp h)
    simp only [g, γ, sub_self, zero_smul, one_smul, zero_add]; linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨hg0.le, hg1⟩
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont.continuousOn hmem0
  have hbd : γ s ∈ parabLensBdry2D := swarmW12_parabGauge_eq_imp_bdry (by dsimp only [g] at hgs; linarith)
  have hd : dist p (γ s) < δ := by
    have hdiff : p - γ s = s • (p - z) := by
      dsimp only [γ]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hdpz : ‖p - z‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hz
    nlinarith [hs.2, norm_nonneg (p - z)]
  exact hnt (Metric.mem_thickening_iff.mpr ⟨γ s, hbd, hd⟩)

lemma swarmW12_coreParam_zero {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    swarmW04GCoreParam r_e 0 = 0 := by
  unfold swarmW04GCoreParam
  rw [smul_zero]
  have hr0 : close2RadU 0 = 0 := by simp [close2RadU]
  rw [hr0]
  unfold close2Psi2
  obtain ⟨hα, _, hα₂, _, _⟩ := close2Params_pos hr hr4
  rw [close2Psi2Pre_zero hα, close2OuterCompress_eq_self_of_le (by simp; linarith)]
  ext i; fin_cases i <;> simp [close2InnerPush]

lemma swarmW12_coreParam_mem_thickening_of_ge {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {u : Euc 2} (hu : 3 / 8 ≤ ‖u‖) :
    swarmW04GCoreParam r_e u ∈ Metric.thickening (r_e / 2) parabLensBdry2D := by
  have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr hr4 (norm_close2RadU_quarter_ge h12)
  exact Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩

lemma swarmW12_isOpen_image_of_contDiff_bij {f : Euc 2 → Euc 2}
    (hf : ContDiff ℝ ∞ f) (hbij : ∀ u, Function.Bijective (fderiv ℝ f u))
    {U : Set (Euc 2)} (hU : IsOpen U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  let e : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ f u).toLinearMap (hbij u)).toContinuousLinearEquiv
  have hstr : HasStrictFDerivAt f (e : Euc 2 →L[ℝ] Euc 2) u :=
    hf.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have hmap := hstr.map_nhds_eq_of_equiv
  exact hmap ▸ Filter.image_mem_map (hU.mem_nhds hu)

/-- Convex/clopen surjectivity of `swarmW04GCoreParam r_e` onto all interior lens points at
distance `≥ r_e / 2` from `parabLensBdry2D`. -/
theorem swarmW12_coreParam_surj_of_dist {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {p : Euc 2} (hp : p ∈ parabLensInt2D)
    (hnt : p ∉ Metric.thickening (r_e / 2) parabLensBdry2D) :
    ∃ u : Euc 2, ‖u‖ < 3 / 8 ∧ swarmW04GCoreParam r_e u = p := by
  let f := swarmW04GCoreParam r_e
  have hcd := swarmW04G_contDiff_coreParam hr hr4
  have hbij : ∀ u, Function.Bijective (fderiv ℝ f u) :=
    fun u => (swarmW04G_bijective_fderiv_coreParam hr hr4 u).2
  have hV_open : IsOpen (f '' Metric.ball (0 : Euc 2) (3 / 8)) :=
    swarmW12_isOpen_image_of_contDiff_bij hcd hbij Metric.isOpen_ball
  have hK_closed : IsClosed (f '' Metric.closedBall (0 : Euc 2) (3 / 8)) :=
    ((isCompact_closedBall (0 : Euc 2) (3 / 8)).image hcd.continuous).isClosed
  have hball_p : Metric.ball p (r_e / 2) ⊆ parabLensInt2D :=
    swarmW12_ball_subset_parabLensInt2D_of_not_thick hp hnt
  have hball_0 : Metric.ball (0 : Euc 2) (r_e / 2) ⊆ parabLensInt2D := by
    intro v hv
    rw [mem_ball_zero_iff] at hv
    have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (0 : Fin 2)
    have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v (1 : Fin 2)
    rw [← swarmW12_parabGauge_lt_iff, ← sq_abs (v 0)]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1)]
  have hseg_nt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t • p ∉ Metric.thickening (r_e / 2) parabLensBdry2D := by
    intro t ht hmem
    rw [Metric.mem_thickening_iff] at hmem
    obtain ⟨q, hq, hdq⟩ := hmem
    let v : Euc 2 := q - t • p
    have hv : v ∈ Metric.ball (0 : Euc 2) (r_e / 2) := by
      rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]; exact hdq
    have hq_eq : q = (1 - t) • v + t • (p + v) := by
      dsimp only [v]; module
    have hpv : p + v ∈ Metric.ball p (r_e / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact mem_ball_zero_iff.mp hv
    have hq_int : q ∈ parabLensInt2D := by
      rw [hq_eq]
      exact swarmW12_convex_parabLensInt2D (hball_0 hv) (hball_p hpv)
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rcases hq.2 with hF | hG
    · linarith [hq_int.2.1]
    · linarith [hq_int.2.2]
  let γ : ℝ → Euc 2 := fun t => t • p
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  let U₁ : Set ℝ := γ ⁻¹' (f '' Metric.ball (0 : Euc 2) (3 / 8))
  let U₂ : Set ℝ := (γ ⁻¹' (f '' Metric.closedBall (0 : Euc 2) (3 / 8)))ᶜ
  have hU₁ : IsOpen U₁ := hV_open.preimage hγ_cont
  have hU₂ : IsOpen U₂ := (hK_closed.preimage hγ_cont).isOpen_compl
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
    intro t ht
    by_cases hm : γ t ∈ f '' Metric.closedBall (0 : Euc 2) (3 / 8)
    · left
      rcases hm with ⟨u, hu, hfu⟩
      refine ⟨u, ?_, hfu⟩
      rw [mem_closedBall_zero_iff] at hu
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne hu fun heq => ?_
      have hth : f u ∈ Metric.thickening (r_e / 2) parabLensBdry2D :=
        swarmW12_coreParam_mem_thickening_of_ge hr hr4 (le_of_eq heq.symm)
      rw [hfu] at hth
      exact hseg_nt t ht hth
    · exact Or.inr hm
  have hdisj : Disjoint U₁ U₂ :=
    Set.disjoint_left.mpr fun t ht1 ht2 => ht2 (Set.image_mono Metric.ball_subset_closedBall ht1)
  have hne1 : (Set.Icc (0 : ℝ) 1 ∩ U₁).Nonempty := by
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨0, mem_ball_zero_iff.mpr (by norm_num), ?_⟩⟩
    simpa [γ, f] using swarmW12_coreParam_zero hr hr4
  have hsub := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).subset_left_of_subset_union
    hU₁ hU₂ hdisj hcov hne1
  have h1 : (1 : ℝ) ∈ U₁ := hsub ⟨zero_le_one, le_rfl⟩
  rcases h1 with ⟨u, hu, hfu⟩
  exact ⟨u, mem_ball_zero_iff.mp hu, by simpa [γ, f] using hfu⟩

end CoreParamSurjectivity

section LensBoxShrink

private def swarmW12Shrink1D (c d ε t : ℝ) : ℝ :=
  t * (ε + (1 - ε) * Real.smoothTransition ((t ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2)))

private lemma swarmW12Shrink1D_contDiff {c d ε : ℝ} :
    ContDiff ℝ ∞ (swarmW12Shrink1D c d ε) := by
  unfold swarmW12Shrink1D
  exact contDiff_id.mul (contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _))))

private lemma swarmW12Shrink1D_eq_mul {c d ε t : ℝ} (hc : 0 < c) (hcd : c < d) (ht : |t| ≤ c) :
    swarmW12Shrink1D c d ε t = ε * t := by
  unfold swarmW12Shrink1D
  have hden : 0 < d ^ 2 - c ^ 2 := by nlinarith
  have hsq : t ^ 2 ≤ c ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)]
  ring

private lemma swarmW12Shrink1D_eq_self {c d ε t : ℝ} (hc : 0 < c) (hcd : c < d) (ht : d ≤ |t|) :
    swarmW12Shrink1D c d ε t = t := by
  unfold swarmW12Shrink1D
  have hden : 0 < d ^ 2 - c ^ 2 := by nlinarith
  have hsq : d ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hden]; linarith)]
  ring

private lemma swarmW12Shrink1D_deriv_ge {c d ε : ℝ} (hc : 0 < c) (hcd : c < d)
    (_hε0 : 0 < ε) (hε1 : ε ≤ 1) (t : ℝ) :
    ε ≤ deriv (swarmW12Shrink1D c d ε) t := by
  let q : ℝ → ℝ := fun s => (s ^ 2 - c ^ 2) / (d ^ 2 - c ^ 2)
  let w : ℝ → ℝ := fun s => ε + (1 - ε) * Real.smoothTransition (q s)
  have hden : 0 < d ^ 2 - c ^ 2 := by nlinarith
  have hq_hd : HasDerivAt q (2 * t / (d ^ 2 - c ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - c ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).sub_const (c ^ 2))
    exact h1.div_const (d ^ 2 - c ^ 2)
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hst_hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q t)) (q t) :=
    (hst_cd.differentiable (by simp) _).hasDerivAt
  have hw_hd : HasDerivAt w
      ((1 - ε) * (deriv Real.smoothTransition (q t) * (2 * t / (d ^ 2 - c ^ 2)))) t := by
    have hcomp := (hst_hd.comp t hq_hd).const_mul (1 - ε)
    simpa [w] using hcomp.const_add ε
  have hfull : HasDerivAt (swarmW12Shrink1D c d ε)
      (1 * w t + t * ((1 - ε) * (deriv Real.smoothTransition (q t) * (2 * t / (d ^ 2 - c ^ 2))))) t :=
    (hasDerivAt_id t).mul hw_hd
  rw [hfull.deriv]
  have hst0 : 0 ≤ Real.smoothTransition (q t) := Real.smoothTransition.nonneg _
  have hst'_nn : 0 ≤ deriv Real.smoothTransition (q t) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have ht1 : ε ≤ w t := by dsimp only [w]; nlinarith
  have ht2 : 0 ≤ t * ((1 - ε) * (deriv Real.smoothTransition (q t) * (2 * t / (d ^ 2 - c ^ 2)))) := by
    have heq : t * ((1 - ε) * (deriv Real.smoothTransition (q t) * (2 * t / (d ^ 2 - c ^ 2)))) =
        (1 - ε) * deriv Real.smoothTransition (q t) * (2 * t ^ 2 / (d ^ 2 - c ^ 2)) := by ring
    have h1ε : 0 ≤ 1 - ε := by linarith
    rw [heq]; positivity
  linarith

private lemma swarmW12_global_diffeo_of_contDiff_bij {g : Euc 2 → Euc 2}
    (hg : ContDiff ℝ ∞ g) (hbij_fun : Function.Bijective g)
    (hbij_fd : ∀ x, Function.Bijective (fderiv ℝ g x)) :
    ∃ e : Euc 2 ≃ₜ Euc 2, (∀ x, e x = g x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let eqv := Equiv.ofBijective g hbij_fun
  have hopen : IsOpenMap g := fun U hU => swarmW12_isOpen_image_of_contDiff_bij hg hbij_fd hU
  let e : Euc 2 ≃ₜ Euc 2 :=
    { toEquiv := eqv
      continuous_toFun := hg.continuous
      continuous_invFun := continuous_def.mpr fun U hU => by
        have : eqv.symm ⁻¹' U = g '' U := by
          ext y; constructor
          · intro hy; exact ⟨eqv.symm y, hy, eqv.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            change eqv.symm (eqv x) ∈ U; rwa [eqv.symm_apply_apply]
        change IsOpen (eqv.symm ⁻¹' U)
        rw [this]; exact hopen U hU }
  have hsymm_cd : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := e.symm y
    have hgx : g x = y := e.apply_symm_apply y
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap (hbij_fd x)).toContinuousLinearEquiv
    have hL_eq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ g x := by ext v; rfl
    have hstr : HasStrictFDerivAt g (L : Euc 2 →L[ℝ] Euc 2) x := by
      rw [hL_eq]; exact hg.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
    have hcd_inv : ContDiffAt ℝ ∞ (hstr.localInverse g L x) (g x) :=
      hg.contDiffAt.to_localInverse hstr.hasFDerivAt (by simp)
    rw [hgx] at hcd_inv
    refine hcd_inv.congr_of_eventuallyEq ?_
    have hmem : (hstr.toOpenPartialHomeomorph g).target ∈ 𝓝 y := by
      rw [← hgx]; exact (hstr.toOpenPartialHomeomorph g).open_target.mem_nhds
        ((hstr.toOpenPartialHomeomorph g).map_source (hstr.mem_toOpenPartialHomeomorph_source))
    filter_upwards [hmem] with z hz
    have h1 : g (hstr.localInverse g L x z) = z := (hstr.toOpenPartialHomeomorph g).right_inv hz
    exact hbij_fun.1 ((e.apply_symm_apply z).trans h1.symm)
  exact ⟨e, fun _ => rfl, hg, hsymm_cd⟩

private lemma swarmW12_exists_coord_shrink_y {cx dx cy dy ε : ℝ}
    (hcx : 0 < cx) (hx : cx < dx) (hcy : 0 < cy) (hy : cy < dy) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ e : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ p : Euc 2, ¬ (|p 0| ≤ dx ∧ |p 1| ≤ dy) → e p = p ∧ e.symm p = p) ∧
      (∀ p : Euc 2, |p 0| ≤ cx → |p 1| ≤ cy → e p = WithLp.toLp 2 ![p 0, ε * p 1]) ∧
      (∀ p : Euc 2, (|p 0| ≤ dx ∧ |p 1| ≤ dy) ↔ (|e p 0| ≤ dx ∧ |e p 1| ≤ dy)) := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition ((dx ^ 2 - s ^ 2) / (dx ^ 2 - cx ^ 2))
  let h : ℝ → ℝ := swarmW12Shrink1D cy dy ε
  let g : Euc 2 → Euc 2 := fun p => WithLp.toLp 2 ![p 0, (1 - χ (p 0)) * p 1 + χ (p 0) * h (p 1)]
  have hdx : 0 < dx ^ 2 - cx ^ 2 := by nlinarith
  have hχ_cd : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hχ_01 : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1 :=
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_one : ∀ s, |s| ≤ cx → χ s = 1 := fun s hs => by
    have hsq : s ^ 2 ≤ cx ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hdx]; linarith)
  have hχ_zero : ∀ s, dx ≤ |s| → χ s = 0 := fun s hs => by
    have hsq : dx ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; nlinarith [abs_nonneg s]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hdx.le)
  have hg_cd : ContDiff ℝ ∞ g := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      exact ((contDiff_const.sub (hχ_cd.comp hp0)).mul hp1).add
        ((hχ_cd.comp hp0).mul (swarmW12Shrink1D_contDiff.comp hp1))
  let φ : ℝ → ℝ → ℝ := fun s t => (1 - χ s) * t + χ s * h t
  have hφ_deriv : ∀ s t, HasDerivAt (φ s) ((1 - χ s) + χ s * deriv h t) t := fun s t => by
    have hd1 : HasDerivAt (fun u => (1 - χ s) * u) (1 - χ s) t := by
      simpa using (hasDerivAt_id t).const_mul (1 - χ s)
    have hd2 : HasDerivAt (fun u => χ s * h u) (χ s * deriv h t) t :=
      (swarmW12Shrink1D_contDiff.differentiable (by simp) t).hasDerivAt.const_mul (χ s)
    exact hd1.add hd2
  have hφ_deriv_ge : ∀ s t, ε ≤ (1 - χ s) + χ s * deriv h t := fun s t => by
    have h01 := hχ_01 s
    have hdg := swarmW12Shrink1D_deriv_ge hcy hy hε0 hε1 t
    nlinarith
  have hφ_sm : ∀ s, StrictMono (φ s) := fun s =>
    strictMono_of_deriv_pos fun t => by rw [(hφ_deriv s t).deriv]; linarith [hφ_deriv_ge s t]
  have hφ_out : ∀ s t, dy ≤ |t| → φ s t = t := fun s t ht => by
    dsimp only [φ, h]; rw [swarmW12Shrink1D_eq_self hcy hy ht]; ring
  have hφ_bij : ∀ s, Function.Bijective (φ s) := fun s => by
    refine ⟨(hφ_sm s).injective, fun y => ?_⟩
    let M : ℝ := max dy (|y| + 1)
    have hM_ge : dy ≤ M := le_max_left _ _
    have hlo : φ s (-M) ≤ y := by
      rw [hφ_out s (-M) (by rw [abs_neg, abs_of_nonneg (by linarith [le_max_left dy (|y|+1)])]; exact hM_ge)]
      have := le_max_right dy (|y| + 1); linarith [neg_le_abs y]
    have hhi : y ≤ φ s M := by
      rw [hφ_out s M (by rw [abs_of_nonneg (by linarith [le_max_left dy (|y|+1)])]; exact hM_ge)]
      have := le_max_right dy (|y| + 1); linarith [le_abs_self y]
    have hcont : Continuous (φ s) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul swarmW12Shrink1D_contDiff.continuous)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · have h0 : p 0 = q 0 := by simpa [g] using congrArg (fun v : Euc 2 => v 0) hpq
      have h1 : φ (p 0) (p 1) = φ (q 0) (q 1) := by simpa [g, φ] using congrArg (fun v : Euc 2 => v 1) hpq
      rw [h0] at h1
      have h1' := (hφ_bij (q 0)).1 h1
      ext i; fin_cases i <;> assumption
    · obtain ⟨t, ht⟩ := (hφ_bij (q 0)).2 (q 1)
      refine ⟨WithLp.toLp 2 ![q 0, t], ?_⟩
      ext i; fin_cases i
      · simp [g]
      · simpa [g, φ] using ht
  have hg_fd_bij : ∀ p, Function.Bijective (fderiv ℝ g p) := fun p => by
    have hinj : Function.Injective (fderiv ℝ g p).toLinearMap := fun v₁ v₂ hv => by
      have hv_sub : fderiv ℝ g p (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hv
      set w := v₁ - v₂
      have hd_g := hg_cd.differentiable (by simp) p
      have h0_fd : HasFDerivAt (fun x : Euc 2 => g x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p := by
        simpa [g] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
      have h0_eq : fderiv ℝ g p w 0 = w 0 := by
        have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := g p)).comp p hd_g.hasFDerivAt
        have heq := hc.unique h0_fd
        exact congrArg (fun L : Euc 2 →L[ℝ] ℝ => L w) heq
      have hw0 : w 0 = 0 := by rw [← h0_eq, hv_sub]; simp
      have hline : HasDerivAt (fun t : ℝ => g (p + t • WithLp.toLp 2 ![(0 : ℝ), 1]) 1)
          ((1 - χ (p 0)) + χ (p 0) * deriv h (p 1)) 0 := by
        have hfun : (fun t : ℝ => g (p + t • WithLp.toLp 2 ![(0 : ℝ), 1]) 1) =
            fun t => φ (p 0) (p 1 + t) := by funext t; simp [g, φ]
        rw [hfun]
        have hadd : HasDerivAt (fun t : ℝ => p 1 + t) 1 (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).const_add (p 1)
        have hcomp := (hφ_deriv (p 0) (p 1 + 0)).comp (0 : ℝ) hadd
        rw [add_zero, mul_one] at hcomp
        exact hcomp
      have hline2 : HasDerivAt (fun t : ℝ => g (p + t • WithLp.toLp 2 ![(0 : ℝ), 1]) 1)
          (fderiv ℝ g p (WithLp.toLp 2 ![(0 : ℝ), 1]) 1) 0 := by
        let e2 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
        have hpath : HasDerivAt (fun t : ℝ => p + t • e2) e2 (0 : ℝ) := by
          simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e2).const_add p
        have hfd1 : HasFDerivAt (fun x : Euc 2 => g x 1)
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fderiv ℝ g p)) (p + (0 : ℝ) • e2) := by
          rw [zero_smul, add_zero]
          exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := g p)).comp p
            hd_g.hasFDerivAt
        exact hfd1.comp_hasDerivAt (0 : ℝ) hpath
      have hdeq := hline2.unique hline
      have hw_eq : w = w 1 • WithLp.toLp 2 ![(0 : ℝ), 1] := by
        ext i; fin_cases i <;> simp [hw0]
      have hmul : w 1 * ((1 - χ (p 0)) + χ (p 0) * deriv h (p 1)) = 0 := by
        rw [← hdeq]
        have := congrArg (fun u : Euc 2 => u 1) hv_sub
        rw [hw_eq, map_smul] at this
        simpa [smul_eq_mul] using this
      have hw1 : w 1 = 0 := (mul_eq_zero.mp hmul).resolve_right (by linarith [hφ_deriv_ge (p 0) (p 1)])
      have hwz : w = 0 := by ext i; fin_cases i <;> assumption
      exact sub_eq_zero.mp hwz
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨e, he_eq, he_cd, heinv_cd⟩ := swarmW12_global_diffeo_of_contDiff_bij hg_cd hg_bij hg_fd_bij
  have hfix : ∀ p : Euc 2, ¬ (|p 0| ≤ dx ∧ |p 1| ≤ dy) → g p = p := fun p hp => by
    by_cases hx' : |p 0| ≤ dx
    · have hy' : dy ≤ |p 1| := by push Not at hp; exact (hp hx').le
      ext i; fin_cases i
      · simp [g]
      · simpa [g, φ] using hφ_out (p 0) (p 1) hy'
    · have hx'' : dx ≤ |p 0| := le_of_not_ge hx'
      ext i; fin_cases i
      · simp [g]
      · simp [g, hχ_zero (p 0) hx'']
  refine ⟨e, he_cd, heinv_cd, fun p hp => ?_, fun p hp0 hp1 => ?_, fun p => ?_⟩
  · have hgp : e p = p := (he_eq p).trans (hfix p hp)
    exact ⟨hgp, by conv_lhs => rw [← hgp]; exact e.symm_apply_apply p⟩
  · rw [he_eq]
    ext i; fin_cases i
    · simp [g]
    · simp [g, hχ_one (p 0) hp0, h, swarmW12Shrink1D_eq_mul hcy hy hp1]
  · constructor
    · intro hp
      rw [he_eq]
      refine ⟨by simpa [g] using hp.1, ?_⟩
      change |φ (p 0) (p 1)| ≤ dy
      rw [abs_le]
      have hp1' := abs_le.mp hp.2
      constructor
      · have := (hφ_sm (p 0)).monotone hp1'.1
        rwa [hφ_out (p 0) (-dy) (by rw [abs_neg, abs_of_pos (by linarith)])] at this
      · have := (hφ_sm (p 0)).monotone hp1'.2
        rwa [hφ_out (p 0) dy (by rw [abs_of_pos (by linarith)])] at this
    · intro hep
      by_contra hnp
      rw [(he_eq p).trans (hfix p hnp)] at hep
      exact hnp hep

/-- Global `C^∞` diffeomorphism `τ` of `Euc 2` supported inside the interior parabolic box
`K_box := {|x| ≤ (1+U)/2 ∧ |y| ≤ (1+V)/2 * (1 - x²)} ⊂ parabLensInt2D`, shrinking
`{|x| ≤ U ∧ |y| ≤ V * (1 - x²)}` into `Metric.ball 0 δ`. -/
theorem swarmW12_exists_lens_shrink_diffeo {U V δ : ℝ}
    (hU0 : 0 < U) (hU1 : U < 1) (hV0 : 0 < V) (hV1 : V < 1) (hδ0 : 0 < δ) :
    let U' := (1 + U) / 2
    let V' := (1 + V) / 2
    let K_box : Set (Euc 2) := {p | |p 0| ≤ U' ∧ |p 1| ≤ V' * (1 - p 0 ^ 2)}
    ∃ τ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ.symm ∧
      K_box ⊆ parabLensInt2D ∧
      (∀ p ∉ K_box, τ p = p ∧ τ.symm p = p) ∧
      (∀ p, p ∈ K_box ↔ τ p ∈ K_box) ∧
      (∀ p : Euc 2, |p 0| ≤ U → |p 1| ≤ V * (1 - p 0 ^ 2) → ‖τ p‖ < δ) := by
  intro U' V' K_box
  have hUU' : U < U' := by dsimp only [U']; linarith
  have hU'1 : U' < 1 := by dsimp only [U']; linarith
  have hVV' : V < V' := by dsimp only [V']; linarith
  have hV'1 : V' < 1 := by dsimp only [V']; linarith
  let U'' : ℝ := (1 + U') / 2
  have hU'U'' : U' < U'' := by dsimp only [U'']; linarith
  have hU''1 : U'' < 1 := by dsimp only [U'']; linarith
  let c₀ : ℝ := (1 - U'' ^ 2) / 2
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; nlinarith
  let b : ℝ → ℝ := fun x => Real.smoothTransition ((U'' ^ 2 - x ^ 2) / (U'' ^ 2 - U' ^ 2))
  let f : ℝ → ℝ := fun x => b x * (1 - x ^ 2) + (1 - b x) * c₀
  have hden : 0 < U'' ^ 2 - U' ^ 2 := by nlinarith
  have hb_cd : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hf_cd : ContDiff ℝ ∞ f :=
    (hb_cd.mul (contDiff_const.sub (contDiff_id.pow 2))).add ((contDiff_const.sub hb_cd).mul contDiff_const)
  have hf_eq : ∀ x, |x| ≤ U' → f x = 1 - x ^ 2 := fun x hx => by
    have hsq : x ^ 2 ≤ U' ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have hb1 : b x = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hden]; linarith)
    dsimp only [f]; rw [hb1]; ring
  have hf_pos : ∀ x, 0 < f x := fun x => by
    by_cases hx : |x| ≤ U''
    · have hsq : x ^ 2 ≤ U'' ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
      have h1x : c₀ < 1 - x ^ 2 := by dsimp only [c₀]; nlinarith
      have hb0 := Real.smoothTransition.nonneg ((U'' ^ 2 - x ^ 2) / (U'' ^ 2 - U' ^ 2))
      have hb1 := Real.smoothTransition.le_one ((U'' ^ 2 - x ^ 2) / (U'' ^ 2 - U' ^ 2))
      dsimp only [f]; nlinarith
    · have hsq : U'' ^ 2 ≤ x ^ 2 := by
        have := le_of_not_ge hx; rw [← sq_abs x]; nlinarith [abs_nonneg x]
      have hb0 : b x = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
      dsimp only [f]; rw [hb0]; linarith
  let Ψ : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun uv => WithLp.toLp 2 ![uv 0, f (uv 0) * uv 1]
      invFun := fun xy => WithLp.toLp 2 ![xy 0, xy 1 / f (xy 0)]
      left_inv := fun uv => by
        ext i; fin_cases i
        · rfl
        · change (f (uv 0) * uv 1) / f (uv 0) = uv 1
          exact mul_div_cancel_left₀ _ (hf_pos _).ne'
      right_inv := fun xy => by
        ext i; fin_cases i
        · rfl
        · change f (xy 0) * (xy 1 / f (xy 0)) = xy 1
          exact mul_div_cancel₀ _ (hf_pos _).ne'
      continuous_toFun := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        · exact (hf_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mul
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
      continuous_invFun := ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.div
            (hf_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
            fun x => (hf_pos _).ne')) }
  have hΨ_cd : ContDiff ℝ ∞ Ψ := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (hf_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hΨinv_cd : ContDiff ℝ ∞ Ψ.symm := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div
        (hf_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
        fun x => (hf_pos _).ne'
  set ε : ℝ := min (1 / 2) (min (δ / 4) (V / 2))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hεδ : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεV : ε * V < V' := by
    have : ε ≤ 1 / 2 := min_le_left _ _; nlinarith
  obtain ⟨e₁, he₁_cd, he₁inv_cd, he₁_fix, he₁_in, he₁_box⟩ :=
    swarmW12_exists_coord_shrink_y hU0 hUU' hV0 hVV' hε0 hε1
  let swap : Euc 2 ≃ₜ Euc 2 :=
    { toFun := fun p => WithLp.toLp 2 ![p 1, p 0]
      invFun := fun p => WithLp.toLp 2 ![p 1, p 0]
      left_inv := fun p => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by ext i; fin_cases i <;> rfl
      continuous_toFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
      continuous_invFun := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous) }
  have hsw_cd : ContDiff ℝ ∞ swap :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
  obtain ⟨e₂raw, he₂_cd, he₂inv_cd, he₂_fix, he₂_in, he₂_box⟩ :=
    swarmW12_exists_coord_shrink_y (mul_pos hε0 hV0) hεV hU0 hUU' hε0 hε1
  let e₂ : Euc 2 ≃ₜ Euc 2 := (swap.trans e₂raw).trans swap
  let τ : Euc 2 ≃ₜ Euc 2 := ((Ψ.symm.trans e₁).trans e₂).trans Ψ
  have hbox_iff : ∀ p : Euc 2, p ∈ K_box ↔ |Ψ.symm p 0| ≤ U' ∧ |Ψ.symm p 1| ≤ V' := fun p => by
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨h0, ?_⟩
      have hfp : f (p 0) = 1 - p 0 ^ 2 := hf_eq (p 0) h0
      have hpos : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
      change |p 1 / f (p 0)| ≤ V'
      rw [hfp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact h1
    · rintro ⟨h0, h1⟩
      change |p 0| ≤ U' at h0
      have hfp : f (p 0) = 1 - p 0 ^ 2 := hf_eq (p 0) h0
      have hpos : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
      change |p 1 / f (p 0)| ≤ V' at h1
      rw [hfp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h1
      exact ⟨h0, h1⟩
  have he₂_fix' : ∀ q : Euc 2, ¬ (|q 0| ≤ U' ∧ |q 1| ≤ V') → e₂ q = q ∧ e₂.symm q = q := fun q hq => by
    have hq' : ¬ (|swap q 0| ≤ V' ∧ |swap q 1| ≤ U') := fun h => hq ⟨h.2, h.1⟩
    have hf2 := he₂_fix (swap q) hq'
    constructor
    · change swap (e₂raw (swap q)) = q; rw [hf2.1]; exact swap.left_inv q
    · change swap (e₂raw.symm (swap q)) = q; rw [hf2.2]; exact swap.left_inv q
  have he₂_box' : ∀ q : Euc 2, (|q 0| ≤ U' ∧ |q 1| ≤ V') ↔ (|e₂ q 0| ≤ U' ∧ |e₂ q 1| ≤ V') := fun q => by
    have hb := he₂_box (swap q)
    change (|q 1| ≤ V' ∧ |q 0| ≤ U') ↔ (|e₂ q 1| ≤ V' ∧ |e₂ q 0| ≤ U') at hb
    tauto
  refine ⟨τ,
    hΨ_cd.comp ((hsw_cd.comp (he₂_cd.comp hsw_cd)).comp (he₁_cd.comp hΨinv_cd)),
    hΨ_cd.comp (he₁inv_cd.comp ((hsw_cd.comp (he₂inv_cd.comp hsw_cd)).comp hΨinv_cd)),
    ?_, ?_, ?_, ?_⟩
  · intro p ⟨h0, h1⟩
    have hpos : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
    rw [← swarmW12_parabGauge_lt_iff]; nlinarith
  · intro p hp
    have hq : ¬ (|Ψ.symm p 0| ≤ U' ∧ |Ψ.symm p 1| ≤ V') := fun h => hp ((hbox_iff p).mpr h)
    have h1 := he₁_fix (Ψ.symm p) hq
    have h2 := he₂_fix' (Ψ.symm p) hq
    constructor
    · change Ψ (e₂ (e₁ (Ψ.symm p))) = p; rw [h1.1, h2.1, Ψ.apply_symm_apply]
    · change Ψ (e₁.symm (e₂.symm (Ψ.symm p))) = p; rw [h2.2, h1.2, Ψ.apply_symm_apply]
  · intro p
    rw [hbox_iff p, hbox_iff (τ p)]
    change (|Ψ.symm p 0| ≤ U' ∧ |Ψ.symm p 1| ≤ V') ↔
      (|Ψ.symm (Ψ (e₂ (e₁ (Ψ.symm p)))) 0| ≤ U' ∧ |Ψ.symm (Ψ (e₂ (e₁ (Ψ.symm p)))) 1| ≤ V')
    rw [Ψ.symm_apply_apply]
    exact (he₁_box (Ψ.symm p)).trans (he₂_box' (e₁ (Ψ.symm p)))
  · intro p hp0 hp1
    have hfp : f (p 0) = 1 - p 0 ^ 2 := hf_eq (p 0) (hp0.trans hUU'.le)
    have hpos : 0 < 1 - p 0 ^ 2 := by rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
    have hq0 : |Ψ.symm p 0| ≤ U := hp0
    have hq1 : |Ψ.symm p 1| ≤ V := by
      change |p 1 / f (p 0)| ≤ V
      rw [hfp, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact hp1
    have h1 : e₁ (Ψ.symm p) = WithLp.toLp 2 ![p 0, ε * (p 1 / (1 - p 0 ^ 2))] := by
      rw [he₁_in (Ψ.symm p) hq0 hq1]
      ext i; fin_cases i
      · rfl
      · change ε * (p 1 / f (p 0)) = ε * (p 1 / (1 - p 0 ^ 2)); rw [hfp]
    have hsw1_0 : |swap (e₁ (Ψ.symm p)) 0| ≤ ε * V := by
      rw [h1]; change |ε * (p 1 / (1 - p 0 ^ 2))| ≤ ε * V
      rw [abs_mul, abs_of_pos hε0]
      have hq1' : |p 1 / (1 - p 0 ^ 2)| ≤ V := by
        change |p 1 / f (p 0)| ≤ V at hq1; rwa [hfp] at hq1
      exact mul_le_mul_of_nonneg_left hq1' hε0.le
    have hsw1_1 : |swap (e₁ (Ψ.symm p)) 1| ≤ U := by rw [h1]; exact hp0
    have h2 : e₂ (e₁ (Ψ.symm p)) = WithLp.toLp 2 ![ε * p 0, ε * (p 1 / (1 - p 0 ^ 2))] := by
      change swap (e₂raw (swap (e₁ (Ψ.symm p)))) = _
      rw [he₂_in _ hsw1_0 hsw1_1, h1]; ext i; fin_cases i <;> rfl
    have hτp : τ p = WithLp.toLp 2 ![ε * p 0, f (ε * p 0) * (ε * (p 1 / (1 - p 0 ^ 2)))] := by
      change Ψ (e₂ (e₁ (Ψ.symm p))) = _; rw [h2]; rfl
    set ax : ℝ := ε * p 0
    have hx_le : |ax| ≤ ε := by
      change |ε * p 0| ≤ ε
      rw [abs_mul, abs_of_pos hε0]
      have hp0_le1 : |p 0| ≤ 1 := hp0.trans hU1.le
      nlinarith only [hp0_le1, hε0]
    have hax_le_U' : |ax| ≤ U' := by
      change |ε * p 0| ≤ U'
      rw [abs_mul, abs_of_pos hε0]
      nlinarith only [hp0, hUU', hε0, hε1, abs_nonneg (p 0)]
    have hfx_eq : f ax = 1 - ax ^ 2 := hf_eq ax hax_le_U'
    have hax_sq_le : ax ^ 2 ≤ ε ^ 2 := by rw [← sq_abs ax]; nlinarith only [hx_le, hε0, abs_nonneg ax]
    have hfx_nn : 0 ≤ f ax := by rw [hfx_eq]; nlinarith only [hax_sq_le, hε0, hε1]
    have hfx_le1 : f ax ≤ 1 := by rw [hfx_eq]; nlinarith only [sq_nonneg ax]
    set qy : ℝ := p 1 / (1 - p 0 ^ 2)
    have hqy_le1 : |qy| ≤ 1 := by
      have hq1' : |qy| ≤ V := by change |p 1 / f (p 0)| ≤ V at hq1; rwa [hfp] at hq1
      linarith
    set ay : ℝ := f ax * (ε * qy)
    have hay_le : |ay| ≤ ε := by
      change |f ax * (ε * qy)| ≤ ε
      rw [abs_mul, abs_mul, abs_of_nonneg hfx_nn, abs_of_pos hε0]
      have h1 : ε * |qy| ≤ ε := by nlinarith only [hqy_le1, hε0]
      nlinarith only [hfx_nn, hfx_le1, h1, hε0, abs_nonneg qy]
    have hay_sq_le : ay ^ 2 ≤ ε ^ 2 := by rw [← sq_abs ay]; nlinarith only [hay_le, hε0, abs_nonneg ay]
    have hnsq : ‖τ p‖ ^ 2 < δ ^ 2 := by
      rw [hτp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith only [hax_sq_le, hay_sq_le, hεδ, hε0, hδ0]
    nlinarith only [hnsq, norm_nonneg (τ p), hδ0]

lemma swarmW12_parabLens_sdiff_box_subset_thickening {U' V' δ : ℝ}
    (hU'0 : 0 < U') (hU'1 : U' < 1) (_hV'0 : 0 < V') (hV'1 : V' < 1)
    (hUδ : 3 * (1 - U') ≤ δ) (hVδ : 1 - V' ≤ δ) :
    parabLens2D \ {p : Euc 2 | |p 0| ≤ U' ∧ |p 1| ≤ V' * (1 - p 0 ^ 2)} ⊆
      Metric.thickening δ parabLensBdry2D := by
  intro p ⟨hp, hnb⟩
  have h1x : 0 ≤ 1 - p 0 ^ 2 := by rw [← sq_abs (p 0)]; nlinarith [hp.1, abs_nonneg (p 0)]
  have hp1_abs : |p 1| ≤ 1 - p 0 ^ 2 := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  by_cases hx : |p 0| ≤ U'
  · have hy : V' * (1 - p 0 ^ 2) < |p 1| := by
      by_contra hle; exact hnb ⟨hx, not_lt.mp hle⟩
    let sgn : ℝ := if 0 ≤ p 1 then 1 else -1
    let q : Euc 2 := WithLp.toLp 2 ![p 0, sgn * (1 - p 0 ^ 2)]
    have hq : q ∈ parabLensBdry2D := by
      refine ⟨hp.1, ?_⟩
      dsimp only [q, sgn]; split_ifs
      · right; simp
      · left; simp
    refine Metric.mem_thickening_iff.mpr ⟨q, hq, ?_⟩
    have hd : dist p q = (1 - p 0 ^ 2) - |p 1| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, Real.norm_eq_abs, abs_zero, zero_pow two_ne_zero, zero_add, sq_abs]
      rw [Real.sqrt_sq_eq_abs]
      dsimp only [sgn]; split_ifs with h1
      · rw [one_mul, abs_of_nonneg h1, abs_of_nonpos (by linarith [hp.2.2])]; ring
      · push Not at h1; rw [abs_of_neg h1, abs_of_nonneg (by linarith [hp.2.1])]; ring
    rw [hd]; nlinarith [sq_nonneg (p 0)]
  · push Not at hx
    let sgn : ℝ := if 0 ≤ p 0 then 1 else -1
    let q : Euc 2 := WithLp.toLp 2 ![sgn, (0 : ℝ)]
    have hq : q ∈ parabLensBdry2D := by
      refine ⟨by dsimp only [q, sgn]; split_ifs <;> norm_num, Or.inl ?_⟩
      dsimp only [q, sgn]; split_ifs <;> norm_num
    refine Metric.mem_thickening_iff.mpr ⟨q, hq, ?_⟩
    have hdx : |p 0 - sgn| < 1 - U' := by
      dsimp only [sgn]; split_ifs with h0
      · rw [abs_of_nonneg h0] at hx
        have hle1 : p 0 ≤ 1 := by have := hp.1; rwa [abs_of_nonneg h0] at this
        rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at h0
        rw [abs_of_neg h0] at hx
        have hge1 : -1 ≤ p 0 := (abs_le.mp hp.1).1
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdy : |p 1| < 2 * (1 - U') := by
      have hsq : U' ^ 2 < p 0 ^ 2 := by rw [← sq_abs (p 0)]; nlinarith
      nlinarith
    have hnsq : dist p q ^ 2 < δ ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.norm_eq_abs, sq_abs]
      have h1 : (p 0 - sgn) ^ 2 < (1 - U') ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0 - sgn)]
      have h2 : p 1 ^ 2 < (2 * (1 - U')) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1)]
      nlinarith
    nlinarith [dist_nonneg (x := p) (y := q)]

end LensBoxShrink

section InnerThinning

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Inner-supported smooth radial thinning of a framed disc `D`, shrinking normal fibers to `≤ ε`
on `{‖x‖ ≤ r_in}` while fixing `D.extMap` and `D.framing` pointwise verbatim on `{R ≤ ‖x‖}`,
and preserving `.core`, `Set.range .framing ⊆ Set.range D.framing`, and `bij_fderiv`. -/
theorem swarmW12_thin_disc_inner
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {r_in R ε : ℝ} (hr_in : 0 < r_in) (hlt : r_in < R) (hR : R ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D_thin : CInfFramedDisc b,
      D_thin.core = D.core ∧
      Set.range D_thin.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_thin.extMap (handleToEuc4 p)) ∘ D_thin.extMap) (handleToEuc4 p))) ∧
      (∀ z : Euc4, R ≤ ‖(euc4ToEuc2Prod z).1‖ → D_thin.extMap z = D.extMap z) ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D_thin.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ r_in →
        ∃ w' : ClosedD2, ‖(w' : Euc 2)‖ ≤ ε ∧ D_thin.framing p = D.framing (p.1, w')) ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D_thin.framing p = D.framing (p.1, w')) := by
  have hden : 0 < R ^ 2 - r_in ^ 2 := by nlinarith
  let mu : Euc 2 → ℝ := fun x =>
    1 - (1 - ε) * Real.smoothTransition ((R ^ 2 - ‖x‖ ^ 2) / (R ^ 2 - r_in ^ 2))
  have hmu_cd : ContDiff ℝ ∞ mu :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)))
  have hmu_bd : ∀ x, ε ≤ mu x ∧ mu x ≤ 1 := fun x => by
    have h0 := Real.smoothTransition.nonneg ((R ^ 2 - ‖x‖ ^ 2) / (R ^ 2 - r_in ^ 2))
    have h1 := Real.smoothTransition.le_one ((R ^ 2 - ‖x‖ ^ 2) / (R ^ 2 - r_in ^ 2))
    dsimp only [mu]; constructor <;> nlinarith
  have hmu_pos : ∀ x, 0 < mu x := fun x => lt_of_lt_of_le hε0 (hmu_bd x).1
  have hmu_out : ∀ x, R ≤ ‖x‖ → mu x = 1 := fun x hx => by
    have hle : (R ^ 2 - ‖x‖ ^ 2) / (R ^ 2 - r_in ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hden.le
    dsimp only [mu]; rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hmu_in : ∀ x, ‖x‖ ≤ r_in → mu x = ε := fun x hx => by
    have hge : 1 ≤ (R ^ 2 - ‖x‖ ^ 2) / (R ^ 2 - r_in ^ 2) := by
      rw [le_div_iff₀ hden]; nlinarith [norm_nonneg x]
    dsimp only [mu]; rw [Real.smoothTransition.one_of_one_le hge]; ring
  let Θ : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, mu (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (mu (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun z => (hmu_pos _).ne').smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_linv : ∀ z, Θ_inv (Θ z) = z := fun z => by
    dsimp only [Θ, Θ_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, inv_mul_cancel₀ (hmu_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΘ_bij : ∀ z, Function.Bijective (fderiv ℝ Θ z) := fun z => by
    have hcomp : Θ_inv ∘ Θ = id := funext hΘ_linv
    have hfd := fderiv_comp z (hΘinv_cd.differentiable (by simp) _) (hΘ_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ Θ z).toLinearMap := fun w₁ w₂ hw => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hw' : fderiv ℝ Θ z w₁ = fderiv ℝ Θ z w₂ := hw
      rw [h1, h2, hw']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΘ_out : ∀ z, R ≤ ‖(euc4ToEuc2Prod z).1‖ → Θ z = z := fun z hz => by
    dsimp only [Θ]; rw [hmu_out _ hz, one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΘ_w : ∀ p : StandardHandle, mu (p.1 : Euc 2) • (p.2 : Euc 2) ∈ ClosedD2 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hmu_pos _)]
    have h1 := (hmu_bd (p.1 : Euc 2)).2
    have h2 := norm_le_one_of_closedD2 p.2
    nlinarith [norm_nonneg (p.2 : Euc 2), (hmu_pos (p.1 : Euc 2)).le]
  let wMap (p : StandardHandle) : ClosedD2 := ⟨mu (p.1 : Euc 2) • (p.2 : Euc 2), hΘ_w p⟩
  have hΘ_h : ∀ p : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 (p.1, wMap p) := fun p => by
    dsimp only [Θ, wMap]; rw [euc4ToEuc2Prod_handleToEuc4]; rfl
  let E : Euc4 → M := D.extMap ∘ Θ
  have hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E := D.contMDiff_extMap.comp hΘ_cd.contMDiff
  have hE_bdy : ∀ p : attachingRegion, E (handleToEuc4 p.1) = b.map p := fun p => by
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    change D.extMap (Θ (handleToEuc4 p.1)) = b.map p
    rw [hΘ_out _ (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith), D.extMap_eq, D.agrees_boundary]
  have hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K := by
    refine D.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨(p.1, wMap p), by change D.framing _ = D.extMap (Θ (handleToEuc4 p)); rw [hΘ_h, D.extMap_eq]⟩
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := fun p =>
    swarmW04D_bij_comp D.contMDiff_extMap.contMDiffAt
      (by rw [hΘ_h]; exact hD_bij (p.1, wMap p))
      (hΘ_cd.differentiable (by simp) _) (hΘ_bij _)
  let D_thin : CInfFramedDisc b :=
    { framing := ⟨fun p => E (handleToEuc4 p), hE_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := hE_bdy
      disjoint_K := by
        refine hE_disjK.mono_left ?_
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
      locally_injective := fun p => by
        let ψ : StandardHandle → StandardHandle := fun r => (r.1, wMap r)
        have hψ_cont : Continuous ψ :=
          continuous_fst.prodMk (Continuous.subtype_mk
            ((hmu_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_subtype_val.comp continuous_snd)) _)
        have hψ_inj : Function.Injective ψ := fun r₁ r₂ h => by
          have h1 : r₁.1 = r₂.1 := by simpa [ψ] using congrArg Prod.fst h
          have h2 : mu (r₁.1 : Euc 2) • (r₁.2 : Euc 2) = mu (r₂.1 : Euc 2) • (r₂.2 : Euc 2) := by
            simpa [ψ, wMap] using congrArg (fun q : StandardHandle => (q.2 : Euc 2)) h
          rw [h1] at h2
          exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (hmu_pos _).ne' h2))
        obtain ⟨U, hU_nhds, hU_inj⟩ := D.locally_injective (ψ p)
        refine ⟨ψ ⁻¹' U, hψ_cont.continuousAt.preimage_mem_nhds hU_nhds, fun q₁ h₁ q₂ h₂ hEq => ?_⟩
        have hEq' : D.framing (ψ q₁) = D.framing (ψ q₂) := by
          change D.extMap (Θ (handleToEuc4 q₁)) = D.extMap (Θ (handleToEuc4 q₂)) at hEq
          rwa [hΘ_h q₁, hΘ_h q₂, D.extMap_eq, D.extMap_eq] at hEq
        exact hψ_inj (hU_inj h₁ h₂ hEq')
      extMap := E
      contMDiff_extMap := hE_sm
      extMap_eq := fun _ => rfl }
  refine ⟨D_thin, ?_, ?_, hE_bij, ?_, ?_, ?_, ?_⟩
  · ext x; change D.extMap (Θ (handleToEuc4 (x, ⟨0, _⟩))) = D.core x
    rw [hΘ_h, D.extMap_eq]
    have : wMap (x, ⟨0, mem_closedBall_self zero_le_one⟩) = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      ext; simp [wMap]
    rw [this]; rfl
  · rintro _ ⟨p, rfl⟩
    exact ⟨(p.1, wMap p), by change D.framing _ = D.extMap (Θ (handleToEuc4 p)); rw [hΘ_h, D.extMap_eq]⟩
  · intro z hz; change D.extMap (Θ z) = D.extMap z; rw [hΘ_out z hz]
  · intro p hp; change D.extMap (Θ (handleToEuc4 p)) = D.framing p
    rw [hΘ_out _ (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hp), D.extMap_eq]
  · intro p hp
    refine ⟨wMap p, ?_, ?_⟩
    · change ‖mu (p.1 : Euc 2) • (p.2 : Euc 2)‖ ≤ ε
      rw [hmu_in _ hp, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      nlinarith [norm_le_one_of_closedD2 p.2]
    · change D.extMap (Θ (handleToEuc4 p)) = D.framing _; rw [hΘ_h, D.extMap_eq]
  · intro p
    exact ⟨wMap p, by change D.extMap (Θ (handleToEuc4 p)) = D.framing _; rw [hΘ_h, D.extMap_eq]⟩

end InnerThinning

end Poincare4DModern.Core
