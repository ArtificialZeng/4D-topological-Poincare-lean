import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_SingleTeardrop4D

/-!
# Frontier #5 Final Seal — Unscaled Single-Kink Rounded Teardrop Disk (`TeardropLoop4D`)

Assembles the unscaled 1-kink collar-blended planar teardrop disk `d_raw : ℂ → ℂ` for any
sign `σ : Bool` and any sufficiently small controlled resolution radius `0 < t ≤ 1/64`,
matching `fs_exists_teardropSlit` and `fsKinkSymChart σ ∘ fsThickRes t`:
1. **`fs_teardropSlit_u_deriv_re_pos`**: Pure connectedness + local-diffeo proof that for EVERY
   `v : unitCircle`, `v ≠ 1`, `0 < deriv (fun φ => (l.chart (circleParam φ, v)).re) 0`!
2. **`fsTeardropLoop`**: Smooth rounded teardrop boundary loop in centered `fsKinkTeardropPlane`
   coordinates (`(Re z₂ - 3/4) + i Im z₁`), exact on `|s| ≤ 2t` (`fsKinkSymChart σ ∘ fsResCyl t`)
   and exact on `|s| ≥ t` (`kinkCoreRaw σ ∘ (3 * l.chart (1, ·))`).
3. **`fs_exists_singleKink_teardrop`**: Combines `fsNeck_starShaped_pos`, `fsTeardrop_starShaped_neg`,
   `fs_exists_collarBlended_starDisk`, and `fsRoundedTeardrop_ray_disjoint_all` to export
   `d_raw : ℂ → ℂ` and `ε > 0` with `DiffeoOn d_raw closedUnitDisk`, two-sided exact collar
   matching `fsKinkSymChart σ (fsThickRes t ((1, s), toComplex (-(1 - ρ)) 0))` on `|s| ≤ t/2, |ρ - 1| ≤ ε`,
   3-way interior disjointness from `range (kinkCoreRaw σ)`, `fsCapParam t`, and `fsResCyl t`,
   and strict coordinate box bounds `‖p.1‖ < 1/2`, `1/2 < p.2.re ≤ 1`, `p.2.im = 0`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open scoped ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-! ## Section 1 — Strict Positivity of `∂_u Re (l.chart (u, v))` Along the Outer Teardrop -/

section OuterSlitDerivative

/-- For any `(l, r)` from `fs_exists_teardropSlit`, `(1, v) ∈ slitDomain` whenever `v ≠ 1`. -/
lemma fs_second_mem_slitDomain {v : unitCircle} (hv : v ≠ 1) :
    ((1 : unitCircle), v) ∈ slitDomain :=
  ⟨puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second v)),
   fun h => hv h⟩

/-- On a `TeardropSlit`, `∂_φ Re (l.chart (circleParam φ, v))|_{φ = 0} > 0` for EVERY `v ≠ 1`!
Proved by connectedness of `(0, 1)`: `l.chart` is a local diffeo at `(1, v)`, `∂_θ l.chart` is
purely imaginary (`Re = 0`), so `∂_φ Re ≠ 0` everywhere; near `θ = 0⁺`, `l.chart = fsMobiusPos`
has `∂_φ Re = (4π / 3) θ / (1 + θ)² > 0`. -/
theorem fs_teardropSlit_u_deriv_re_pos {l : SlitCompactification} {r : ℝ → ℝ}
    (hpos_germ : l.positiveSide =ᶠ[𝓝 (0 : ℂ)] fsMobiusPos)
    (hseg : ∀ v : unitCircle, v ≠ 1 →
      l.chart (1, v) = toComplex 0 ((1 - r (argumentLift 0 v)) / (3 * (1 + r (argumentLift 0 v)))))
    {v : unitCircle} (hv : v ≠ 1) :
    0 < deriv (fun φ : ℝ => (l.chart (circleParam φ, v)).re) 0 := by
  let F : ℝ × ℝ → ℂ := fun q => l.chart (circleParam q.1, circleParam q.2)
  have hcp_ne1 : ∀ θ ∈ Ioo (0 : ℝ) 1, circleParam θ ≠ 1 := fun θ hθ h => by
    rw [← circleParam_zero] at h
    have := (circleParam_eq_of_close (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2])).mp h
    linarith [hθ.1]
  have hF_ld : ∀ θ ∈ Ioo (0 : ℝ) 1, LocalDiffeoAt F (0, θ) := fun θ hθ =>
    ((localDiffeoAt_circleParam 0).prodMap (localDiffeoAt_circleParam θ)).join
      (by
        change LocalDiffeoAt l.chart (circleParam 0, circleParam θ)
        rw [circleParam_zero]
        exact l.embedding.localDiffeoAt _ (fs_second_mem_slitDomain (hcp_ne1 θ hθ)))
  let a : ℝ → ℝ := fun θ => deriv (fun φ : ℝ => (l.chart (circleParam φ, circleParam θ)).re) 0
  have ha_eq_fd : ∀ θ ∈ Ioo (0 : ℝ) 1, a θ = (fderiv ℝ F (0, θ) (1, 0)).re := fun θ hθ => by
    have hdiff := (hF_ld θ hθ).smoothAt.contDiffAt.differentiableAt (by simp)
    have hcomp := (Complex.reCLM.hasFDerivAt.comp ((0 : ℝ), θ) hdiff.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) θ))
    exact hcomp.deriv
  have ha_ne : ∀ θ ∈ Ioo (0 : ℝ) 1, a θ ≠ 0 := fun θ hθ ha0 => by
    have hld := hF_ld θ hθ
    have hdiff := hld.smoothAt.contDiffAt.differentiableAt (by simp)
    have hsurj : Function.Surjective (fderiv ℝ F (0, θ)) := by
      have hs := SurjectiveDifferential.iff_surjective_of_vectorTarget.mp hld.surjectiveDifferential
      rwa [differential_eq_fderiv] at hs
    have hre10 : (fderiv ℝ F (0, θ) (1, 0)).re = 0 := by rwa [← ha_eq_fd θ hθ]
    have hre01 : (fderiv ℝ F (0, θ) (0, 1)).re = 0 := by
      have hev : (fun u : ℝ => (F (0, u)).re) =ᶠ[𝓝 θ] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2) fun u hu => by
          change (l.chart (circleParam 0, circleParam u)).re = 0
          rw [circleParam_zero, hseg _ (hcp_ne1 u hu), toComplex_re]
      have hcomp := (Complex.reCLM.hasFDerivAt.comp (0, θ) hdiff.hasFDerivAt).comp_hasDerivAt θ
        ((hasDerivAt_const θ 0).prodMk (hasDerivAt_id θ))
      have hd0 : deriv (fun u : ℝ => (F (0, u)).re) θ = 0 := by rw [hev.deriv_eq, deriv_const]
      exact hcomp.deriv.symm.trans hd0
    obtain ⟨q, hq⟩ := hsurj (1 : ℂ)
    have hdecomp : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hre_q : (fderiv ℝ F (0, θ) q).re = 0 := by
      conv_lhs => rw [hdecomp]
      simp only [map_add, map_smul, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hre10, hre01]
      ring
    rw [hq, Complex.one_re] at hre_q
    norm_num at hre_q
  have ha_cont : ContinuousOn a (Ioo (0 : ℝ) 1) := by
    intro θ hθ
    have hfd_at : ContinuousAt (fderiv ℝ F) ((0 : ℝ), θ) := by
      have hcd2 : ContDiffAt ℝ (2 : ℕ∞) F ((0 : ℝ), θ) :=
        (hF_ld θ hθ).smoothAt.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hev2 : ∀ᶠ p in 𝓝 ((0 : ℝ), θ), ContDiffAt ℝ (2 : ℕ∞) F p :=
        hcd2.eventually (by simp)
      obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := _root_.mem_nhds_iff.mp hev2
      have hcd_on : ContDiffOn ℝ (2 : ℕ∞) F U := fun p hp =>
        (show ContDiffAt ℝ (2 : ℕ∞) F p from hU_sub hp).contDiffWithinAt
      have hcon := (hcd_on.continuousOn_fderivWithin hU_open.uniqueDiffOn (by simp)).congr
        fun p hp => (fderivWithin_of_isOpen hU_open hp).symm
      exact hcon.continuousAt (hU_open.mem_nhds hU_mem)
    have hc : ContinuousAt (fun u : ℝ => (fderiv ℝ F (0, u) (1, 0)).re) θ :=
      Complex.continuous_re.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt.comp
          (hfd_at.comp (continuous_const.prodMk continuous_id).continuousAt))
    exact (hc.congr (Filter.eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2)
      fun u hu => (ha_eq_fd u hu).symm)).continuousWithinAt
  -- Witness `θ_s ∈ Ioo 0 1` with `a θ_s > 0` via `l.positive_eq` + `hpos_germ`:
  have hex_pos : ∃ θ_s ∈ Ioo (0 : ℝ) 1, 0 < a θ_s := by
    have hev_germ : ∀ᶠ t : ℝ in 𝓝 0, ∀ u : unitCircle, l.positiveSide (t • u.val) = fsMobiusPos (t • u.val) := by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hpos_germ
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht u
      apply hball
      rw [dist_zero_right, norm_smul, unitSphere.unit, mul_one]
      exact mem_ball_zero_iff.mp ht
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
        (∀ u : unitCircle, l.chart (u, circleParam t) = fsMobiusPos (t • u.val)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
        nhdsWithin_le_nhds l.positive_eq, nhdsWithin_le_nhds hev_germ] with t ht0 ht1 hpe hpg
      exact ⟨⟨ht0, ht1⟩, fun u => (hpe u ht0).trans (hpg u)⟩
    obtain ⟨θ_s, hθs_mem, hθs_eq⟩ := hev.exists
    refine ⟨θ_s, hθs_mem, ?_⟩
    have hcp_d : HasDerivAt (fun φ : ℝ => (circleParam φ).val) (toComplex 0 (2 * Real.pi)) 0 := by
      have h1 : HasDerivAt (fun φ : ℝ => Real.cos (2 * Real.pi * φ)) 0 0 :=
        ((Real.hasDerivAt_cos (2 * Real.pi * 0)).comp 0
          ((hasDerivAt_id 0).const_mul (2 * Real.pi))).congr_deriv (by simp)
      have h2 : HasDerivAt (fun φ : ℝ => Real.sin (2 * Real.pi * φ)) (2 * Real.pi) 0 :=
        ((Real.hasDerivAt_sin (2 * Real.pi * 0)).comp 0
          ((hasDerivAt_id 0).const_mul (2 * Real.pi))).congr_deriv (by simp)
      refine (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk h2)).congr_of_eventuallyEq
        (Eventually.of_forall fun φ => ?_)
      dsimp only [Function.comp_apply]; rw [circleParam_val]
      apply Complex.ext
      · simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_re (2 * Real.pi * φ)
      · simpa [Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_im (2 * Real.pi * φ)
    have htc2pi : toComplex 0 (2 * Real.pi) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hw := hcp_d.const_mul (θ_s : ℂ)
    have h1 := (hw.const_sub 1).const_mul Complex.I
    have h2 := hw.const_add 1
    have hne : (1 : ℂ) + (θ_s : ℂ) * (circleParam 0).val ≠ 0 := by
      rw [circleParam_zero]; intro h; have := congrArg Complex.re h; simp at this; linarith [hθs_mem.1]
    have hd3 : HasDerivAt (fun φ : ℝ => 3 * fsMobiusPos (θ_s • (circleParam φ).val))
        (((4 * Real.pi * θ_s / (1 + θ_s) ^ 2 : ℝ) : ℂ)) 0 := by
      refine ((h1.div h2 hne).congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv ?_
      · dsimp only [Pi.div_apply]; rw [three_mul_fsMobiusPos, Complex.real_smul]
      · rw [circleParam_zero, htc2pi, show (1 : unitCircle).val = (1 : ℂ) from rfl]
        push_cast
        have hnum : Complex.I * -((θ_s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (1 + (θ_s : ℂ) * 1) -
            Complex.I * (1 - (θ_s : ℂ) * 1) * ((θ_s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
            4 * (Real.pi : ℂ) * (θ_s : ℂ) := by
          linear_combination -(4 : ℂ) * (Real.pi : ℂ) * (θ_s : ℂ) * Complex.I_sq
        have hden : ((1 : ℂ) + (θ_s : ℂ) * 1) ^ 2 = (1 + (θ_s : ℂ)) ^ 2 := by ring
        rw [hnum, hden]
    have hd1 : HasDerivAt (fun φ : ℝ => l.chart (circleParam φ, circleParam θ_s))
        (((4 * Real.pi * θ_s / (3 * (1 + θ_s) ^ 2) : ℝ) : ℂ)) 0 := by
      refine ((hd3.div_const (3 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun φ => ?_)).congr_deriv ?_
      · rw [hθs_eq (circleParam φ)]; ring
      · have h1 : (1 : ℂ) + (θ_s : ℂ) ≠ 0 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith [hθs_mem.1]
        push_cast; field_simp [h1]
    have hdre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd1
    change a θ_s > 0
    have ha_val : a θ_s = 4 * Real.pi * θ_s / (3 * (1 + θ_s) ^ 2) := by
      have := hdre.deriv
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using this
    rw [ha_val]
    have hθs0 := hθs_mem.1
    positivity
  obtain ⟨θ_s, hθs_m, hθs_pos⟩ := hex_pos
  set θ := argumentLift 0 v
  have hθ_m : θ ∈ Ioo (0 : ℝ) 1 := by
    have hv' : v ≠ circleParam 0 := by simpa using hv
    simpa only [zero_add] using argumentLift_gt hv'
  have hv_eq : circleParam θ = v := circleParam_argumentLift 0 v
  rw [← hv_eq]
  change 0 < a θ
  by_contra hle; push Not at hle
  have hneg : a θ < 0 := lt_of_le_of_ne hle (ha_ne θ hθ_m)
  rcases le_or_gt θ_s θ with hord | hord
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hord
      (ha_cont.mono (Icc_subset_Ioo hθs_m.1 hθ_m.2)) ⟨hneg.le, hθs_pos.le⟩
    exact ha_ne c ⟨hθs_m.1.trans_le hc.1, hc.2.trans_lt hθ_m.2⟩ hc0
  · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hord.le
      (ha_cont.mono (Icc_subset_Ioo hθ_m.1 hθs_m.2)) ⟨hneg.le, hθs_pos.le⟩
    exact ha_ne c ⟨hθ_m.1.trans_le hc.1, hc.2.trans_lt hθs_m.2⟩ hc0

end OuterSlitDerivative

/-! ## Section 2 — Unscaled Rounded Teardrop Loop & Collar-Blended Disk -/

section UnscaledTeardrop

/-- Unscaled rounded teardrop boundary loop `unitCircle → ℂ` in centered `fsKinkTeardropPlane`
coordinates `w = (Re z₂ - 3/4) + i Im z₁`. -/
def fsTeardropLoop (l : SlitCompactification) (σ : Bool) (t : ℝ) (v : unitCircle) : ℂ :=
  let s := argumentLift (-1 / 2) v
  if |s| ≤ 2 * t then
    fsFromTeardropPlane (fsKinkSymChart σ (fsResCyl t (1, s)))
  else
    fsFromTeardropPlane (OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v)))

set_option maxHeartbeats 0 in
/-- Exact unscaled 1-kink teardrop disk with two-sided collar agreement matching
`fsKinkSymChart σ ∘ fsThickRes t`, 3-way interior disjointness, and strict box bounds. -/
theorem fs_exists_singleKink_teardrop (σ : Bool) {l : SlitCompactification} {r : ℝ → ℝ}
    (hr_inc : ∀ x ∈ Ioo (0 : ℝ) 1, IncreasingAt r x ∧ 0 < r x)
    (hr_0 : r =ᶠ[𝓝 (0 : ℝ)] id)
    (hr_1 : r =ᶠ[𝓝 (1 : ℝ)] (fun x => (1 - x)⁻¹))
    (hseg : ∀ v : unitCircle, v ≠ 1 →
      l.chart (1, v) = toComplex 0 ((1 - r (argumentLift 0 v)) / (3 * (1 + r (argumentLift 0 v)))))
    {r_inj t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 64) (htr : 4 * t < r_inj)
    (hInj : InjOn (fsKinkSymChart σ) (ball (0 : complexTwoSpace) r_inj))
    (hr_lo : ∀ u ∈ Ioo (0 : ℝ) (3 * t), r u = u)
    (hr_hi : ∀ u ∈ Ioo (1 - 3 * t) 1, r u = (1 - u)⁻¹) :
    ∃ (d_raw : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ ε < 1 / 4 ∧
      DiffeoOn d_raw closedUnitDisk ∧
      (∀ v : unitCircle, d_raw v.val = fsTeardropLoop l σ t v) ∧
      (∀ s : ℝ, |s| ≤ 2 * t →
        fsToTeardropPlane (fsTeardropLoop l σ t (circleParam s)) =
          fsKinkSymChart σ (fsResCyl t (1, s))) ∧
      (∀ v : unitCircle, v ≠ 1 → t ≤ |argumentLift (-1 / 2) v| →
        fsToTeardropPlane (fsTeardropLoop l σ t v) =
          OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v))) ∧
      (∀ s ρ : ℝ, |s| ≤ t / 2 → |ρ - 1| ≤ ε →
        fsToTeardropPlane (d_raw (ρ • (circleParam s).val)) =
          fsKinkSymChart σ (fsThickRes t ((1, s), toComplex (-(1 - ρ)) 0))) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        let p := fsToTeardropPlane (d_raw z)
        p ∈ fsKinkTeardropInt ∧
        p ∉ range (OAIBridge.kinkCoreRaw σ) ∧
        p ∉ fsKinkSymChart σ '' (fsCapParam t '' closedUnitDisk) ∧
        p ∉ fsKinkSymChart σ '' (fsResCyl t '' closedStrip (2 * t))) ∧
      (∀ z ∈ closedUnitDisk,
        let p := fsToTeardropPlane (d_raw z)
        ‖p.1‖ < 1 / 2 ∧ 1 / 2 < p.2.re ∧ p.2.re ≤ 1 ∧ p.2.im = 0) := by
  let γ := fsTeardropLoop l σ t
  -- Basic helper: `fsKinkSymChart σ (fsResCyl t (1, s))` lies in `fsKinkTeardropPlane` for `|s| ≤ 2t`:
  have hres_plane : ∀ s : ℝ, |s| ≤ 2 * t →
      fsKinkSymChart σ (fsResCyl t (1, s)) ∈ fsKinkTeardropPlane := fun s _ => by
    rw [← fsKinkSymmetry_eq_self_iff, ← fsKinkSymChart_equivariant]
    congr 1; apply Prod.ext <;> apply Complex.ext <;> simp [fsResCyl, Complex.real_smul]
  have hres_bridge : ∀ s : ℝ, |s| ≤ 2 * t →
      fsKinkSymChart σ (fsResCyl t (1, s)) =
        (toComplex 0 (fsBridgeY ((fsSmoothAbs t s + s) / 2) ((fsSmoothAbs t s - s) / 2)),
         toComplex (fsBridgeX ((fsSmoothAbs t s + s) / 2) ((fsSmoothAbs t s - s) / 2)) 0) := fun s hs => by
    have hρ_le : fsSmoothAbs t s ≤ 3 * t := by linarith [fsSmoothAbs_upperBound ht0 (s := s)]
    have hρ_ge : |s| ≤ fsSmoothAbs t s := fsSmoothAbs_ge_abs ht0
    have hα : |(fsSmoothAbs t s + s) / 2| ≤ 1 / 4 := by
      rcases abs_le.mp hs with ⟨h1, h2⟩; rcases abs_le.mp hρ_ge with ⟨h3, h4⟩
      rw [abs_le]; constructor <;> linarith
    have hβ : |(fsSmoothAbs t s - s) / 2| ≤ 1 / 4 := by
      rcases abs_le.mp hs with ⟨h1, h2⟩; rcases abs_le.mp hρ_ge with ⟨h3, h4⟩
      rw [abs_le]; constructor <;> linarith
    have hrc : fsResCyl t (1, s) =
        ((((fsSmoothAbs t s + s) / 2 + (fsSmoothAbs t s - s) / 2 : ℝ) : ℂ),
         (((fsSmoothAbs t s + s) / 2 - (fsSmoothAbs t s - s) / 2 : ℝ) : ℂ)) := by
      apply Prod.ext <;> apply Complex.ext <;> (simp [fsResCyl, Complex.real_smul]; try ring)
    exact hrc ▸ fsKinkSymChart_bridge_formula σ hα hβ
  have houter_formula : ∀ v : unitCircle, v ≠ 1 →
      let b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v));
      -1 < b ∧ b < 1 ∧
      OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v)) =
        (toComplex 0 (fsTeardropY b), toComplex (fsTeardropX b) 0) := fun v hv => by
    have hθ : argumentLift 0 v ∈ Ioo (0 : ℝ) 1 := by
      simpa only [zero_add] using argumentLift_gt (show v ≠ circleParam 0 by simpa using hv)
    have hrp : 0 < r (argumentLift 0 v) := (hr_inc _ hθ).2
    have hden : 0 < 1 + r (argumentLift 0 v) := by linarith
    have hb1 : -1 < (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v)) :=
      (lt_div_iff₀ hden).mpr (by linarith)
    have hb2 : (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v)) < 1 :=
      (div_lt_iff₀ hden).mpr (by linarith)
    have h3l : 3 * l.chart (1, v) =
        toComplex 0 ((1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))) := by
      rw [hseg v hv]
      apply Complex.ext <;> simp
      field_simp [hden.ne']
    refine ⟨hb1, hb2, ?_⟩
    rw [h3l]
    exact fsTeardrop_eq_kinkCoreRaw σ (by nlinarith)
  -- Exact overlap agreement on `t ≤ |s| ≤ 2 * t`:
  have hoverlap : ∀ s : ℝ, t ≤ |s| → |s| ≤ 2 * t →
      fsKinkSymChart σ (fsResCyl t (1, s)) =
        OAIBridge.kinkCoreRaw σ (3 * l.chart (1, circleParam s)) := fun s hlo hhi => by
    rw [fsResCyl_of_cone ht0 hlo]
    have hne1 : circleParam s ≠ 1 := fun h => by
      rw [← circleParam_zero] at h
      have := (circleParam_eq_of_close (by
        rw [abs_lt]; constructor <;> linarith [(abs_le.mp hhi).1, (abs_le.mp hhi).2])).mp h
      rw [this, abs_zero] at hlo; linarith
    have hof := houter_formula (circleParam s) hne1
    rcases le_or_gt 0 s with hs0 | hs0
    · have hsp : 0 < s := by rw [abs_of_nonneg hs0] at hlo; linarith
      have harg : argumentLift 0 (circleParam s) = s :=
        argumentLift_circleParam ⟨hs0, by linarith [(abs_le.mp hhi).2]⟩
      have hrs : r s = s := hr_lo s ⟨hsp, by linarith [(abs_le.mp hhi).2]⟩
      rw [fsKinkSymChart_cone_pos σ 1 hs0, hof.2.2, harg, hrs]
      have hmob : 3 * fsMobiusPos (s • (1 : unitCircle).val) = toComplex 0 ((1 - s) / (1 + s)) := by
        rw [three_mul_fsMobiusPos, show (1 : unitCircle).val = (1 : ℂ) from rfl, Complex.real_smul, mul_one]
        have h1 : ((1 : ℂ) - (s : ℂ)) / ((1 : ℂ) + (s : ℂ)) = (((1 - s) / (1 + s) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [mul_div_assoc, h1]
        apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero,
          one_mul, zero_add]
      unfold fsKinkBranchPos; rw [hmob]
      have hb_sq : ((1 - s) / (1 + s)) ^ 2 ≤ 4 := by
        have hden : 0 < (1 + s) ^ 2 := by positivity
        rw [div_pow, div_le_iff₀ hden]; nlinarith
      exact fsTeardrop_eq_kinkCoreRaw σ hb_sq
    · have hsn : s < 0 := hs0
      have harg : argumentLift 0 (circleParam s) = 1 + s := by
        have hcp : circleParam (1 + s) = circleParam s := by
          rw [circleParam_add, circleParam_one, one_mul]
        rw [← hcp]
        exact argumentLift_circleParam ⟨by linarith [(abs_le.mp hhi).1], by linarith⟩
      have hrs : r (1 + s) = (-s)⁻¹ := by
        rw [hr_hi (1 + s) ⟨by linarith [(abs_le.mp hhi).1], by linarith⟩]; congr 1; ring
      have hbeq : (1 - (-s)⁻¹) / (1 + (-s)⁻¹) = (-s - 1) / (-s + 1) := by
        have hnp : -s + 1 ≠ 0 := by linarith
        have hdp : 1 + (-s)⁻¹ ≠ 0 := by
          have : 0 < (-s)⁻¹ := inv_pos.mpr (by linarith)
          linarith
        rw [div_eq_div_iff hdp hnp, inv_neg, sub_neg_eq_add, ← sub_eq_add_neg]
        field_simp [hs0.ne]
        ring
      rw [fsKinkSymChart_cone_neg σ 1 hs0.le, hof.2.2, harg, hrs, hbeq]
      have hmob : 3 * fsMobiusNeg ((-s) • (1 : unitCircle).val) = toComplex 0 ((-s - 1) / (-s + 1)) := by
        rw [three_mul_fsMobiusNeg, show (1 : unitCircle).val = (1 : ℂ) from rfl, Complex.real_smul,
          mul_one, Complex.conj_ofReal]
        have h1 : (((-s : ℝ) : ℂ) - 1) / (((-s : ℝ) : ℂ) + 1) = (((-s - 1) / (-s + 1) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [mul_div_assoc, h1]
        apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, toComplex_re, toComplex_im, zero_mul, sub_zero,
          one_mul, zero_add]
      unfold fsKinkBranchNeg; rw [hmob]
      have hb_sq : ((-s - 1) / (-s + 1)) ^ 2 ≤ 4 := by
        have hden : 0 < (-s + 1) ^ 2 := sq_pos_of_pos (by linarith)
        rw [div_pow, div_le_iff₀ hden]; nlinarith
      exact fsTeardrop_eq_kinkCoreRaw σ hb_sq
  have hγ_neck : ∀ s : ℝ, |s| ≤ 2 * t →
      fsToTeardropPlane (γ (circleParam s)) = fsKinkSymChart σ (fsResCyl t (1, s)) := fun s hs => by
    have harg : argumentLift (-1 / 2) (circleParam s) = s :=
      argumentLift_circleParam ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
    dsimp only [γ, fsTeardropLoop]
    rw [harg, ite_eq_left hs]
    exact fsToTeardropPlane_right (hres_plane s hs)
  have hγ_outer : ∀ v : unitCircle, v ≠ 1 → t ≤ |argumentLift (-1 / 2) v| →
      fsToTeardropPlane (γ v) = OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v)) := fun v hv hlo => by
    have hpl : OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v)) ∈ fsKinkTeardropPlane := by
      rw [(houter_formula v hv).2.2]; exact ⟨by simp, by simp⟩
    dsimp only [γ, fsTeardropLoop]
    by_cases hhi : |argumentLift (-1 / 2) v| ≤ 2 * t
    · rw [ite_eq_left hhi, fsToTeardropPlane_right (hres_plane _ hhi),
        hoverlap _ hlo hhi, circleParam_argumentLift]
    · rw [ite_eq_right hhi, fsToTeardropPlane_right hpl]
  -- Smoothness of `γ` everywhere on `unitCircle`:
  have hγ_sm : ∀ v : unitCircle, SmoothAt γ v := fun v => by
    set s := argumentLift (-1 / 2) v
    by_cases hlt : |s| < 2 * t
    · have hav : v ≠ circleParam (-1 / 2) := fun h => by
        have hs' : s = -1 / 2 := by
          dsimp only [s]; rw [h]; exact argumentLift_circleParam ⟨le_rfl, by norm_num⟩
        rw [hs'] at hlt; norm_num at hlt; linarith
      have harg_sm := (localDiffeoAt_argumentLift hav).smoothAt
      have hfn_sm : SmoothAt (fun w : unitCircle =>
          fsFromTeardropPlane (fsKinkSymChart σ (fsResCyl t (1, argumentLift (-1 / 2) w)))) v := by
        have hrc_sm : SmoothAt (fun w : unitCircle => fsResCyl t (1, argumentLift (-1 / 2) w)) v := by
          have hs_sm : SmoothAt (fun w : unitCircle => fsSmoothAbs t (argumentLift (-1 / 2) w)) v :=
            harg_sm.thenComp (SmoothAt.of_contDiff (contDiff_fsSmoothAbs t))
          exact (hs_sm.smul (SmoothAt.const v (1 : ℂ))).mk (harg_sm.smul (SmoothAt.const v (1 : ℂ)))
        have hch_sm : SmoothAt (fsKinkSymChart σ) (fsResCyl t (1, s)) := by
          have hnm : ‖fsResCyl t (1, s)‖ < 1 / 4 := by
            have := norm_fsResCyl_le ht0 (1, s); dsimp only at this; linarith
          exact smoothAt_iff.mpr (Filter.eventually_of_mem
            (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hnm))
            fun q hq => (contDiffOn_fsKinkSymChart σ).contDiffAt (isOpen_ball.mem_nhds hq))
        exact (hrc_sm.thenComp hch_sm).thenComp (SmoothAt.of_contDiff contDiff_fsFromTeardropPlane)
      refine hfn_sm.congrOfEqOnNhd ?_
      filter_upwards [(continuous_abs.continuousAt.comp harg_sm.continuousAt).eventually
        (Iio_mem_nhds hlt)] with w hw
      exact ite_eq_left hw.le
    · push Not at hlt
      have hv1 : v ≠ 1 := fun h => by
        have hs0 : s = 0 := by
          dsimp only [s]; rw [h, ← circleParam_zero]; exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩
        rw [hs0, abs_zero] at hlt; linarith
      have hchart_sm : SmoothAt (fun w : unitCircle => l.chart (1, w)) v :=
        ((SmoothAt.const v (1 : unitCircle)).mk (SmoothAt.id v)).thenComp
          (l.embedding.localDiffeoAt _ (fs_second_mem_slitDomain hv1)).smoothAt
      have hfn_sm : SmoothAt (fun w : unitCircle =>
          fsFromTeardropPlane (OAIBridge.kinkCoreRaw σ (3 * l.chart (1, w)))) v :=
        (((SmoothAt.const v (3 : ℂ)).mul hchart_sm).thenComp
          (SmoothAt.of_contDiff (OAIBridge.contDiff_kinkCoreRaw σ))).thenComp
          (SmoothAt.of_contDiff contDiff_fsFromTeardropPlane)
      refine hfn_sm.congrOfEqOnNhd ?_
      have hnhd : ∀ᶠ w : unitCircle in 𝓝 v, w ≠ 1 ∧ t ≤ |argumentLift (-1 / 2) w| := by
        have hne_ev := continuous_id.continuousAt.eventually_ne hv1
        rcases ne_or_eq v (circleParam (-1 / 2)) with hav | hcut
        · have hc_s := continuous_abs.continuousAt.comp (localDiffeoAt_argumentLift hav).smoothAt.continuousAt
          filter_upwards [hne_ev, hc_s.eventually (Ioi_mem_nhds (show t < |s| by linarith))] with w hw1 hw2
          exact ⟨hw1, hw2.le⟩
        · have hc_r : ContinuousAt (fun w : unitCircle => w.val.re) v :=
            Complex.continuous_re.continuousAt.comp continuous_subtype_val.continuousAt
          have hre_neg : v.val.re = -1 := by
            rw [hcut, circleParam_val]
            have : ((2 * Real.pi * (-1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
              push_cast; ring
            rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
          filter_upwards [hne_ev, hc_r.eventually (Iio_mem_nhds (show v.val.re < 0 by linarith))] with w hw1 hwr
          refine ⟨hw1, ?_⟩
          by_contra hsm; push Not at hsm
          have hval : w.val.re = Real.cos (2 * Real.pi * argumentLift (-1 / 2) w) := by
            rw [← circleParam_argumentLift (-1 / 2) w, circleParam_val]
            simpa [Complex.ofReal_mul] using
              Complex.exp_ofReal_mul_I_re (2 * Real.pi * argumentLift (-1 / 2) w)
          have hs_lo : -(1 / 64 : ℝ) < argumentLift (-1 / 2) w := by
            linarith [(abs_lt.mp hsm).1, ht]
          have hs_hi : argumentLift (-1 / 2) w < 1 / 64 := by
            linarith [(abs_lt.mp hsm).2, ht]
          have hcp := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * argumentLift (-1 / 2) w)
            ⟨by nlinarith [hs_lo, Real.pi_pos], by nlinarith [hs_hi, Real.pi_pos]⟩
          rw [hval] at hwr; linarith
      exact hnhd.mono fun w ⟨hw1, hw2⟩ => by
        rw [← fsFromTeardropPlane_left (γ w), hγ_outer w hw1 hw2]
  -- Pointwise bounds on `γ v`: `γ ∈ closure fsKinkTeardropInt`, `γ ≠ 0`, `im = 0 ⇒ re + 3/4 ≥ bridgeX(ρ₀/2, ρ₀/2)`:
  have hγ_bounds : ∀ v : unitCircle,
      1 / 2 < 3 / 4 + (γ v).re ∧ 3 / 4 + (γ v).re ≤ 1 ∧
      0 ≤ fsTeardropPoly (3 / 4 + (γ v).re) (γ v).im ∧ γ v ≠ 0 := fun v => by
    set s := argumentLift (-1 / 2) v
    by_cases hs : |s| < t
    · have hEq : fsToTeardropPlane (γ v) = fsKinkSymChart σ (fsResCyl t (1, s)) := by
        have := hγ_neck s (by linarith); rwa [circleParam_argumentLift] at this
      rw [hres_bridge s (by linarith)] at hEq
      have hgt := fsSmoothAbs_gt_abs ht0 hs
      have hle := fsSmoothAbs_le_of_abs_le ht0 hs.le
      have hαp : 0 < (fsSmoothAbs t s + s) / 2 := by
        linarith [neg_abs_le s]
      have hβp : 0 < (fsSmoothAbs t s - s) / 2 := by
        linarith [le_abs_self s]
      have hαu : (fsSmoothAbs t s + s) / 2 < 1 / 8 := by
        linarith [(abs_lt.mp hs).2]
      have hβu : (fsSmoothAbs t s - s) / 2 < 1 / 8 := by
        linarith [(abs_lt.mp hs).1]
      have hint : fsToTeardropPlane (γ v) ∈ fsKinkTeardropInt := by
        rw [hEq]; exact fsBridge_mem_teardropInt hαp hαu hβp hβu
      rw [fsToTeardropPlane_mem_int_iff] at hint
      refine ⟨hint.1, hint.2.1.le, hint.2.2.le, fun h0 => ?_⟩
      have hre : 3 / 4 + (γ v).re =
          fsBridgeX ((fsSmoothAbs t s + s) / 2) ((fsSmoothAbs t s - s) / 2) := by
        have := congrArg (fun p : complexTwoSpace => p.2.re) hEq
        simpa [fsToTeardropPlane] using this
      rw [h0, Complex.zero_re, add_zero] at hre
      set a := (fsSmoothAbs t s + s) / 2
      set b := (fsSmoothAbs t s - s) / 2
      have ha1 : a / (1 + a ^ 2) ≤ a := div_le_self hαp.le (by linarith [sq_nonneg a])
      have hb1 : b / (1 + b ^ 2) ≤ b := div_le_self hβp.le (by linarith [sq_nonneg b])
      unfold fsBridgeX at hre; dsimp only [a, b] at ha1 hb1; linarith
    · push Not at hs
      have hv1 : v ≠ 1 := fun h => by
        have : s = 0 := by dsimp only [s]; rw [h, ← circleParam_zero]; exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩
        rw [this, abs_zero] at hs; linarith
      have hof := houter_formula v hv1
      have hEq := (hγ_outer v hv1 hs).trans hof.2.2
      have hx : 3 / 4 + (γ v).re = fsTeardropX ((1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))) := by
        have := congrArg (fun p : complexTwoSpace => p.2.re) hEq; simpa [fsToTeardropPlane] using this
      have hy : (γ v).im = fsTeardropY ((1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))) := by
        have := congrArg (fun p : complexTwoSpace => p.1.im) hEq; simpa [fsToTeardropPlane] using this
      set b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))
      have hden : 0 < b ^ 2 + 1 := by positivity
      have hb2_lt : b ^ 2 < 1 := by nlinarith [hof.1, hof.2.1]
      have hx1 : 1 / 2 < fsTeardropX b := by unfold fsTeardropX; rw [div_lt_div_iff₀ (by norm_num) hden]; linarith
      have hx2 : fsTeardropX b ≤ 1 := by unfold fsTeardropX; rw [div_le_one hden]; linarith [sq_nonneg b]
      have hp0 : fsTeardropPoly (fsTeardropX b) (fsTeardropY b) = 0 := fsTeardropPoly_on_curve b
      refine ⟨hx ▸ hx1, hx ▸ hx2, by rw [hx, hy, hp0], fun h0 => ?_⟩
      rw [h0, Complex.zero_re, add_zero] at hx
      rw [h0, Complex.zero_im] at hy
      rw [← hx, ← hy] at hp0
      unfold fsTeardropPoly at hp0; norm_num at hp0
  -- Strictly positive `fsCurveWindingDeriv γ s` everywhere:
  have hγ_star : ∀ s : ℝ, 0 < fsCurveWindingDeriv γ s := fun s => by
    set s' := argumentLift (-1 / 2) (circleParam s)
    have hper : ∃ m : ℤ, s = s' + m := circleParam_eq.mp (circleParam_argumentLift (-1 / 2) (circleParam s)).symm
    obtain ⟨m, hm⟩ := hper
    have hshift : ∀ u, γ (circleParam (u + m)) = γ (circleParam u) := fun u => by
      rw [circleParam_add, circleParam_int, mul_one]
    have hw_eq : fsCurveWindingDeriv γ s = fsCurveWindingDeriv γ s' := by
      rw [hm]
      have hdr : deriv (fun u => (γ (circleParam u)).re) (s' + m) =
          deriv (fun u => (γ (circleParam u)).re) s' := by
        have hd := ((Complex.reCLM.contDiff.contDiffAt.comp _
          ((smoothAt_circleParam _).thenComp (hγ_sm _)).contDiffAt).differentiableAt (by simp)).hasDerivAt.comp s'
          ((hasDerivAt_id s').add_const (m : ℝ))
        have he : (fun u => (γ (circleParam (u + m))).re) = fun u => (γ (circleParam u)).re :=
          funext fun u => congrArg Complex.re (hshift u)
        change HasDerivAt (fun u => (γ (circleParam (u + m))).re) _ s' at hd
        rw [he, mul_one] at hd; exact hd.deriv.symm
      have hdi : deriv (fun u => (γ (circleParam u)).im) (s' + m) =
          deriv (fun u => (γ (circleParam u)).im) s' := by
        have hd := ((Complex.imCLM.contDiff.contDiffAt.comp _
          ((smoothAt_circleParam _).thenComp (hγ_sm _)).contDiffAt).differentiableAt (by simp)).hasDerivAt.comp s'
          ((hasDerivAt_id s').add_const (m : ℝ))
        have he : (fun u => (γ (circleParam (u + m))).im) = fun u => (γ (circleParam u)).im :=
          funext fun u => congrArg Complex.im (hshift u)
        change HasDerivAt (fun u => (γ (circleParam (u + m))).im) _ s' at hd
        rw [he, mul_one] at hd; exact hd.deriv.symm
      unfold fsCurveWindingDeriv; rw [hshift s', hdr, hdi]
    rw [hw_eq]
    by_cases hs : |s'| ≤ t
    · have hev : (fun u => γ (circleParam u)) =ᶠ[𝓝 s']
          fun u => toComplex
            (fsBridgeX ((fsSmoothAbs t u + u) / 2) ((fsSmoothAbs t u - u) / 2) - 3 / 4)
            (fsBridgeY ((fsSmoothAbs t u + u) / 2) ((fsSmoothAbs t u - u) / 2)) :=
        Filter.eventually_of_mem ((continuous_abs.continuousAt).eventually
          (Iio_mem_nhds (show |s'| < 2 * t by linarith))) fun u hu => by
            have := (hγ_neck u hu.le).trans (hres_bridge u hu.le)
            dsimp only
            rw [← fsFromTeardropPlane_left (γ (circleParam u)), this]
            rfl
      have hre_ev : (fun u => (γ (circleParam u)).re) =ᶠ[𝓝 s']
          fun u => fsBridgeX ((fsSmoothAbs t u + u) / 2) ((fsSmoothAbs t u - u) / 2) - 3 / 4 :=
        hev.mono fun u hu => by dsimp only at hu ⊢; rw [hu, toComplex_re]
      have him_ev : (fun u => (γ (circleParam u)).im) =ᶠ[𝓝 s']
          fun u => fsBridgeY ((fsSmoothAbs t u + u) / 2) ((fsSmoothAbs t u - u) / 2) :=
        hev.mono fun u hu => by dsimp only at hu ⊢; rw [hu, toComplex_im]
      unfold fsCurveWindingDeriv
      have hr0 : (γ (circleParam s')).re =
          fsBridgeX ((fsSmoothAbs t s' + s') / 2) ((fsSmoothAbs t s' - s') / 2) - 3 / 4 :=
        hre_ev.self_of_nhds
      have hi0 : (γ (circleParam s')).im =
          fsBridgeY ((fsSmoothAbs t s' + s') / 2) ((fsSmoothAbs t s' - s') / 2) :=
        him_ev.self_of_nhds
      rw [hr0, hi0, hre_ev.deriv_eq, him_ev.deriv_eq, deriv_sub_const]
      linarith [fsNeck_starShaped_pos ht0 ht hs]
    · push Not at hs
      have hv1 : circleParam s' ≠ 1 := fun h => by
        rw [← circleParam_zero] at h
        have := (circleParam_eq_of_close (by
          have hm' := argumentLift_mem (-1 / 2) (circleParam s)
          change s' ∈ Ico _ _ at hm'
          rw [abs_lt]; constructor <;> linarith [hm'.1, hm'.2])).mp h
        rw [this, abs_zero] at hs; linarith
      set θ := argumentLift 0 (circleParam s')
      have hθ : θ ∈ Ioo (0 : ℝ) 1 := by
        simpa only [zero_add] using argumentLift_gt (show circleParam s' ≠ circleParam 0 by simpa using hv1)
      have ⟨m2, hm2⟩ := circleParam_eq.mp (circleParam_argumentLift 0 (circleParam s')).symm
      have hev : (fun u => γ (circleParam u)) =ᶠ[𝓝 θ]
          fun u => toComplex (fsTeardropX ((1 - r u) / (1 + r u)) - 3 / 4)
            (fsTeardropY ((1 - r u) / (1 + r u))) := by
        have hopen_u : ∀ᶠ u : ℝ in 𝓝 θ, u ∈ Ioo (0 : ℝ) 1 ∧ t < |argumentLift (-1 / 2) (circleParam u)| := by
          filter_upwards [Ioo_mem_nhds hθ.1 hθ.2,
            Ioo_mem_nhds (show t < θ by
              rcases le_or_gt 0 s' with h0 | h0
              · have : θ = s' := argumentLift_circleParam ⟨h0, by
                  have := (argumentLift_mem (-1 / 2) (circleParam s)).2; change s' < _ at this; linarith⟩
                rw [this]; rwa [abs_of_nonneg h0] at hs
              · have : θ = 1 + s' := by
                  have hcp : circleParam (1 + s') = circleParam s' := by rw [circleParam_add, circleParam_one, one_mul]
                  dsimp only [θ]; rw [← hcp]; exact argumentLift_circleParam ⟨by
                    have := (argumentLift_mem (-1 / 2) (circleParam s)).1; change _ ≤ s' at this; linarith, by linarith⟩
                have := (argumentLift_mem (-1 / 2) (circleParam s)).1; change _ ≤ s' at this; linarith)
              (show θ < 1 - t by
                rcases le_or_gt 0 s' with h0 | h0
                · have : θ = s' := argumentLift_circleParam ⟨h0, by
                    have := (argumentLift_mem (-1 / 2) (circleParam s)).2; change s' < _ at this; linarith⟩
                  have := (argumentLift_mem (-1 / 2) (circleParam s)).2; change s' < _ at this; linarith
                · have : θ = 1 + s' := by
                    have hcp : circleParam (1 + s') = circleParam s' := by rw [circleParam_add, circleParam_one, one_mul]
                    dsimp only [θ]; rw [← hcp]; exact argumentLift_circleParam ⟨by
                      have := (argumentLift_mem (-1 / 2) (circleParam s)).1; change _ ≤ s' at this; linarith, by linarith⟩
                  rw [this]; rw [abs_of_neg h0] at hs; linarith)] with u hu1 hu2
          refine ⟨hu1, ?_⟩
          by_cases hu_half : u < 1 / 2
          · rw [argumentLift_circleParam ⟨by linarith [hu1.1], by linarith⟩, abs_of_pos hu1.1]; exact hu2.1
          · push Not at hu_half
            have hcp : circleParam (u - 1) = circleParam u := by
              rw [sub_eq_add_neg, circleParam_add, circleParam_neg, circleParam_one, inv_one, mul_one]
            rw [← hcp, argumentLift_circleParam ⟨by linarith, by linarith [hu1.2]⟩,
              abs_of_neg (by linarith [hu1.2])]
            linarith [hu2.2]
        exact hopen_u.mono fun u ⟨hu1, hu2⟩ => by
          have hne : circleParam u ≠ 1 := fun h => by
            rw [← circleParam_zero] at h
            have := (circleParam_eq_of_close (by rw [abs_lt]; constructor <;> linarith [hu1.1, hu1.2])).mp h
            linarith [hu1.1]
          have hEq := (hγ_outer (circleParam u) hne hu2.le).trans (houter_formula (circleParam u) hne).2.2
          rw [argumentLift_circleParam ⟨hu1.1.le, by linarith [hu1.2]⟩] at hEq
          dsimp only; rw [← fsFromTeardropPlane_left (γ (circleParam u)), hEq]; rfl
      have hw_eq2 : fsCurveWindingDeriv γ s' = fsCurveWindingDeriv γ θ := by
        rw [hm2]
        have hsh : ∀ u, γ (circleParam (u + m2)) = γ (circleParam u) := fun u => by
          rw [circleParam_add, circleParam_int, mul_one]
        have hdr : deriv (fun u => (γ (circleParam u)).re) (θ + m2) = deriv (fun u => (γ (circleParam u)).re) θ := by
          have hd := ((Complex.reCLM.contDiff.contDiffAt.comp _
            ((smoothAt_circleParam _).thenComp (hγ_sm _)).contDiffAt).differentiableAt (by simp)).hasDerivAt.comp θ
            ((hasDerivAt_id θ).add_const (m2 : ℝ))
          have he : (fun u => (γ (circleParam (u + m2))).re) = fun u => (γ (circleParam u)).re :=
            funext fun u => congrArg Complex.re (hsh u)
          change HasDerivAt (fun u => (γ (circleParam (u + m2))).re) _ θ at hd
          rw [he, mul_one] at hd; exact hd.deriv.symm
        have hdi : deriv (fun u => (γ (circleParam u)).im) (θ + m2) = deriv (fun u => (γ (circleParam u)).im) θ := by
          have hd := ((Complex.imCLM.contDiff.contDiffAt.comp _
            ((smoothAt_circleParam _).thenComp (hγ_sm _)).contDiffAt).differentiableAt (by simp)).hasDerivAt.comp θ
            ((hasDerivAt_id θ).add_const (m2 : ℝ))
          have he : (fun u => (γ (circleParam (u + m2))).im) = fun u => (γ (circleParam u)).im :=
            funext fun u => congrArg Complex.im (hsh u)
          change HasDerivAt (fun u => (γ (circleParam (u + m2))).im) _ θ at hd
          rw [he, mul_one] at hd; exact hd.deriv.symm
        unfold fsCurveWindingDeriv; rw [hsh θ, hdr, hdi]
      rw [hw_eq2]
      have ⟨hr_i, hr_p⟩ := hr_inc θ hθ
      have hr_d : HasDerivAt r (deriv r θ) θ :=
        (hr_i.smoothAt.contDiffAt.differentiableAt (by simp)).hasDerivAt
      have hr_dp : 0 < deriv r θ := hr_i.deriv_pos
      have hb_d : HasDerivAt (fun u => (1 - r u) / (1 + r u))
          (-2 * deriv r θ / (1 + r θ) ^ 2) θ :=
        ((hr_d.const_sub 1).div (hr_d.const_add 1) (by linarith)).congr_deriv (by ring)
      set b := (1 - r θ) / (1 + r θ)
      set b' := -2 * deriv r θ / (1 + r θ) ^ 2
      have hb'_neg : b' < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      have hX_d : HasDerivAt (fun u => (γ (circleParam u)).re)
          ((-2 * b / (b ^ 2 + 1) ^ 2) * b') θ :=
        (((hasDerivAt_fsTeardropX b).sub_const (3 / 4)).comp θ hb_d).congr_of_eventuallyEq
          (hev.mono fun u hu => by dsimp only [Function.comp_apply] at hu ⊢; rw [hu, toComplex_re])
      have hY_d : HasDerivAt (fun u => (γ (circleParam u)).im)
          (((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) * b') θ :=
        ((hasDerivAt_fsTeardropY b).comp θ hb_d).congr_of_eventuallyEq
          (hev.mono fun u hu => by dsimp only [Function.comp_apply] at hu ⊢; rw [hu, toComplex_im])
      have hre0 : (γ (circleParam θ)).re = fsTeardropX b - 3 / 4 := by
        have hs' := hev.self_of_nhds; dsimp only at hs'; rw [hs', toComplex_re]
      have him0 : (γ (circleParam θ)).im = fsTeardropY b := by
        have hs' := hev.self_of_nhds; dsimp only at hs'; rw [hs', toComplex_im]
      unfold fsCurveWindingDeriv
      rw [hre0, him0, hX_d.deriv, hY_d.deriv]
      have hfac : (fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2 * b') -
          fsTeardropY b * (-2 * b / (b ^ 2 + 1) ^ 2 * b') =
          b' * ((fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) -
                fsTeardropY b * (-2 * b / (b ^ 2 + 1) ^ 2)) := by ring
      rw [hfac]
      exact mul_pos_of_neg_of_neg hb'_neg (fsTeardrop_starShaped_neg b)
  -- Unique positive-real crossing `v₀` (at the unique `θ₀ ∈ (0, 1)` with `r θ₀ = 1`):
  have hr_mono : StrictMonoOn r (Ioo (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (hr_inc x hx).1.smoothAt.continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Ioo] at hx; exact (hr_inc x hx).1.deriv_pos)
  have hex_θ0 : ∃ θ₀ ∈ Ioo (0 : ℝ) 1, r θ₀ = 1 := by
    have hlo_ex : ∃ a ∈ Ioo (0 : ℝ) 1, r a ≤ 1 := by
      have h0 : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo (0 : ℝ) 1 ∧ r a ≤ 1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
          nhdsWithin_le_nhds hr_0] with a ha0 ha1 hae
        have hlt : a < 1 / 2 := ha1
        exact ⟨⟨ha0, by linarith⟩, by rw [hae]; change a ≤ 1; linarith⟩
      exact h0.exists
    have hhi_ex : ∃ b ∈ Ioo (0 : ℝ) 1, 1 ≤ r b := by
      have h1 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ r b := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
          nhdsWithin_le_nhds hr_1] with b hb1 hb0 hbe
        have hlt : b < 1 := hb1
        have hgt : 1 / 2 < b := hb0
        exact ⟨⟨by linarith, hlt⟩, by rw [hbe]; exact (one_le_inv₀ (by linarith)).mpr (by linarith)⟩
      exact h1.exists
    obtain ⟨a, ha, hra⟩ := hlo_ex
    obtain ⟨b, hb, hrb⟩ := hhi_ex
    rcases le_or_gt a b with hab | hab
    · obtain ⟨c, hc, hrc⟩ := intermediate_value_Icc hab
        (fun x hx => (hr_inc x ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩).1.smoothAt.continuousAt.continuousWithinAt)
        ⟨hra, hrb⟩
      exact ⟨c, ⟨ha.1.trans_le hc.1, hc.2.trans_lt hb.2⟩, hrc⟩
    · have := hr_mono hb ha hab; linarith
  obtain ⟨θ₀, hθ0_m, hθ0_eq⟩ := hex_θ0
  have hθ0_far : t < |argumentLift (-1 / 2) (circleParam θ₀)| := by
    have hlo_not : ¬θ₀ < 3 * t := fun h => by
      have := hr_lo θ₀ ⟨hθ0_m.1, h⟩; linarith
    have hhi_not : ¬1 - 3 * t < θ₀ := fun h => by
      have := hr_hi θ₀ ⟨h, hθ0_m.2⟩
      have h1 : 1 - θ₀ < 3 * t := by linarith
      have : (1 : ℝ) < (1 - θ₀)⁻¹ := (one_lt_inv₀ (by linarith [hθ0_m.2])).mpr (by linarith)
      linarith
    push Not at hlo_not hhi_not
    by_cases hh : θ₀ < 1 / 2
    · rw [argumentLift_circleParam ⟨by linarith [hθ0_m.1], by linarith⟩, abs_of_pos hθ0_m.1]; linarith
    · push Not at hh
      have hcp : circleParam (θ₀ - 1) = circleParam θ₀ := by
        rw [sub_eq_add_neg, circleParam_add, circleParam_neg, circleParam_one, inv_one, mul_one]
      rw [← hcp, argumentLift_circleParam ⟨by linarith, by linarith [hθ0_m.2]⟩, abs_of_neg (by linarith)]
      linarith
  have hθ0_ne1 : circleParam θ₀ ≠ 1 := fun h => by
    rw [← circleParam_zero] at h
    have := (circleParam_eq_of_close (by rw [abs_lt]; constructor <;> linarith [hθ0_m.1, hθ0_m.2])).mp h
    linarith [hθ0_m.1]
  have hv0_val : γ (circleParam θ₀) = ((1 / 4 : ℝ) : ℂ) := by
    have hEq := (hγ_outer (circleParam θ₀) hθ0_ne1 hθ0_far.le).trans (houter_formula _ hθ0_ne1).2.2
    rw [argumentLift_circleParam ⟨hθ0_m.1.le, by linarith [hθ0_m.2]⟩, hθ0_eq] at hEq
    rw [← fsFromTeardropPlane_left (γ (circleParam θ₀)), hEq]
    apply Complex.ext <;> simp [fsFromTeardropPlane, fsTeardropX, fsTeardropY] <;> norm_num
  have hv0_dir : radialDirection (γ (circleParam θ₀)) = 1 := by
    rw [hv0_val]
    have h := radialDirection_fromPolar (q := ((1 : unitCircle), (1 / 4 : ℝ))) (by norm_num)
    simpa [fromPolar, Complex.real_smul] using h
  have huniq : ∀ v : unitCircle, radialDirection (γ v) = 1 → v = circleParam θ₀ := fun v hv => by
    have hne := (hγ_bounds v).2.2.2
    have hsc := scale_radialDirection (γ v)
    rw [hv] at hsc
    have hre_pos : 0 < (γ v).re := by
      have := congrArg Complex.re hsc.symm
      simp only [show (1 : unitCircle).val = (1 : ℂ) from rfl, Complex.real_smul, mul_one,
        Complex.ofReal_re] at this
      rw [this]; exact norm_pos_iff.mpr hne
    have him0 : (γ v).im = 0 := by
      have := congrArg Complex.im hsc.symm
      simp only [show (1 : unitCircle).val = (1 : ℂ) from rfl, Complex.real_smul, mul_one,
        Complex.ofReal_im] at this
      exact this
    set s := argumentLift (-1 / 2) v
    have hfar : t < |s| := by
      by_contra hle; push Not at hle
      have hEq : fsToTeardropPlane (γ v) = fsKinkSymChart σ (fsResCyl t (1, s)) := by
        have := hγ_neck s (by linarith); rwa [circleParam_argumentLift] at this
      rw [hres_bridge s (by linarith)] at hEq
      have hre : 3 / 4 + (γ v).re = fsBridgeX ((fsSmoothAbs t s + s) / 2) ((fsSmoothAbs t s - s) / 2) := by
        have := congrArg (fun p : complexTwoSpace => p.2.re) hEq; simpa [fsToTeardropPlane] using this
      have hρle := fsSmoothAbs_le_of_abs_le ht0 hle
      have hρge := fsSmoothAbs_ge_abs ht0 (s := s)
      set a := (fsSmoothAbs t s + s) / 2
      set b := (fsSmoothAbs t s - s) / 2
      have ha0 : 0 ≤ a := by dsimp only [a]; linarith [(abs_le.mp hρge).1]
      have hb0 : 0 ≤ b := by dsimp only [b]; linarith [(abs_le.mp hρge).2]
      have h1 : a / (1 + a ^ 2) ≤ a := div_le_self ha0 (by linarith [sq_nonneg a])
      have h2 : b / (1 + b ^ 2) ≤ b := div_le_self hb0 (by linarith [sq_nonneg b])
      unfold fsBridgeX at hre; dsimp only [a, b] at h1 h2; linarith
    have hv1 : v ≠ 1 := fun h => by
      have : s = 0 := by dsimp only [s]; rw [h, ← circleParam_zero]; exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩
      rw [this, abs_zero] at hfar; linarith
    have hof := houter_formula v hv1
    have hEq := (hγ_outer v hv1 hfar.le).trans hof.2.2
    have hy : fsTeardropY ((1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))) = 0 := by
      have := congrArg (fun p : complexTwoSpace => p.1.im) hEq
      simp [fsToTeardropPlane, him0] at this; exact this.symm
    set b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))
    have hb0 : b = 0 := by
      unfold fsTeardropY at hy
      have hd : b ^ 2 + 1 ≠ 0 := by positivity
      have hm := (div_eq_zero_iff.mp hy).resolve_right hd
      rcases mul_eq_zero.mp hm with h | h
      · exact h
      · nlinarith [hof.1, hof.2.1]
    have hθv : argumentLift 0 v ∈ Ioo (0 : ℝ) 1 := by
      simpa only [zero_add] using argumentLift_gt (show v ≠ circleParam 0 by simpa using hv1)
    have hrv1 : r (argumentLift 0 v) = 1 := by
      have hd : 1 + r (argumentLift 0 v) ≠ 0 := by linarith [(hr_inc _ hθv).2]
      have := (div_eq_zero_iff.mp hb0).resolve_right hd
      linarith
    have hθeq : argumentLift 0 v = θ₀ := hr_mono.injOn hθv hθ0_m (hrv1.trans hθ0_eq.symm)
    rw [← circleParam_argumentLift 0 v, hθeq]
  -- Fix minor hole inside `hγ_bounds` before calling `fs_exists_collarBlended_starDisk`!
  -- Uniform lower radius bound `r₀ > 0` by compactness of `unitCircle`:
  have hγ_cont : Continuous (fun v : unitCircle => ‖γ v‖) :=
    continuous_norm.comp (continuous_iff_continuousAt.mpr fun v => (hγ_sm v).continuousAt)
  obtain ⟨v_min, _, hvmin⟩ := isCompact_univ.exists_isMinOn ⟨1, trivial⟩ hγ_cont.continuousOn
  let r₀ := ‖γ v_min‖ / 2
  have hr₀_pos : 0 < r₀ := half_pos (norm_pos_iff.mpr (hγ_bounds v_min).2.2.2)
  have hγ_rad : ∀ v, r₀ < ‖γ v‖ := fun v => by
    have hle : ‖γ v_min‖ ≤ ‖γ v‖ := hvmin (mem_univ v)
    dsimp only [r₀]; linarith [norm_pos_iff.mpr (hγ_bounds v_min).2.2.2]
  -- Local two-sided neck collar `h_cyl (s, ρ) = fsFromTeardropPlane (fsKinkSymChart σ (fsThickRes t ((1, s), -(1 - ρ))))`:
  let h_cyl : ℝ × ℝ → ℂ := fun p =>
    fsFromTeardropPlane (fsKinkSymChart σ (fsThickRes t ((1, p.1), toComplex (-(1 - p.2)) 0)))
  have hh_plane : ∀ s ρ : ℝ,
      fsKinkSymChart σ (fsThickRes t ((1, s), toComplex (-(1 - ρ)) 0)) ∈ fsKinkTeardropPlane := fun s ρ => by
    rw [← fsKinkSymmetry_eq_self_iff, ← fsKinkSymChart_equivariant]
    congr 1; apply Prod.ext <;> apply Complex.ext <;> simp [fsThickRes, Complex.real_smul]
  have hh_sm : ∀ p : ℝ × ℝ, |p.1| ≤ t → p.2 = 1 → SmoothAt h_cyl p := fun p hp1 hp2 => by
    have htr_sm : SmoothAt (fun q : ℝ × ℝ => fsThickRes t ((1, q.1), toComplex (-(1 - q.2)) 0)) p := by
      have hf1 : SmoothAt (fun q : ℝ × ℝ => fsSmoothAbs t q.1 * (2 - q.2)) p :=
        ((SmoothAt.fst p).thenComp (SmoothAt.of_contDiff (contDiff_fsSmoothAbs t))).mul
          ((SmoothAt.const p (2 : ℝ)).sub (SmoothAt.snd p))
      exact ((hf1.smul (SmoothAt.const p (1 : ℂ))).mk
        ((SmoothAt.fst p).smul (SmoothAt.const p (1 : ℂ)))).congrOfEqOnNhd
        (Eventually.of_forall fun q => by
          change ((fsSmoothAbs t q.1 * (1 - (toComplex (-(1 - q.2)) 0).re)) • (1 : ℂ),
            toComplex q.1 (toComplex (-(1 - q.2)) 0).im * (1 : ℂ)) =
            ((fsSmoothAbs t q.1 * (2 - q.2)) • (1 : ℂ), q.1 • (1 : ℂ))
          rw [toComplex_re, toComplex_im, show 1 - -(1 - q.2) = 2 - q.2 by ring]
          refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [Complex.real_smul])
    have hnm : ‖fsThickRes t ((1, p.1), toComplex (-(1 - p.2)) 0)‖ < 1 / 4 := by
      rw [hp2, sub_self, neg_zero, show toComplex 0 0 = 0 by apply Complex.ext <;> simp]
      have h0 : fsThickRes t ((1, p.1), 0) = fsResCyl t (1, p.1) := by simp [fsThickRes, fsResCyl]
      rw [h0]; have := norm_fsResCyl_le ht0 (1, p.1); dsimp only at this; linarith
    have hch_sm : SmoothAt (fsKinkSymChart σ) (fsThickRes t ((1, p.1), toComplex (-(1 - p.2)) 0)) :=
      smoothAt_iff.mpr (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hnm))
        fun q hq => (contDiffOn_fsKinkSymChart σ).contDiffAt (isOpen_ball.mem_nhds hq))
    exact (htr_sm.thenComp hch_sm).thenComp (SmoothAt.of_contDiff contDiff_fsFromTeardropPlane)
  have hh_bdy : ∀ s : ℝ, |s| ≤ t → h_cyl (s, 1) = γ (circleParam s) := fun s hs => by
    dsimp only [h_cyl]
    rw [sub_self, neg_zero, show toComplex 0 0 = 0 by apply Complex.ext <;> simp,
      show fsThickRes t ((1, s), 0) = fsResCyl t (1, s) by simp [fsThickRes, fsResCyl],
      ← hγ_neck s (by linarith), fsFromTeardropPlane_left]
  -- Outward cross product `det(∂_ρ h_cyl(s, 1), ∂_s γ(s)) ≥ (fsSmoothAbs t s / 2) / 2 > 0` on `|s| ≤ t`:
  have hh_out : ∀ s : ℝ, |s| ≤ t →
      0 < deriv (fun ρ => (h_cyl (s, ρ)).re) 1 * deriv (fun u => (γ (circleParam u)).im) s -
          deriv (fun ρ => (h_cyl (s, ρ)).im) 1 * deriv (fun u => (γ (circleParam u)).re) s := by
    intro s hs
    have hρ_pos := fsSmoothAbs_pos ht0 (s := s)
    have hρ_le := fsSmoothAbs_le_of_abs_le ht0 hs
    have hρ_ge := fsSmoothAbs_ge_abs ht0 (s := s)
    let a := (fsSmoothAbs t s + s) / 2
    let b := (fsSmoothAbs t s - s) / 2
    have ha0 : 0 ≤ a := by dsimp only [a]; linarith [(abs_le.mp hρ_ge).1]
    have hb0 : 0 ≤ b := by dsimp only [b]; linarith [(abs_le.mp hρ_ge).2]
    have ha_le : a ≤ 1 / 64 := by dsimp only [a]; linarith [(abs_le.mp hs).2]
    have hb_le : b ≤ 1 / 64 := by dsimp only [b]; linarith [(abs_le.mp hs).1]
    let c_s := fsSmoothAbs t s / 2
    have hcs_pos : 0 < c_s := half_pos hρ_pos
    have hfX : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x / (1 + x ^ 2)) ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) u :=
      fun u => ((hasDerivAt_id u).div ((hasDerivAt_pow 2 u).const_add 1) (by positivity)).congr_deriv
        (by simp; ring)
    have hfY : ∀ u : ℝ, 1 + u ≠ 0 →
        HasDerivAt (fun x : ℝ => 2 * x * (1 - x) / ((1 + x) * (1 + x ^ 2)))
          (2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)) u :=
      fun u hu => by
        have hnum : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 - 4 * u) u :=
          (((hasDerivAt_id u).const_mul 2).mul ((hasDerivAt_id u).const_sub 1)).congr_deriv
            (by dsimp only [id_eq]; ring)
        have hden : HasDerivAt (fun x : ℝ => (1 + x) * (1 + x ^ 2)) (1 + 2 * u + 3 * u ^ 2) u :=
          (((hasDerivAt_id u).const_add 1).mul ((hasDerivAt_pow 2 u).const_add 1)).congr_deriv
            (by dsimp only [id_eq]; ring)
        have hd_ne : 1 + u ^ 2 ≠ 0 := by positivity
        exact (hnum.div hden (mul_ne_zero hu hd_ne)).congr_deriv
          (by field_simp [hu, hd_ne]; ring)
    have hα_ρ : HasDerivAt (fun ρ => (fsSmoothAbs t s * (2 - ρ) + s) / 2) (-c_s) 1 :=
      ((((((hasDerivAt_id 1).const_sub 2).const_mul (fsSmoothAbs t s)).add_const s).div_const 2)).congr_deriv
        (by dsimp only [c_s]; ring)
    have hβ_ρ : HasDerivAt (fun ρ => (fsSmoothAbs t s * (2 - ρ) - s) / 2) (-c_s) 1 :=
      ((((((hasDerivAt_id 1).const_sub 2).const_mul (fsSmoothAbs t s)).sub_const s).div_const 2)).congr_deriv
        (by dsimp only [c_s]; ring)
    have hev_ρ : ∀ᶠ ρ : ℝ in 𝓝 1,
        h_cyl (s, ρ) = toComplex
          (fsBridgeX ((fsSmoothAbs t s * (2 - ρ) + s) / 2) ((fsSmoothAbs t s * (2 - ρ) - s) / 2) - 3 / 4)
          (fsBridgeY ((fsSmoothAbs t s * (2 - ρ) + s) / 2) ((fsSmoothAbs t s * (2 - ρ) - s) / 2)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3 / 2)] with ρ hρ
      have hαb : |(fsSmoothAbs t s * (2 - ρ) + s) / 2| ≤ 1 / 4 := by
        rcases abs_le.mp hs with ⟨h1, h2⟩; rw [abs_le]; constructor <;> nlinarith [hρ.1, hρ.2]
      have hβb : |(fsSmoothAbs t s * (2 - ρ) - s) / 2| ≤ 1 / 4 := by
        rcases abs_le.mp hs with ⟨h1, h2⟩; rw [abs_le]; constructor <;> nlinarith [hρ.1, hρ.2]
      have htr : fsThickRes t ((1, s), toComplex (-(1 - ρ)) 0) =
          ((((fsSmoothAbs t s * (2 - ρ) + s) / 2 + (fsSmoothAbs t s * (2 - ρ) - s) / 2 : ℝ) : ℂ),
           (((fsSmoothAbs t s * (2 - ρ) + s) / 2 - (fsSmoothAbs t s * (2 - ρ) - s) / 2 : ℝ) : ℂ)) := by
        apply Prod.ext <;> apply Complex.ext <;> (simp [fsThickRes, Complex.real_smul]; try ring)
      dsimp only [h_cyl]; rw [htr, fsKinkSymChart_bridge_formula σ hαb hβb]; rfl
    have hα1 : (fsSmoothAbs t s * (2 - 1) + s) / 2 = a := by dsimp only [a]; ring
    have hβ1 : (fsSmoothAbs t s * (2 - 1) - s) / 2 = b := by dsimp only [b]; ring
    have hdXr : deriv (fun ρ => (h_cyl (s, ρ)).re) 1 =
        -c_s * ((1 - a ^ 2) / (1 + a ^ 2) ^ 2 + (1 - b ^ 2) / (1 + b ^ 2) ^ 2) := by
      have h1 := (((hα1 ▸ hfX a).comp 1 hα_ρ).const_add (1 / 2 : ℝ)).add ((hβ1 ▸ hfX b).comp 1 hβ_ρ)
      exact ((h1.sub_const (3 / 4 : ℝ)).congr_of_eventuallyEq
        (hev_ρ.mono fun ρ hρ => by rw [hρ, toComplex_re]; rfl)).congr_deriv (by ring) |>.deriv
    have hdYr : deriv (fun ρ => (h_cyl (s, ρ)).im) 1 =
        c_s * (2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2) -
               2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2)) := by
      have h1 := ((hβ1 ▸ hfY b (by linarith)).comp 1 hβ_ρ).sub ((hα1 ▸ hfY a (by linarith)).comp 1 hα_ρ)
      exact (h1.congr_of_eventuallyEq
        (hev_ρ.mono fun ρ hρ => by rw [hρ, toComplex_im]; rfl)).congr_deriv (by ring) |>.deriv
    have hev_s : ∀ᶠ u : ℝ in 𝓝 s,
        γ (circleParam u) = toComplex
          (fsBridgeX ((fsSmoothAbs t u + u) / 2) ((fsSmoothAbs t u - u) / 2) - 3 / 4)
          (fsBridgeY ((fsSmoothAbs t u + u) / 2) ((fsSmoothAbs t u - u) / 2)) :=
      Filter.eventually_of_mem (continuous_abs.continuousAt.eventually
        (Iio_mem_nhds (show |s| < 2 * t by linarith))) fun u hu => by
          rw [← fsFromTeardropPlane_left (γ (circleParam u)), hγ_neck u hu.le, hres_bridge u hu.le]; rfl
    have hα_s := ((hasDerivAt_fsSmoothAbs t s).add (hasDerivAt_id s)).div_const 2
    have hβ_s := ((hasDerivAt_fsSmoothAbs t s).sub (hasDerivAt_id s)).div_const 2
    set a' := (fsOddTransition t s + 1) / 2
    set b' := (fsOddTransition t s - 1) / 2
    have hfb := fsOddTransition_bounds (s := s) ht0
    have hdXs : deriv (fun u => (γ (circleParam u)).re) s =
        a' * ((1 - a ^ 2) / (1 + a ^ 2) ^ 2) + b' * ((1 - b ^ 2) / (1 + b ^ 2) ^ 2) := by
      have h1 := (((hfX a).comp s hα_s).const_add (1 / 2 : ℝ)).add ((hfX b).comp s hβ_s)
      exact ((h1.sub_const (3 / 4 : ℝ)).congr_of_eventuallyEq
        (hev_s.mono fun u hu => by rw [hu, toComplex_re]; rfl)).congr_deriv (by ring) |>.deriv
    have hdYs : deriv (fun u => (γ (circleParam u)).im) s =
        b' * (2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2)) -
        a' * (2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2)) := by
      have h1 := ((hfY b (by linarith)).comp s hβ_s).sub ((hfY a (by linarith)).comp s hα_s)
      exact (h1.congr_of_eventuallyEq
        (hev_s.mono fun u hu => by rw [hu, toComplex_im]; rfl)).congr_deriv (by ring) |>.deriv
    have hfx_b : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 64 →
        (3 / 4 : ℝ) ≤ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ∧ (1 - u ^ 2) / (1 + u ^ 2) ^ 2 ≤ 1 := fun u hu0 hu1 => by
      have hd : 0 < (1 + u ^ 2) ^ 2 := by positivity
      have hu2 : u ^ 2 ≤ 1 / 4096 := by nlinarith
      have hu4 : u ^ 4 ≤ 1 / 4096 := by nlinarith
      exact ⟨(le_div_iff₀ hd).mpr (by nlinarith), (div_le_one hd).mpr (by nlinarith)⟩
    have hfy_b : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 64 →
        (1 : ℝ) ≤ 2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) ∧
        2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2) ≤ 2 := fun u hu0 hu1 => by
      have hd : 0 < (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 := by positivity
      have hu2 : u ^ 2 ≤ u / 64 := by nlinarith
      have hu3 : u ^ 3 ≤ u / 64 := by nlinarith
      have hu4 : u ^ 4 ≤ u / 64 := by nlinarith
      have h1 : (1 + u) ^ 2 ≤ 1 + 33 / 16 * u := by nlinarith
      have h2 : (1 + u ^ 2) ^ 2 ≤ 1 + 1 / 16 * u := by nlinarith
      have hge1 : 1 ≤ (1 + u) ^ 2 * (1 + u ^ 2) ^ 2 := by
        have ha : 1 ≤ (1 + u) ^ 2 := by nlinarith
        have hb : 1 ≤ (1 + u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
        nlinarith
      exact ⟨(one_le_div hd).mpr (by nlinarith [sq_nonneg (u ^ 2)]),
             (div_le_iff₀ hd).mpr (by nlinarith)⟩
    rw [hdXr, hdYr, hdXs, hdYs]
    have hxa := hfx_b a ha0 ha_le
    have hxb := hfx_b b hb0 hb_le
    have hya := hfy_b a ha0 ha_le
    have hyb := hfy_b b hb0 hb_le
    set fxa := (1 - a ^ 2) / (1 + a ^ 2) ^ 2
    set fxb := (1 - b ^ 2) / (1 + b ^ 2) ^ 2
    set fya := 2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2)
    set fyb := 2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2)
    have ha'_nn : 0 ≤ a' := by dsimp only [a']; linarith [hfb.1]
    have ha'_le : a' ≤ 1 := by dsimp only [a']; linarith [hfb.2]
    have hb'_le : b' ≤ 0 := by dsimp only [b']; linarith [hfb.2]
    have hb'_ge : -1 ≤ b' := by dsimp only [b']; linarith [hfb.1]
    have hab' : a' - b' = 1 := by dsimp only [a', b']; ring
    clear_value fxa fxb fya fyb a' b' c_s a b
    clear hfx_b hfy_b hdXr hdYr hdXs hdYs hfX hfY hev_ρ hev_s hα_ρ hβ_ρ hα_s hβ_s hfb
    have hX'_abs : |a' * fxa + b' * fxb| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hxa.1, hxa.2, hxb.1, hxb.2]
    have hY'_le : b' * fyb - a' * fya ≤ -1 := by
      nlinarith [hya.1, hya.2, hyb.1, hyb.2]
    have hXr_le : -c_s * (fxa + fxb) ≤ -(3 / 2) * c_s := by nlinarith [hxa.1, hxb.1]
    have hYr_abs : |c_s * (fya - fyb)| ≤ c_s := by
      rw [abs_mul, abs_of_pos hcs_pos]
      have hd_abs : |fya - fyb| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hya.1, hya.2, hyb.1, hyb.2]
      nlinarith
    have ht1 : (3 / 2) * c_s ≤ (-c_s * (fxa + fxb)) * (b' * fyb - a' * fya) := by
      have hm := mul_le_mul (show (3 / 2) * c_s ≤ -(-c_s * (fxa + fxb)) by linarith)
        (show (1 : ℝ) ≤ -(b' * fyb - a' * fya) by linarith) zero_le_one (by linarith)
      rw [neg_mul_neg] at hm; linarith
    have ht2 : |(c_s * (fya - fyb)) * (a' * fxa + b' * fxb)| ≤ c_s := by
      rw [abs_mul]
      calc _ ≤ c_s * 1 := mul_le_mul hYr_abs hX'_abs (abs_nonneg _) hcs_pos.le
        _ = c_s := mul_one _
    linarith [(abs_le.mp ht2).2]
  -- Apply `fs_exists_collarBlended_starDisk` with `s_in = t / 2, s_out = t`:
  obtain ⟨d_raw, ε, hε0, hε4, hd_dif, hd_bdy, hd_ray, hd_col⟩ :=
    fs_exists_collarBlended_starDisk γ hγ_sm hr₀_pos hγ_rad hγ_star (circleParam θ₀) hv0_dir huniq
      (half_pos ht0) (half_lt_self ht0) (by linarith) h_cyl hh_sm hh_bdy hh_out
  have hθ_inj : Injective (fun v => radialDirection (γ v)) :=
    (fsStarCurve_radialDirection_diffeo γ hγ_sm (fun v => (hγ_bounds v).2.2.2)
      hγ_star (circleParam θ₀) hv0_dir huniq).bijective.1
  have hγ_im0_ge : ∀ v : unitCircle, (γ v).im = 0 →
      fsBridgeX (fsSmoothAbs t 0 / 2) (fsSmoothAbs t 0 / 2) ≤ 3 / 4 + (γ v).re := by
    intro v him0
    have hdir : radialDirection (γ v) = 1 ∨ radialDirection (γ v) = -1 := by
      have hne := (hγ_bounds v).2.2.2
      have hre_ne : (γ v).re ≠ 0 := fun h => hne (Complex.ext h him0)
      rcases lt_or_gt_of_ne hre_ne with hneg | hpos
      · right
        have heq : γ v = (-(γ v).re) • ((-1 : unitCircle).val) := by
          apply Complex.ext <;> simp [Complex.real_smul, him0]
        rw [heq]; exact radialDirection_fromPolar (q := ((-1 : unitCircle), -(γ v).re)) (by linarith)
      · left
        have heq : γ v = (γ v).re • ((1 : unitCircle).val) := by
          apply Complex.ext <;> simp [Complex.real_smul, him0]
        rw [heq]; exact radialDirection_fromPolar (q := ((1 : unitCircle), (γ v).re)) hpos
    rcases hdir with h1 | hm1
    · rw [huniq v h1, hv0_val, Complex.ofReal_re]
      have hρ0 : fsSmoothAbs t 0 ≤ t := fsSmoothAbs_le_of_abs_le ht0 (by simp [ht0.le])
      have h1' : (fsSmoothAbs t 0 / 2) / (1 + (fsSmoothAbs t 0 / 2) ^ 2) ≤ fsSmoothAbs t 0 / 2 :=
        div_le_self (by linarith [fsSmoothAbs_pos ht0 (s := 0)]) (by linarith [sq_nonneg (fsSmoothAbs t 0 / 2)])
      unfold fsBridgeX; linarith
    · have h1_dir : radialDirection (γ 1) = -1 := by
        have hEq := (hγ_neck 0 (by simp [ht0.le])).trans (hres_bridge 0 (by simp [ht0.le]))
        rw [circleParam_zero] at hEq
        have hy0 : (γ 1).im = 0 := by
          have := congrArg (fun p : complexTwoSpace => p.1.im) hEq
          simp [fsToTeardropPlane, fsBridgeY] at this; exact this
        have hxlt : (γ 1).re < 0 := by
          have := congrArg (fun p : complexTwoSpace => p.2.re) hEq
          simp [fsToTeardropPlane] at this
          have hρ0 := fsSmoothAbs_le_of_abs_le ht0 (show |(0 : ℝ)| ≤ t by simp [ht0.le])
          have h1' : (fsSmoothAbs t 0 / 2) / (1 + (fsSmoothAbs t 0 / 2) ^ 2) ≤ fsSmoothAbs t 0 / 2 :=
            div_le_self (by linarith [fsSmoothAbs_pos ht0 (s := 0)]) (by linarith [sq_nonneg (fsSmoothAbs t 0 / 2)])
          unfold fsBridgeX at this; linarith
        have heq : γ 1 = (-(γ 1).re) • ((-1 : unitCircle).val) := by
          apply Complex.ext <;> simp [Complex.real_smul, hy0]
        rw [heq]; exact radialDirection_fromPolar (q := ((-1 : unitCircle), -(γ 1).re)) (by linarith)
      have hv_eq : v = 1 := hθ_inj (hm1.trans h1_dir.symm)
      rw [hv_eq]
      have hEq := (hγ_neck 0 (by simp [ht0.le])).trans (hres_bridge 0 (by simp [ht0.le]))
      rw [circleParam_zero] at hEq
      have hx := congrArg (fun p : complexTwoSpace => p.2.re) hEq
      simp only [fsToTeardropPlane, toComplex_re, add_zero, sub_zero] at hx
      linarith
  have hpoly_box : ∀ x y : ℝ, 1 / 2 < x → x ≤ 1 → 0 ≤ fsTeardropPoly x y → |y| < 1 / 2 := fun x y hx1 _ hp => by
    unfold fsTeardropPoly at hp
    have h4 : (1 - x) * (2 * x - 1) ^ 2 < (1 / 4) * x := by
      have hmax : (1 - x) * (2 * x - 1) ^ 2 ≤ 2 / 27 := by
        have hid : 2 / 27 - (1 - x) * (2 * x - 1) ^ 2 = (6 * x - 5) ^ 2 * (3 * x - 1) / 27 := by ring
        have hnn : 0 ≤ (6 * x - 5) ^ 2 * (3 * x - 1) / 27 :=
          div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
        linarith
      linarith
    have hy2 : y ^ 2 < 1 / 4 := by nlinarith
    rw [abs_lt]; constructor <;> nlinarith
  refine ⟨d_raw, ε, hε0, hε4, hd_dif, hd_bdy, hγ_neck, hγ_outer, ?_, ?_, ?_⟩
  · intro s ρ hs hρ
    rw [hd_col s ρ hs hρ]
    exact fsToTeardropPlane_right (hh_plane s ρ)
  · intro z hz
    obtain ⟨c, v, hc0, hc1, hdz⟩ := hd_ray z hz
    rw [hdz]
    exact fsRoundedTeardrop_ray_disjoint_all σ ht0 ht htr hInj
      (fun w => (hγ_bounds w).2.2.2) hθ_inj
      (fun s hs => hγ_neck s (by linarith))
      (fun w => ⟨(hγ_bounds w).1, (hγ_bounds w).2.1, (hγ_bounds w).2.2.1⟩)
      hγ_im0_ge hc0 hc1 v
  · intro z hz
    rcases (mem_closedUnitDisk_iff.mp hz).eq_or_lt with h1 | hlt
    · let v : unitCircle := ⟨z, mem_sphere_zero_iff_norm.mpr h1⟩
      have hdz : d_raw z = γ v := hd_bdy v
      have hb := hγ_bounds v
      have hy := hpoly_box _ _ hb.1 hb.2.1 hb.2.2.1
      rw [hdz]; dsimp only [fsToTeardropPlane]
      refine ⟨?_, by simpa using hb.1, by simpa using hb.2.1, by simp⟩
      have hnm : ‖toComplex 0 (γ v).im‖ = |(γ v).im| := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          toComplex_re, toComplex_im, zero_mul, zero_add, ← sq, Real.sqrt_sq_eq_abs]
      rwa [hnm]
    · obtain ⟨c, v, hc0, hc1, hdz⟩ := hd_ray z (mem_ball_zero_iff.mpr hlt)
      have hint := (fsRoundedTeardrop_ray_disjoint_all σ ht0 ht htr hInj
        (fun w => (hγ_bounds w).2.2.2) hθ_inj
        (fun s hs => hγ_neck s (by linarith))
        (fun w => ⟨(hγ_bounds w).1, (hγ_bounds w).2.1, (hγ_bounds w).2.2.1⟩)
        hγ_im0_ge hc0 hc1 v).1
      rw [← hdz, fsToTeardropPlane_mem_int_iff] at hint
      have hy := hpoly_box _ _ hint.1 hint.2.1.le hint.2.2.le
      dsimp only [fsToTeardropPlane]
      refine ⟨?_, by simpa using hint.1, by simpa using hint.2.1.le, by simp⟩
      have hnm : ‖toComplex 0 (d_raw z).im‖ = |(d_raw z).im| := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          toComplex_re, toComplex_im, zero_mul, zero_add, ← sq, Real.sqrt_sq_eq_abs]
      rwa [hnm]

end UnscaledTeardrop

#print axioms fs_teardropSlit_u_deriv_re_pos
#print axioms fs_exists_singleKink_teardrop

end Poincare4DModern.Core
