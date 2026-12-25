import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_04B1_RadialShiftDiffeo4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_FramedSurfaceCharts4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Stage-2 Immersed Dual Sphere Preparation (Part 2A1)
(`OAI_SwarmP1BDirect_Step3_UniDrv_02A1_DualSpherePrep4D`)

Pure `SmoothCap4D`-only geometric foundations (ZERO `CInfFramedSphere`, ZERO `π₂(M)` assumption!)
for paired sign-preserving tubing into a single balanced Stage-2 immersed dual 2-sphere
`S : P1BStep3Stage2DualSphere T6 dec i₁`:
1. **`p1bStep3_uniDrv_Dcz_orientation_sign`**: Elementary boundary-derivative + punctured-disc
   connectedness proof that ANY `D_cz : SmoothCap4D (b_m.flipU flip_b)` sharing
   `range D_cz.disc.core = range D_contr.disc.core` has exact pointwise orientation sign
   `(if flip_b then -1 else 1)` relative to `D_contr` at every simple interior point.
2. **`p1bStep3_uniDrv_stage2Dual_F_patch_sign`**: Exact constant orientation sign `σ_F ∈ {1, -1}`
   relating `manifoldTransverseSign4D` with `S.F_patch` to `p1bStep2_surfaceOrientedSign4D` on
   `(dec.r₂ i₁).surface` across all `x ∈ OpenD2` (for `z_patch x ∈ remainingPlane (closedDisk (3 / 4))`).
3. **`FramedDiskBoundary.shiftNormal` & `SmoothCap4D.shiftNormal`**: Explicit normal-fiber shift
   `(u, v) ↦ (u, w + ρ • v)` preserving shared boundary `b_m.shiftNormal` definitionally!
4. **`p1bStep3_uniDrv_constShift_stability_disc` & `p1bStep3_uniDrv_constShift_stability_self_and_cross`**:
   Global compact transverse stability under constant normal shifts `(u, w₁), (v, w₂)`, proving
   exact sign-preserving bijections for `C ∩ M(w)`, `C ∩ Δ(w)`, `F_patch ∩ M(w)`, `DP(Δ(w))`,
   and `Δ(w₁) ∩ Δ(w₂)` (for `w₁ ≠ w₂`).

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

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Punctured Open Disc Connectedness & `D_cz` Orientation Sign -/

section DczOrientationSign

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Removing any finite set from `OpenD2 ⊂ Euc 2` leaves a preconnected open set. -/
lemma p1bStep3_uniDrv_openD2_sdiff_finite_isPreconnected {F : Set Euc2} (hF : F.Finite) :
    IsPreconnected (OpenD2 \ F) := by
  classical
  let c : ℝ → Euc2 := fun t => WithLp.toLp 2 ![t, t ^ 2]
  have hc_mem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), c t ∈ OpenD2 := fun t ht => by
    rw [OpenD2, mem_ball_zero_iff]
    have hsq : ‖c t‖ ^ 2 < 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq1 : t ^ 2 < 1 / 4 := by nlinarith [ht.1, ht.2]
      nlinarith [hsq1, sq_nonneg t]
    nlinarith [norm_nonneg (c t)]
  have hc_inj : Injective c := fun t₁ t₂ hEq => by
    simpa [c] using congrArg (fun v : Euc2 => v 0) hEq
  have hline_fin : ∀ (p q : Euc2), p ≠ q →
      {t : ℝ | ∃ s : ℝ, c t = p + s • (q - p)}.Finite := fun p q hne => by
    by_contra hinf
    have hinf' : {t : ℝ | ∃ s : ℝ, c t = p + s • (q - p)}.Infinite := hinf
    obtain ⟨t₁, ht₁⟩ := hinf'.nonempty
    obtain ⟨t₂, ht₂, h₂₁⟩ := (hinf'.sdiff (finite_singleton t₁)).nonempty
    obtain ⟨t₃, ht₃, h₃₁₂⟩ := (hinf'.sdiff ((finite_singleton t₁).union (finite_singleton t₂))).nonempty
    have hne12 : t₂ ≠ t₁ := h₂₁
    have hne13 : t₃ ≠ t₁ := fun h => h₃₁₂ (Or.inl h)
    have hne23 : t₃ ≠ t₂ := fun h => h₃₁₂ (Or.inr h)
    obtain ⟨s₁, hs₁⟩ := ht₁
    obtain ⟨s₂, hs₂⟩ := ht₂
    obtain ⟨s₃, hs₃⟩ := ht₃
    have h0 (t s : ℝ) (h : c t = p + s • (q - p)) : t = p 0 + s * (q 0 - p 0) := by
      have := congrArg (fun v : Euc2 => v 0) h; simpa [c] using this
    have h1 (t s : ℝ) (h : c t = p + s • (q - p)) : t ^ 2 = p 1 + s * (q 1 - p 1) := by
      have := congrArg (fun v : Euc2 => v 1) h; simpa [c] using this
    have h10 := h0 t₁ s₁ hs₁; have h20 := h0 t₂ s₂ hs₂; have h30 := h0 t₃ s₃ hs₃
    have h11 := h1 t₁ s₁ hs₁; have h21 := h1 t₂ s₂ hs₂; have h31 := h1 t₃ s₃ hs₃
    by_cases hq0 : q 0 - p 0 = 0
    · rw [hq0, mul_zero, add_zero] at h10 h20
      exact hne12 (h20.trans h10.symm)
    · have h12_eq : (t₂ - t₁) * (q 1 - p 1) = (t₂ ^ 2 - t₁ ^ 2) * (q 0 - p 0) := by
        have hd0 : t₂ - t₁ = (s₂ - s₁) * (q 0 - p 0) := by linarith
        have hd1 : t₂ ^ 2 - t₁ ^ 2 = (s₂ - s₁) * (q 1 - p 1) := by linarith
        rw [hd0, hd1]; ring
      have h13_eq : (t₃ - t₁) * (q 1 - p 1) = (t₃ ^ 2 - t₁ ^ 2) * (q 0 - p 0) := by
        have hd0 : t₃ - t₁ = (s₃ - s₁) * (q 0 - p 0) := by linarith
        have hd1 : t₃ ^ 2 - t₁ ^ 2 = (s₃ - s₁) * (q 1 - p 1) := by linarith
        rw [hd0, hd1]; ring
      have h2f : t₂ ^ 2 - t₁ ^ 2 = (t₂ - t₁) * (t₂ + t₁) := by ring
      have h3f : t₃ ^ 2 - t₁ ^ 2 = (t₃ - t₁) * (t₃ + t₁) := by ring
      rw [h2f] at h12_eq; rw [h3f] at h13_eq
      have h2' : q 1 - p 1 = (t₂ + t₁) * (q 0 - p 0) :=
        mul_left_cancel₀ (sub_ne_zero.mpr hne12) (by linarith)
      have h3' : q 1 - p 1 = (t₃ + t₁) * (q 0 - p 0) :=
        mul_left_cancel₀ (sub_ne_zero.mpr hne13) (by linarith)
      have hsum : t₂ + t₁ = t₃ + t₁ := mul_right_cancel₀ hq0 (h2'.symm.trans h3')
      exact hne23 (by linarith)
  refine isPreconnected_iff_subset_of_disjoint_closed.mpr fun U V hU hV hsub hdisj => ?_
  by_contra hnot
  push Not at hnot
  obtain ⟨hnotU, hnotV⟩ := hnot
  obtain ⟨a, ha, haU⟩ := not_subset.mp hnotU
  obtain ⟨b, hb, hbV⟩ := not_subset.mp hnotV
  let Bad : Set ℝ :=
    (c ⁻¹' F) ∪ (⋃ f ∈ F, {t : ℝ | ∃ s : ℝ, c t = a + s • (f - a)}) ∪
      (⋃ f ∈ F, {t : ℝ | ∃ s : ℝ, c t = b + s • (f - b)})
  have hBad_fin : Bad.Finite :=
    ((hF.preimage hc_inj.injOn).union
      (hF.biUnion fun f hf => hline_fin a f (fun h => ha.2 (h ▸ hf)))).union
      (hF.biUnion fun f hf => hline_fin b f (fun h => hb.2 (h ▸ hf)))
  obtain ⟨t, ht_ioo, ht_nBad⟩ := ((Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).sdiff hBad_fin).nonempty
  have hseg_sub (p : Euc2) (hp : p ∈ OpenD2 \ F)
      (hno : ∀ f ∈ F, ∀ s : ℝ, c t ≠ p + s • (f - p)) :
      segment ℝ p (c t) ⊆ OpenD2 \ F := by
    rintro x ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
    refine ⟨(convex_ball (0 : Euc2) 1) hp.1 (hc_mem t ht_ioo) hr₁ hr₂ hr12, fun hf => ?_⟩
    by_cases hr20 : r₂ = 0
    · have hr11 : r₁ = 1 := by linarith
      rw [hr11, hr20, one_smul, zero_smul, add_zero] at hf
      exact hp.2 hf
    · refine hno (r₁ • p + r₂ • c t) hf (r₂⁻¹) ?_
      have h1 : (r₁ • p + r₂ • c t) - p = r₂ • (c t - p) := by
        have hr1' : r₁ = 1 - r₂ := by linarith
        rw [hr1', sub_smul, one_smul, smul_sub]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ hr20, one_smul, add_sub_cancel]
  have hS1 : segment ℝ a (c t) ⊆ OpenD2 \ F := hseg_sub a ha fun f hf s hEq =>
    ht_nBad (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨f, hf, s, hEq⟩)))
  have hS2 : segment ℝ b (c t) ⊆ OpenD2 \ F := hseg_sub b hb fun f hf s hEq =>
    ht_nBad (Or.inr (mem_iUnion₂.mpr ⟨f, hf, s, hEq⟩))
  have hconn : IsPreconnected (segment ℝ a (c t) ∪ segment ℝ b (c t)) :=
    (convex_segment a (c t)).isPreconnected.union (c t) (right_mem_segment ℝ a (c t))
      (right_mem_segment ℝ b (c t)) (convex_segment b (c t)).isPreconnected
  have hsubUV : segment ℝ a (c t) ∪ segment ℝ b (c t) ⊆ U ∪ V :=
    (union_subset hS1 hS2).trans hsub
  have hdisjUV : (segment ℝ a (c t) ∪ segment ℝ b (c t)) ∩ (U ∩ V) = ∅ :=
    eq_empty_of_subset_empty ((inter_subset_inter_left _ (union_subset hS1 hS2)).trans hdisj.subset)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hU hV hsubUV hdisjUV with hU' | hV'
  · exact haU (hU' (Or.inl (left_mem_segment ℝ a (c t))))
  · exact hbV (hV' (Or.inr (left_mem_segment ℝ b (c t))))

/-- Sign constancy of `det (fderiv ℝ h u)` on a preconnected open set `U ⊆ Euc 2`. -/
private lemma det_sign_const_on_preconnected {U : Set Euc2} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {h : Euc2 → Euc2} (hh : ContDiffOn ℝ ∞ h U)
    (hbij : ∀ u ∈ U, Function.Bijective (fderiv ℝ h u))
    {u₀ : Euc2} (hu₀ : u₀ ∈ U) {s : ℤ}
    (hs : (if 0 < LinearMap.det (fderiv ℝ h u₀).toLinearMap then (1 : ℤ) else -1) = s) :
    ∀ u ∈ U, (if 0 < LinearMap.det (fderiv ℝ h u).toLinearMap then (1 : ℤ) else -1) = s := by
  have hcont_det : ContinuousOn (fun u => LinearMap.det (fderiv ℝ h u).toLinearMap) U := by
    have hfd_cont : ContinuousOn (fderiv ℝ h) U := by
      have h1 := hh.continuousOn_fderivWithin hUo.uniqueDiffOn (by simp)
      exact h1.congr fun u hu => (fderivWithin_of_isOpen hUo hu).symm
    let detFun : (Euc2 →L[ℝ] Euc2) → ℝ := fun L => LinearMap.det L.toLinearMap
    have hdet_cont : Continuous detFun := by
      have hmat : Continuous (fun L : Euc2 →L[ℝ] Euc2 =>
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hrepr : ∀ L : Euc2 →L[ℝ] Euc2,
            LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap i j =
            (L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)) i := fun L => by
          simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
        simp_rw [hrepr]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc2 _).continuous
      have hdet_eq : detFun = fun L =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap) := by
        funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
      rw [hdet_eq]; exact continuous_id.matrix_det.comp hmat
    exact hdet_cont.comp_continuousOn hfd_cont
  have hpos_open : IsOpen (U ∩ {u | 0 < LinearMap.det (fderiv ℝ h u).toLinearMap}) :=
    hcont_det.isOpen_inter_preimage hUo isOpen_Ioi
  have hneg_open : IsOpen (U ∩ {u | LinearMap.det (fderiv ℝ h u).toLinearMap < 0}) :=
    hcont_det.isOpen_inter_preimage hUo isOpen_Iio
  have hcov : U ⊆ (U ∩ {u | 0 < LinearMap.det (fderiv ℝ h u).toLinearMap}) ∪
      (U ∩ {u | LinearMap.det (fderiv ℝ h u).toLinearMap < 0}) := fun u hu => by
    rcases lt_or_gt_of_ne (det_ne_zero_of_bijective_euc2 (hbij u hu)) with hlt | hgt
    · exact Or.inr ⟨hu, hlt⟩
    · exact Or.inl ⟨hu, hgt⟩
  have hdisj : Disjoint (U ∩ {u | 0 < LinearMap.det (fderiv ℝ h u).toLinearMap})
      (U ∩ {u | LinearMap.det (fderiv ℝ h u).toLinearMap < 0}) :=
    disjoint_left.mpr fun u h1 h2 => lt_asymm (show 0 < LinearMap.det (fderiv ℝ h u).toLinearMap from h1.2) h2.2
  rcases hUc.subset_or_subset hpos_open hneg_open hdisj hcov with hP | hN
  · intro u hu
    have hu_pos : 0 < LinearMap.det (fderiv ℝ h u).toLinearMap := (hP hu).2
    have hu0_pos : 0 < LinearMap.det (fderiv ℝ h u₀).toLinearMap := (hP hu₀).2
    rw [ite_eq_left hu_pos]; rw [ite_eq_left hu0_pos] at hs; exact hs
  · intro u hu
    have hu_neg : ¬ 0 < LinearMap.det (fderiv ℝ h u).toLinearMap := not_lt.mpr (hN hu).2.le
    have hu0_neg : ¬ 0 < LinearMap.det (fderiv ℝ h u₀).toLinearMap := not_lt.mpr (hN hu₀).2.le
    rw [ite_eq_right hu_neg]; rw [ite_eq_right hu0_neg] at hs; exact hs

/-- Helper: local open partial homeomorphism with `ContDiffOn` inverse for a 4D immersion `E : Euc4 → M`. -/
private lemma local_4d_immersion_chart {E : Euc4 → M} (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    {z₀ : Euc4}
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (E z₀) ∘ E) z₀)) :
    let e := chartAt Euc4 (E z₀)
    ∃ (B : Set Euc4) (ph : OpenPartialHomeomorph Euc4 Euc4),
      IsOpen B ∧ z₀ ∈ B ∧ B ⊆ ph.source ∧
      (∀ z ∈ B, E z ∈ e.source ∧ ph z = e (E z)) ∧
      ContDiffOn ℝ ∞ ph.symm (ph '' B) ∧
      IsOpen (ph '' B) := by
  intro e
  let F : Euc4 → Euc4 := e ∘ E
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_sm.contMDiffAt
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hL_eq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := ContinuousLinearMap.ext fun _ => rfl
  have hF_hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hL_eq]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_cd.toOpenPartialHomeomorph F hF_hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_hfd (by simp)
  have hF_ev : ∀ᶠ z in 𝓝 z₀, E z ∈ e.source ∧ Function.Bijective (fderiv ℝ F z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, E z ∈ e.source :=
      (e.open_source.preimage hE_sm.continuous).mem_nhds (mem_chart_source Euc4 _)
    have hcont_fd : ContinuousAt (fderiv ℝ F) z₀ := hF_cd.continuousAt_fderiv (by simp)
    let cInv : ℝ := 1 / (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1)
    have hcInv_pos : 0 < cInv := by positivity
    have h2 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < cInv := by
      have hball : Metric.ball (fderiv ℝ F z₀) cInv ∈ 𝓝 (fderiv ℝ F z₀) := Metric.ball_mem_nhds _ hcInv_pos
      filter_upwards [hcont_fd.preimage_mem_nhds hball] with z hz
      rw [hL_eq]; exact dist_eq_norm (fderiv ℝ F z) (fderiv ℝ F z₀) ▸ Metric.mem_ball.mp hz
    filter_upwards [h1, h2] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    have hinj : Function.Injective (fderiv ℝ F z).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hv0
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv_eq : v = L.symm ((L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v) := by
        have hfz : fderiv ℝ F z v = 0 := hv
        rw [hfz, sub_zero]; exact (L.symm_apply_apply v).symm
      have hbd1 : ‖v‖ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z) v‖ := by
        calc ‖v‖ = ‖L.symm ((L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v)‖ := congrArg norm hv_eq
          _ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v‖ :=
            (L.symm : Euc4 →L[ℝ] Euc4).le_opNorm _
          _ = _ := rfl
      have hbd2 : ‖((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z) v‖ ≤
          ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ * ‖v‖ := by
        rw [norm_sub_rev]; exact ((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z).le_opNorm v
      have hprod : ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < 1 := by
        have hm := mul_le_mul_of_nonneg_left hz2.le (norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4))
        have hlt : ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * cInv < 1 := by
          dsimp only [cInv]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
        linarith
      nlinarith [norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4), hbd1, hbd2]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ev⟩ := Metric.eventually_nhds_iff.mp hF_ev
  let B : Set Euc4 := ph.source ∩ Metric.ball z₀ r₀
  have hB_open : IsOpen B := ph.open_source.inter isOpen_ball
  have hz₀_B : z₀ ∈ B := ⟨hz₀_src, mem_ball_self hr₀_pos⟩
  have hB_src : B ⊆ ph.source := inter_subset_left
  have hph_open : IsOpen (ph '' B) := ph.isOpen_image_of_subset_source hB_open hB_src
  have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm (ph '' B) := by
    intro y hy
    obtain ⟨z, hzB, rfl⟩ := hy
    have hz_ev := hr₀_ev (mem_ball.mp hzB.2)
    have hz_cd : ContDiffAt ℝ ∞ F z := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hz_ev.1)).comp z hE_sm.contMDiffAt
    let Lz : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hz_ev.2).toContinuousLinearEquiv
    have hLz_eq : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ => rfl
    have hz_hfd : HasFDerivAt ph (Lz : Euc4 →L[ℝ] Euc4) z := by
      rw [hLz_eq]; exact (hz_cd.differentiableAt (by simp)).hasFDerivAt
    have hmem_tgt : ph z ∈ ph.target := ph.map_source hzB.1
    have hinv_eq : ph.symm (ph z) = z := ph.left_inv hzB.1
    have hcd_at : ContDiffAt ℝ ∞ ph.symm (ph z) := by
      have := ph.contDiffAt_symm hmem_tgt (f₀' := Lz) (hinv_eq.symm ▸ hz_hfd) (hinv_eq.symm ▸ hz_cd)
      exact this
    exact hcd_at.contDiffWithinAt
  exact ⟨B, ph, hB_open, hz₀_B, hB_src, fun z hz => ⟨(hr₀_ev (mem_ball.mp hz.2)).1, rfl⟩,
    hph_symm_cd, hph_open⟩

set_option maxHeartbeats 2400000 in
/-- **Exact Pointwise Orientation Sign of `D_cz` (`p1bStep3_uniDrv_Dcz_orientation_sign`)**:
If `D_contr : SmoothCap4D b_m` has finite self-double points and `D_cz : SmoothCap4D (b_m.flipU flip_b)`
is triple-free with `range D_cz.disc.core = range D_contr.disc.core`, then at EVERY simple interior
point `u ∈ OpenD2` of `D_cz` matching `v ∈ ClosedD2` of `D_contr` (`D_cz.core u = D_contr.core v`
with `v` unique in `D_contr`), for ANY `α : Euc2 → M` and `x ∈ Euc2` with `α x = discCoreMap4D D_cz.disc u`,
`manifoldTransverseSign4D orient α (discCoreMap4D D_cz.disc) x u =
  (if flip_b then -1 else 1) * manifoldTransverseSign4D orient α (discCoreMap4D D_contr.disc) x v`! -/
theorem p1bStep3_uniDrv_Dcz_orientation_sign
    (orient : SmoothOrientation4D M) {K : Set M} {b_m : FramedDiskBoundary M K}
    {flip_b : Bool}
    (D_contr : SmoothCap4D b_m)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (D_cz : SmoothCap4D (b_m.flipU flip_b))
    (hCz_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_cz.disc.core x = D_cz.disc.core y → D_cz.disc.core x ≠ D_cz.disc.core z)
    (hRange_eq : range D_cz.disc.core = range D_contr.disc.core)
    {u v : ClosedD2} (hu_open : u.1 ∈ OpenD2)
    (hEq_uv : D_cz.disc.core u = D_contr.disc.core v)
    (hSimple : ∀ w : ClosedD2, D_contr.disc.core w = D_contr.disc.core v → w = v)
    {α : Euc2 → M} {x : Euc2}
    (hα_eq : α x = discCoreMap4D D_cz.disc u.1) :
    manifoldTransverseSign4D orient α (discCoreMap4D D_cz.disc) x u.1 =
      (if flip_b then (-1 : ℤ) else 1) *
        manifoldTransverseSign4D orient α (discCoreMap4D D_contr.disc) x v.1 := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Step 1: Finite bad set `BadCz ⊂ OpenD2` of points landing on `DP_img(D_contr)`.
  let DP_img : Set M := (fun p : ClosedD2 × ClosedD2 => D_contr.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}
  have hDPimg_fin : DP_img.Finite := hC_fin.image _
  have hPre_fin : ∀ m : M, (D_cz.disc.core ⁻¹' {m}).Finite := fun m => by
    by_contra hinf
    have hinf' : (D_cz.disc.core ⁻¹' {m}).Infinite := hinf
    obtain ⟨a, ha⟩ := hinf'.nonempty
    obtain ⟨b, hb, hba⟩ := (hinf'.sdiff (finite_singleton a)).nonempty
    obtain ⟨c, hc, hcab⟩ := (hinf'.sdiff ((finite_singleton a).union (finite_singleton b))).nonempty
    exact hCz_nt a b c (Ne.symm hba) (fun h => hcab (Or.inl h.symm)) (fun h => hcab (Or.inr h.symm))
      (ha.trans hb.symm) (ha.trans hc.symm)
  let BadCz : Set Euc2 := Subtype.val '' (D_cz.disc.core ⁻¹' DP_img)
  have hBadCz_fin : BadCz.Finite := by
    have hpre : (D_cz.disc.core ⁻¹' DP_img).Finite := by
      rw [show D_cz.disc.core ⁻¹' DP_img = ⋃ m ∈ DP_img, D_cz.disc.core ⁻¹' {m} by ext; simp]
      exact hDPimg_fin.biUnion fun m _ => hPre_fin m
    exact hpre.image _
  let SimpleCz : Set Euc2 := OpenD2 \ BadCz
  have hSimpleCz_open : IsOpen SimpleCz := isOpen_ball.sdiff hBadCz_fin.isClosed
  have hSimpleCz_conn : IsPreconnected SimpleCz := p1bStep3_uniDrv_openD2_sdiff_finite_isPreconnected hBadCz_fin
  have hCz_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_cz.disc) :=
    D_cz.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hC_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_contr.disc) :=
    D_contr.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  -- Step 2: Unique preimage on `SimpleCz` and on `S¹`.
  have hPre_uniq_simple : ∀ w : ClosedD2, w.1 ∈ SimpleCz →
      ∃! y : ClosedD2, D_contr.disc.core y = D_cz.disc.core w := fun w hw => by
    have hmem : D_cz.disc.core w ∈ range D_contr.disc.core := hRange_eq ▸ mem_range_self w
    obtain ⟨y, hy⟩ := hmem
    refine ⟨y, hy, fun y' hy' => ?_⟩
    by_contra hne
    exact hw.2 ⟨w, ⟨(y', y), ⟨hne, hy'.trans hy.symm⟩, hy'⟩, rfl⟩
  have hPre_uniq_bdy : ∀ w : ClosedD2, ‖(w : Euc2)‖ = 1 →
      ∀ y : ClosedD2, D_contr.disc.core y = D_cz.disc.core w → y.1 = flipEuc2 flip_b w.1 := fun w hw1 y hy => by
    let p : attachingRegion := ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hw1⟩
    have hcz_bdy : D_cz.disc.core w = (b_m.flipU flip_b).map p := D_cz.disc.agrees_boundary p
    have hcz_bm : D_cz.disc.core w = b_m.map ⟨(⟨flipEuc2 flip_b w.1,
        mem_closedBall_zero_iff.mpr (by rw [flipEuc2_norm]; exact hw1.le)⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr (by rw [flipEuc2_norm, hw1])⟩ := hcz_bdy
    have hy1 : ‖(y : Euc2)‖ = 1 := by
      by_contra hne1
      have hy_lt : ‖(y : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) hne1
      exact disjoint_left.mp D_contr.open_disj_bdy
        ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hy_lt, rfl⟩
        ⟨_, (hy.trans hcz_bm).symm⟩
    let q : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
    have hy_bdy : D_contr.disc.core y = b_m.map q := D_contr.disc.agrees_boundary q
    have hq_eq := b_m.isEmbedding.injective (hy_bdy.symm.trans (hy.trans hcz_bm))
    exact congrArg (fun a : attachingRegion => (a.1.1 : Euc2)) hq_eq
  -- Step 3: Local `C^∞` factorization around any `(w₀, y₀)` with `y₀` unique in `D_contr`.
  have hFactor_local : ∀ (w₀ y₀ : ClosedD2),
      D_contr.disc.core y₀ = D_cz.disc.core w₀ →
      (∀ y : ClosedD2, D_contr.disc.core y = D_contr.disc.core y₀ → y = y₀) →
      ∃ (U : Set Euc2) (H : Euc2 → Euc2),
        IsOpen U ∧ w₀.1 ∈ U ∧ ContDiffOn ℝ ∞ H U ∧
        (∀ w : ClosedD2, w.1 ∈ U →
          H w.1 ∈ ClosedD2 ∧
          discCoreMap4D D_cz.disc w.1 = discCoreMap4D D_contr.disc (H w.1) ∧
          ∀ y : ClosedD2, D_contr.disc.core y = D_cz.disc.core w → y.1 = H w.1) ∧
        (∀ w : ClosedD2, w.1 ∈ U ∩ OpenD2 → Function.Bijective (fderiv ℝ H w.1)) ∧
        Function.Bijective (fderiv ℝ H w₀.1) := by
    intro w₀ y₀ hEq0 hUniq0
    let z₀ : Euc4 := euc2ProdToEuc4 (y₀.1, 0)
    let e := chartAt Euc4 (D_contr.disc.extMap z₀)
    obtain ⟨B, ph, hB_open, hz₀_B, hB_src, hB_eq, hph_symm_cd, hph_open⟩ :=
      local_4d_immersion_chart D_contr.disc.contMDiff_extMap
        (D_contr.bij_fderiv (y₀, ⟨0, mem_closedBall_self zero_le_one⟩))
    have hEm_cont : Continuous (fun y : ClosedD2 => euc2ProdToEuc4 (y.1, (0 : Euc2))) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const)
    obtain ⟨r_y, hr_y_pos, hr_y_sub⟩ := Metric.isOpen_iff.mp (hB_open.preimage hEm_cont) y₀ hz₀_B
    let K_out : Set ClosedD2 := {y : ClosedD2 | r_y ≤ dist y y₀}
    have hKout_cpt : IsCompact K_out :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
    have hKout_closed : IsClosed (D_contr.disc.core '' K_out) :=
      (hKout_cpt.image D_contr.disc.core.continuous).isClosed
    have h0_not_Kout : D_cz.disc.core w₀ ∉ D_contr.disc.core '' K_out := by
      rintro ⟨y, hyK, hyEq⟩
      have hy_eq : y = y₀ := hUniq0 y (hyEq.trans hEq0.symm)
      rw [hy_eq] at hyK; simp [K_out] at hyK; linarith
    have hz₀_core_eq : D_contr.disc.extMap z₀ = D_cz.disc.core w₀ :=
      (D_contr.disc.extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hEq0
    let O_m : Set M := (D_contr.disc.core '' K_out)ᶜ ∩ e.source ∩ e ⁻¹' (ph '' B)
    have hOm_open : IsOpen O_m := by
      have h1 : IsOpen (e.source ∩ e ⁻¹' (ph '' B)) :=
        e.continuousOn.isOpen_inter_preimage e.open_source hph_open
      change IsOpen ((D_contr.disc.core '' K_out)ᶜ ∩ e.source ∩ e ⁻¹' (ph '' B))
      rw [inter_assoc]; exact hKout_closed.isOpen_compl.inter h1
    have hw₀_Om : discCoreMap4D D_cz.disc w₀.1 ∈ O_m := by
      rw [discCoreMap4D_eq_core D_cz.disc w₀]
      refine ⟨⟨h0_not_Kout, ?_⟩, ?_⟩
      · rw [← hz₀_core_eq]; exact mem_chart_source Euc4 _
      · rw [← hz₀_core_eq]; exact ⟨z₀, hz₀_B, (hB_eq z₀ hz₀_B).2⟩
    let U : Set Euc2 := (discCoreMap4D D_cz.disc) ⁻¹' O_m
    have hU_open : IsOpen U := hOm_open.preimage hCz_core_sm.continuous
    let H : Euc2 → Euc2 := fun w => euc4FstCLM (ph.symm (e (discCoreMap4D D_cz.disc w)))
    have hH_cd : ContDiffOn ℝ ∞ H U := by
      have he_cd : ContDiffOn ℝ ∞ (e ∘ discCoreMap4D D_cz.disc) U := by
        intro w hw
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D D_cz.disc w) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds hw.1.2)
        exact (contMDiffAt_iff_contDiffAt.mp (h1.comp w hCz_core_sm.contMDiffAt)).contDiffWithinAt
      exact euc4FstCLM.contDiff.comp_contDiffOn
        (hph_symm_cd.comp he_cd fun w hw => hw.2)
    have hH_spec : ∀ w : ClosedD2, w.1 ∈ U →
        H w.1 ∈ ClosedD2 ∧
        discCoreMap4D D_cz.disc w.1 = discCoreMap4D D_contr.disc (H w.1) ∧
        ∀ y : ClosedD2, D_contr.disc.core y = D_cz.disc.core w → y.1 = H w.1 := by
      intro w hwU
      have huniq_w : ∀ y : ClosedD2, D_contr.disc.core y = D_cz.disc.core w → y.1 = H w.1 := fun y hy => by
        have hy_ball : y ∈ Metric.ball y₀ r_y := by
          by_contra hnb
          have hge : r_y ≤ dist y y₀ := not_lt.mp (by simpa [Metric.mem_ball] using hnb)
          exact hwU.1.1 ⟨y, hge, hy.trans (discCoreMap4D_eq_core D_cz.disc w).symm⟩
        have hyB : euc2ProdToEuc4 (y.1, 0) ∈ B := hr_y_sub hy_ball
        have hph_y : ph (euc2ProdToEuc4 (y.1, 0)) = e (discCoreMap4D D_cz.disc w.1) := by
          rw [(hB_eq _ hyB).2, discCoreMap4D_eq_core D_cz.disc w, ← hy]
          exact congrArg e (D_contr.disc.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩))
        have hleft := ph.left_inv (hB_src hyB)
        change y.1 = euc4FstCLM (ph.symm (e (discCoreMap4D D_cz.disc w.1)))
        rw [← hph_y, hleft]; simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      obtain ⟨y, hy⟩ : D_cz.disc.core w ∈ range D_contr.disc.core := hRange_eq ▸ mem_range_self w
      have hyH : y.1 = H w.1 := huniq_w y hy
      refine ⟨hyH ▸ y.2, ?_, huniq_w⟩
      rw [discCoreMap4D_eq_core D_cz.disc w, ← hy, ← hyH, discCoreMap4D_eq_core D_contr.disc y]
    -- Show `fderiv ℝ (e ∘ D_cz.core) w = (fderiv ℝ (e ∘ D_contr.core) (H w)).comp (fderiv ℝ H w)` on `U ∩ OpenD2`,
    -- then by continuity at `w₀` as well!
    have hChain_open : ∀ w : Euc2, w ∈ U ∩ OpenD2 →
        fderiv ℝ (e ∘ discCoreMap4D D_cz.disc) w =
          (fderiv ℝ (e ∘ discCoreMap4D D_contr.disc) (H w)).comp (fderiv ℝ H w) := by
      intro w hw
      have hEq_ev : (e ∘ discCoreMap4D D_cz.disc) =ᶠ[𝓝 w] ((e ∘ discCoreMap4D D_contr.disc) ∘ H) := by
        filter_upwards [(hU_open.inter isOpen_ball).mem_nhds hw] with q hq
        exact congrArg e (hH_spec ⟨q, ball_subset_closedBall hq.2⟩ hq.1).2.1
      have hHw_C : H w ∈ ClosedD2 := (hH_spec ⟨w, ball_subset_closedBall hw.2⟩ hw.1).1
      have hHw_src : discCoreMap4D D_contr.disc (H w) ∈ e.source := by
        rw [← (hH_spec ⟨w, ball_subset_closedBall hw.2⟩ hw.1).2.1]; exact hw.1.1.2
      have hC_diff : DifferentiableAt ℝ (e ∘ discCoreMap4D D_contr.disc) (H w) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds hHw_src)).comp (H w) hC_core_sm.contMDiffAt)).differentiableAt (by simp)
      have hH_diff : DifferentiableAt ℝ H w := (hH_cd.contDiffAt (hU_open.mem_nhds hw.1)).differentiableAt (by simp)
      rw [hEq_ev.fderiv_eq, fderiv_comp w hC_diff hH_diff]
    have hCz_inj_fd : ∀ w : ClosedD2, w.1 ∈ U →
        Function.Injective (fderiv ℝ (e ∘ discCoreMap4D D_cz.disc) w.1) := by
      intro w hwU
      let e_w := chartAt Euc4 (discCoreMap4D D_cz.disc w.1)
      have hbij_w := D_cz.bij_fderiv (w, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hEmb_cd : ContDiff ℝ ∞ (fun q : Euc2 => euc2ProdToEuc4 (q, (0 : Euc2))) :=
        euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)
      have hEmb_inj : Function.Injective (fderiv ℝ (fun q : Euc2 => euc2ProdToEuc4 (q, (0 : Euc2))) w.1) := by
        have hlin : (fun q : Euc2 => euc2ProdToEuc4 (q, (0 : Euc2))) =
            (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) := by
          funext q; rfl
        rw [hlin, ContinuousLinearMap.fderiv]
        intro a b hab
        have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hab
        simpa [euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
      have hCore_w_inj : Function.Injective (fderiv ℝ (e_w ∘ discCoreMap4D D_cz.disc) w.1) := by
        have hcd_ext_m : ContDiffAt ℝ ∞ (e_w ∘ D_cz.disc.extMap) (euc2ProdToEuc4 (w.1, 0)) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e_w.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (euc2ProdToEuc4 (w.1, 0))
              D_cz.disc.contMDiff_extMap.contMDiffAt)
        have hcd_ext : DifferentiableAt ℝ (e_w ∘ D_cz.disc.extMap) (euc2ProdToEuc4 (w.1, 0)) :=
          hcd_ext_m.differentiableAt (by simp)
        have hcomp : e_w ∘ discCoreMap4D D_cz.disc =
            (e_w ∘ D_cz.disc.extMap) ∘ (fun q : Euc2 => euc2ProdToEuc4 (q, (0 : Euc2))) := rfl
        rw [hcomp, fderiv_comp w.1 hcd_ext (hEmb_cd.differentiable (by simp) w.1)]
        exact hbij_w.1.comp hEmb_inj
      -- Transport injectivity from chart `e_w` to chart `e` via chart transition `e ∘ e_w.symm`.
      have htr_cd : ContDiffAt ℝ ∞ (e ∘ e_w.symm) (e_w (discCoreMap4D D_cz.disc w.1)) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rw [e_w.left_inv (mem_chart_source Euc4 _)]; exact hwU.1.2))).comp
            (e_w (discCoreMap4D D_cz.disc w.1))
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e_w.open_target.mem_nhds (e_w.map_source (mem_chart_source Euc4 _))))
      have htr_inv_cd : ContDiffAt ℝ ∞ (e_w ∘ e.symm) (e (discCoreMap4D D_cz.disc w.1)) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e_w.open_source.mem_nhds (by rw [e.left_inv hwU.1.2]; exact mem_chart_source Euc4 _))).comp
            (e (discCoreMap4D D_cz.disc w.1))
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hwU.1.2)))
      have htr_inj : Function.Injective (fderiv ℝ (e ∘ e_w.symm) (e_w (discCoreMap4D D_cz.disc w.1))) := by
        have hEv : ((e_w ∘ e.symm) ∘ (e ∘ e_w.symm)) =ᶠ[𝓝 (e_w (discCoreMap4D D_cz.disc w.1))] id := by
          have hO : IsOpen (e_w.target ∩ e_w.symm ⁻¹' e.source) :=
            e_w.continuousOn_symm.isOpen_inter_preimage e_w.open_target e.open_source
          filter_upwards [hO.mem_nhds ⟨e_w.map_source (mem_chart_source Euc4 _), by
            change e_w.symm (e_w (discCoreMap4D D_cz.disc w.1)) ∈ e.source
            rw [e_w.left_inv (mem_chart_source Euc4 _)]; exact hwU.1.2⟩] with z hz
          simp only [Function.comp_apply, id_eq, e.left_inv hz.2, e_w.right_inv hz.1]
        have hcomp : fderiv ℝ ((e_w ∘ e.symm) ∘ (e ∘ e_w.symm)) (e_w (discCoreMap4D D_cz.disc w.1)) =
            fderiv ℝ (id : Euc4 → Euc4) (e_w (discCoreMap4D D_cz.disc w.1)) := hEv.fderiv_eq
        rw [fderiv_comp _ (by
              have h1 : (e ∘ e_w.symm) (e_w (discCoreMap4D D_cz.disc w.1)) = e (discCoreMap4D D_cz.disc w.1) := by
                simp [e_w.left_inv (mem_chart_source Euc4 _)]
              rw [h1]; exact htr_inv_cd.differentiableAt (by simp))
            (htr_cd.differentiableAt (by simp)), fderiv_id] at hcomp
        intro a b hab
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
        have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [← h1, hab, h2]
      have hEv_ch : (e ∘ discCoreMap4D D_cz.disc) =ᶠ[𝓝 w.1]
          ((e ∘ e_w.symm) ∘ (e_w ∘ discCoreMap4D D_cz.disc)) := by
        filter_upwards [(e_w.open_source.preimage hCz_core_sm.continuous).mem_nhds (mem_chart_source Euc4 _)] with q hq
        simp only [Function.comp_apply, e_w.left_inv hq]
      have hCw_cd : ContDiffAt ℝ ∞ (e_w ∘ discCoreMap4D D_cz.disc) w.1 :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e_w.open_source.mem_nhds (mem_chart_source Euc4 _))).comp w.1 hCz_core_sm.contMDiffAt)
      have hCw_diff : DifferentiableAt ℝ (e_w ∘ discCoreMap4D D_cz.disc) w.1 :=
        hCw_cd.differentiableAt (by simp)
      rw [hEv_ch.fderiv_eq, fderiv_comp w.1 (htr_cd.differentiableAt (by simp)) hCw_diff]
      exact htr_inj.comp hCore_w_inj
    have hBij_open : ∀ w : ClosedD2, w.1 ∈ U ∩ OpenD2 → Function.Bijective (fderiv ℝ H w.1) := fun w hw => by
      have hinj : Function.Injective (fderiv ℝ H w.1).toLinearMap := fun a b hab => by
        apply hCz_inj_fd w hw.1
        rw [hChain_open w.1 hw]
        simp only [ContinuousLinearMap.comp_apply]; exact congrArg _ hab
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hBij_w0 : Function.Bijective (fderiv ℝ H w₀.1) := by
      -- Obtain `fderiv ℝ (e ∘ D_cz.core) w₀ = (fderiv ℝ (e ∘ D_contr.core) (H w₀)).comp (fderiv ℝ H w₀)` by limit from `OpenD2`.
      have hChain_w0 : fderiv ℝ (e ∘ discCoreMap4D D_cz.disc) w₀.1 =
          (fderiv ℝ (e ∘ discCoreMap4D D_contr.disc) (H w₀.1)).comp (fderiv ℝ H w₀.1) := by
        let seq : ℕ → Euc2 := fun n => ((1 : ℝ) - 1 / ((n : ℝ) + 2)) • w₀.1
        have hseq_tendsto : Tendsto seq atTop (𝓝 w₀.1) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((↑(n + 1) : ℝ) + 1)) atTop (𝓝 0) :=
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
              refine h0.congr fun n => ?_
              simp only [Nat.cast_add, Nat.cast_one]; ring_nf
            simpa using tendsto_const_nhds.sub hinv
          simpa [seq, one_smul] using h1.smul (tendsto_const_nhds (x := w₀.1))
        have hseq_open : ∀ n : ℕ, seq n ∈ OpenD2 := fun n => by
          have hnn : 0 ≤ (1 : ℝ) - 1 / ((n : ℝ) + 2) := by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hlt : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            linarith
          have hle : ‖w₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w₀.2
          rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hnn]
          calc ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * ‖w₀.1‖
              ≤ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hle hnn
            _ < 1 := by linarith
        have hseq_U : ∀ᶠ n in atTop, seq n ∈ U := hseq_tendsto.eventually (hU_open.mem_nhds hw₀_Om)
        have hlhs_cont : ContinuousAt (fderiv ℝ (e ∘ discCoreMap4D D_cz.disc)) w₀.1 := by
          have hcd : ContDiffAt ℝ ∞ (e ∘ discCoreMap4D D_cz.disc) w₀.1 := contMDiffAt_iff_contDiffAt.mp <|
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds hw₀_Om.1.2)).comp w₀.1 hCz_core_sm.contMDiffAt
          exact hcd.continuousAt_fderiv (by simp)
        have hHw0_src : discCoreMap4D D_contr.disc (H w₀.1) ∈ e.source := by
          rw [← (hH_spec w₀ hw₀_Om).2.1]; exact hw₀_Om.1.2
        have hC_fd_cont : ContinuousAt (fderiv ℝ (e ∘ discCoreMap4D D_contr.disc)) (H w₀.1) := by
          have hcd : ContDiffAt ℝ ∞ (e ∘ discCoreMap4D D_contr.disc) (H w₀.1) := contMDiffAt_iff_contDiffAt.mp <|
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds hHw0_src)).comp (H w₀.1) hC_core_sm.contMDiffAt
          exact hcd.continuousAt_fderiv (by simp)
        have hH_at : ContDiffAt ℝ ∞ H w₀.1 := hH_cd.contDiffAt (hU_open.mem_nhds hw₀_Om)
        have hrhs_cont : ContinuousAt (fun w => (fderiv ℝ (e ∘ discCoreMap4D D_contr.disc) (H w)).comp (fderiv ℝ H w)) w₀.1 :=
          ((ContinuousLinearMap.compL ℝ Euc2 Euc2 Euc4).continuous.continuousAt.comp
            (hC_fd_cont.comp hH_at.continuousAt)).clm_apply (hH_at.continuousAt_fderiv (by simp))
        refine tendsto_nhds_unique (hlhs_cont.tendsto.comp hseq_tendsto) ?_
        refine (hrhs_cont.tendsto.comp hseq_tendsto).congr' ?_
        filter_upwards [hseq_U] with n hn
        exact (hChain_open (seq n) ⟨hn, hseq_open n⟩).symm
      have hinj : Function.Injective (fderiv ℝ H w₀.1).toLinearMap := fun a b hab => by
        apply hCz_inj_fd w₀ hw₀_Om
        rw [hChain_w0]; simp only [ContinuousLinearMap.comp_apply]; exact congrArg _ hab
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨U, H, hU_open, hw₀_Om, hH_cd, hH_spec, hBij_open, hBij_w0⟩
  -- Step 4: Global `h : Euc2 → Euc2` on `SimpleCz` (unique preimage), smooth & bijective `fderiv`.
  let h : Euc2 → Euc2 := fun w =>
    if hw : w ∈ SimpleCz then (hPre_uniq_simple ⟨w, ball_subset_closedBall hw.1⟩ hw).choose.1 else 0
  have hh_core : ∀ (w : ClosedD2) (hw : w.1 ∈ SimpleCz),
      discCoreMap4D D_contr.disc (h w.1) = discCoreMap4D D_cz.disc w.1 := fun w hw => by
    have hEq : h w.1 = (hPre_uniq_simple w hw).choose.1 := by
      simp only [h, dite_eq_left hw]
    rw [hEq, discCoreMap4D_eq_core D_contr.disc, discCoreMap4D_eq_core D_cz.disc]
    exact (hPre_uniq_simple w hw).choose_spec.1
  have hh_local_eq : ∀ w₀ : Euc2, w₀ ∈ SimpleCz →
      ∃ (U : Set Euc2) (H : Euc2 → Euc2), IsOpen U ∧ w₀ ∈ U ∧ ContDiffOn ℝ ∞ H U ∧
        (∀ w ∈ U ∩ SimpleCz, h w = H w) ∧
        (∀ w ∈ U ∩ SimpleCz, Function.Bijective (fderiv ℝ H w)) := fun w₀ hw₀ => by
    let w₀' : ClosedD2 := ⟨w₀, ball_subset_closedBall hw₀.1⟩
    let y₀ : ClosedD2 := (hPre_uniq_simple w₀' hw₀).choose
    have hy₀_eq : D_contr.disc.core y₀ = D_cz.disc.core w₀' := (hPre_uniq_simple w₀' hw₀).choose_spec.1
    have hy₀_uniq : ∀ y : ClosedD2, D_contr.disc.core y = D_contr.disc.core y₀ → y = y₀ := fun y hy =>
      (hPre_uniq_simple w₀' hw₀).choose_spec.2 y (hy.trans hy₀_eq)
    obtain ⟨U, H, hU_o, hw₀_U, hH_cd, hH_spec, hH_bij, _⟩ := hFactor_local w₀' y₀ hy₀_eq hy₀_uniq
    refine ⟨U, H, hU_o, hw₀_U, hH_cd, fun w hw => ?_, fun w hw => hH_bij ⟨w, ball_subset_closedBall hw.2.1⟩ ⟨hw.1, hw.2.1⟩⟩
    have hw' : w ∈ SimpleCz := hw.2
    simp only [h, dite_eq_left hw']
    exact (hH_spec ⟨w, ball_subset_closedBall hw'.1⟩ hw.1).2.2 _ (hPre_uniq_simple ⟨w, ball_subset_closedBall hw'.1⟩ hw').choose_spec.1
  have hh_cd : ContDiffOn ℝ ∞ h SimpleCz := fun w₀ hw₀ => by
    obtain ⟨U, H, hU_o, hw₀_U, hH_cd, hEq, _⟩ := hh_local_eq w₀ hw₀
    have hev : h =ᶠ[𝓝 w₀] H := by
      filter_upwards [(hU_o.inter hSimpleCz_open).mem_nhds ⟨hw₀_U, hw₀⟩] with q hq
      exact hEq q hq
    exact ((hH_cd.contDiffAt (hU_o.mem_nhds hw₀_U)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hh_bij : ∀ w ∈ SimpleCz, Function.Bijective (fderiv ℝ h w) := fun w₀ hw₀ => by
    obtain ⟨U, H, hU_o, hw₀_U, _, hEq, hH_bij⟩ := hh_local_eq w₀ hw₀
    have hev : h =ᶠ[𝓝 w₀] H := by
      filter_upwards [(hU_o.inter hSimpleCz_open).mem_nhds ⟨hw₀_U, hw₀⟩] with q hq
      exact hEq q hq
    rw [hev.fderiv_eq]; exact hH_bij w₀ ⟨hw₀_U, hw₀⟩
  -- Step 5: Compute `det (fderiv ℝ H u₀)` at `u₀ = (1, 0) ∈ S¹`, then transfer to `u₁ ∈ U₀ ∩ SimpleCz`!
  let u₀_vec : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hu₀_norm : ‖u₀_vec‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [u₀_vec]
  let u₀ : ClosedD2 := ⟨u₀_vec, mem_closedBall_zero_iff.mpr hu₀_norm.le⟩
  have hflip_u₀ : flipEuc2 flip_b u₀_vec = u₀_vec := by
    cases flip_b <;> (ext i; fin_cases i <;> simp [flipEuc2, u₀_vec])
  have hEq_u0 : D_contr.disc.core u₀ = D_cz.disc.core u₀ := by
    let p : attachingRegion := ⟨(u₀, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu₀_norm⟩
    have h1 : D_contr.disc.core u₀ = b_m.map p := D_contr.disc.agrees_boundary p
    have h2 : D_cz.disc.core u₀ = (b_m.flipU flip_b).map p := D_cz.disc.agrees_boundary p
    rw [h1, h2]; change b_m.map p = b_m.map ⟨(⟨flipEuc2 flip_b u₀_vec, _⟩, _), _⟩
    congr 1; apply Subtype.ext; apply Prod.ext; · exact Subtype.ext hflip_u₀.symm
    · rfl
  have hUniq_u0 : ∀ y : ClosedD2, D_contr.disc.core y = D_contr.disc.core u₀ → y = u₀ := fun y hy =>
    Subtype.ext ((hPre_uniq_bdy u₀ hu₀_norm y (hy.trans hEq_u0)).trans hflip_u₀)
  obtain ⟨U₀, H₀, hU₀_o, hu₀_U₀, hH₀_cd, hH₀_spec, _, hH₀_bij⟩ := hFactor_local u₀ u₀ hEq_u0 hUniq_u0
  -- Tangent derivative along `γ(t) = (cos t, sin t) ∈ S¹`: `dH₀(u₀) (0, 1) = flipEuc2 flip_b (0, 1)`!
  let γ : ℝ → Euc2 := fun t => WithLp.toLp 2 ![Real.cos t, Real.sin t]
  have hγ_norm (t : ℝ) : ‖γ t‖ = 1 := by
    have hsq : ‖γ t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [γ, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (γ t)]
  have hγ_0 : γ 0 = u₀_vec := by ext i; fin_cases i <;> simp [γ, u₀_vec]
  have hγ_hd : HasDerivAt γ (WithLp.toLp 2 ![(0 : ℝ), 1]) 0 := by
    have h0 : HasDerivAt (fun t => Real.cos t) (0 : ℝ) 0 := by simpa using Real.hasDerivAt_cos 0
    have h1 : HasDerivAt (fun t => Real.sin t) (1 : ℝ) 0 := by simpa using Real.hasDerivAt_sin 0
    have hpi : HasDerivAt (fun t => ![Real.cos t, Real.sin t]) ![(0 : ℝ), 1] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa using h0
      · simpa using h1
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi
  have hH₀_on_γ : (H₀ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun t => flipEuc2 flip_b (γ t)) := by
    have hcont : Continuous γ := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)
    filter_upwards [(hU₀_o.preimage hcont).mem_nhds (by simpa [hγ_0] using hu₀_U₀)] with t ht
    let wt : ClosedD2 := ⟨γ t, mem_closedBall_zero_iff.mpr (hγ_norm t).le⟩
    obtain ⟨y, hy⟩ : D_cz.disc.core wt ∈ range D_contr.disc.core := hRange_eq ▸ mem_range_self wt
    have h1 := (hH₀_spec wt ht).2.2 y hy
    have h2 := hPre_uniq_bdy wt (hγ_norm t) y hy
    exact h1.symm.trans h2
  have hH₀_diff0 : DifferentiableAt ℝ H₀ u₀_vec := (hH₀_cd.contDiffAt (hU₀_o.mem_nhds hu₀_U₀)).differentiableAt (by simp)
  have hdH₀_e1 : fderiv ℝ H₀ u₀_vec (WithLp.toLp 2 ![(0 : ℝ), 1]) = flipEuc2 flip_b (WithLp.toLp 2 ![(0 : ℝ), 1]) := by
    have hH_at : HasFDerivAt H₀ (fderiv ℝ H₀ u₀_vec) (γ 0) := by rw [hγ_0]; exact hH₀_diff0.hasFDerivAt
    have hL : HasDerivAt (H₀ ∘ γ) (fderiv ℝ H₀ u₀_vec (WithLp.toLp 2 ![(0 : ℝ), 1])) 0 :=
      hH_at.comp_hasDerivAt 0 hγ_hd
    have hR : HasDerivAt (fun t => flipEuc2 flip_b (γ t)) (flipEuc2 flip_b (WithLp.toLp 2 ![(0 : ℝ), 1])) 0 :=
      (flipEuc2CLE flip_b).hasFDerivAt.comp_hasDerivAt 0 hγ_hd
    exact (hL.congr_of_eventuallyEq hH₀_on_γ.symm).unique hR
  -- Inward ray `σ(t) = (1 - t, 0)` stays in `ClosedD2`, so `‖H₀(σ(t))‖² ≤ 1 = ‖H₀(u₀)‖²`, giving `(dH₀(u₀) e₀) 0 ≥ 0`!
  have hdH₀_e0_nonneg : 0 ≤ (fderiv ℝ H₀ u₀_vec u₀_vec) 0 := by
    let σ : ℝ → Euc2 := fun t => (1 - t) • u₀_vec
    have hσ_0 : σ 0 = u₀_vec := by simp [σ]
    have hσ_hd : HasDerivAt σ (-u₀_vec) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1 : ℝ) 0 := by
        simpa [Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      simpa [σ] using h1.smul_const u₀_vec
    have hH₀_u0 : H₀ u₀_vec = u₀_vec := ((hH₀_spec u₀ hu₀_U₀).2.2 u₀ hEq_u0).symm
    have hφ_hd : HasDerivAt (fun t => (H₀ (σ t) 0) ^ 2 + (H₀ (σ t) 1) ^ 2)
        (2 * (H₀ u₀_vec 0) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0) +
         2 * (H₀ u₀_vec 1) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1)) 0 := by
      have hH_at : HasFDerivAt H₀ (fderiv ℝ H₀ u₀_vec) (σ 0) := by rw [hσ_0]; exact hH₀_diff0.hasFDerivAt
      have hHσ : HasDerivAt (H₀ ∘ σ) (fderiv ℝ H₀ u₀_vec (-u₀_vec)) 0 :=
        hH_at.comp_hasDerivAt 0 hσ_hd
      have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hHσ)
      have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hHσ)
      have hsq0 : HasDerivAt (fun t => (H₀ (σ t) 0) ^ 2) (2 * (H₀ u₀_vec 0) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0)) 0 := by
        have h := hp0.mul hp0
        have heq_f : (fun t => (H₀ (σ t) 0) ^ 2) = fun t => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ H₀ ∘ σ) t *
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ H₀ ∘ σ) t := by
          funext t; simp [sq]
        have heq_d : (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0) * (H₀ (σ 0) 0) + (H₀ (σ 0) 0) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0) =
            2 * (H₀ u₀_vec 0) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0) := by rw [hσ_0]; ring
        rw [heq_f, ← heq_d]; exact h
      have hsq1 : HasDerivAt (fun t => (H₀ (σ t) 1) ^ 2) (2 * (H₀ u₀_vec 1) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1)) 0 := by
        have h := hp1.mul hp1
        have heq_f : (fun t => (H₀ (σ t) 1) ^ 2) = fun t => ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ H₀ ∘ σ) t *
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ H₀ ∘ σ) t := by
          funext t; simp [sq]
        have heq_d : (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1) * (H₀ (σ 0) 1) + (H₀ (σ 0) 1) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1) =
            2 * (H₀ u₀_vec 1) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1) := by rw [hσ_0]; ring
        rw [heq_f, ← heq_d]; exact h
      exact hsq0.add hsq1
    have hval_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), (H₀ (σ t) 0) ^ 2 + (H₀ (σ t) 1) ^ 2 ≤ 1 := by
      have hcont_σ : Continuous σ := (continuous_const.sub continuous_id).smul continuous_const
      have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), σ t ∈ U₀ := (hU₀_o.preimage hcont_σ).mem_nhds (by simpa [hσ_0] using hu₀_U₀)
      have hI_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hU_ev, hI_ev] with t htU htI
      have hσ_D2 : σ t ∈ ClosedD2 := by
        rw [ClosedD2, mem_closedBall_zero_iff, norm_smul, hu₀_norm, mul_one, Real.norm_of_nonneg (by linarith [htI.2])]
        linarith [htI.1]
      have hH_D2 : H₀ (σ t) ∈ ClosedD2 := (hH₀_spec ⟨σ t, hσ_D2⟩ htU).1
      have hnsq : ‖H₀ (σ t)‖ ^ 2 ≤ 1 := by
        have h1 : ‖H₀ (σ t)‖ ≤ 1 := mem_closedBall_zero_iff.mp hH_D2
        nlinarith [norm_nonneg (H₀ (σ t))]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hnsq
    have hderiv_nonpos : 2 * (H₀ u₀_vec 0) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0) +
        2 * (H₀ u₀_vec 1) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1) ≤ 0 := by
      have h0_eq : (H₀ (σ 0) 0) ^ 2 + (H₀ (σ 0) 1) ^ 2 = 1 := by simp [hσ_0, hH₀_u0, u₀_vec]
      have hslope : Tendsto (fun t => ((H₀ (σ t) 0) ^ 2 + (H₀ (σ t) 1) ^ 2 - 1) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (2 * (H₀ u₀_vec 0) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 0) +
              2 * (H₀ u₀_vec 1) * (fderiv ℝ H₀ u₀_vec (-u₀_vec) 1))) := by
        have h := hφ_hd.hasDerivWithinAt (s := Ioi (0 : ℝ))
        rw [hasDerivWithinAt_iff_tendsto_slope] at h
        have hIoi : Ioi (0 : ℝ) \ {0} = Ioi 0 := Set.sdiff_singleton_eq_self (fun h0 => lt_irrefl (0 : ℝ) h0)
        rw [hIoi] at h
        refine h.congr fun t => ?_
        simp [slope_def_field, h0_eq]
      refine le_of_tendsto hslope ?_
      filter_upwards [hval_le, self_mem_nhdsWithin] with t ht htpos
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htpos)
    simp only [hH₀_u0, u₀_vec, map_neg, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero, zero_mul, add_zero] at hderiv_nonpos
    linarith
  -- Compute `det (fderiv ℝ H₀ u₀_vec)` explicitly from its 2 columns!
  have hdet_u0_eq : LinearMap.det (fderiv ℝ H₀ u₀_vec).toLinearMap =
      (fderiv ℝ H₀ u₀_vec u₀_vec 0) * (if flip_b then (-1 : ℝ) else 1) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    have hb0 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0 : Euc2) = u₀_vec := by
      ext i; fin_cases i <;> simp [u₀_vec]
    have hb1 : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 1 : Euc2) = WithLp.toLp 2 ![(0 : ℝ), 1] := by
      ext i; fin_cases i <;> simp
    have hm : ∀ i j : Fin 2, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ H₀ u₀_vec).toLinearMap i j =
        (fderiv ℝ H₀ u₀_vec ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)) i := fun i j => by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
    rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0, hb0, hb1, hdH₀_e1]
    cases flip_b <;> simp [flipEuc2]
  have hdH₀_e0_pos : 0 < (fderiv ℝ H₀ u₀_vec u₀_vec) 0 := by
    have hne := det_ne_zero_of_bijective_euc2 hH₀_bij
    rw [hdet_u0_eq] at hne
    have h0ne : (fderiv ℝ H₀ u₀_vec u₀_vec) 0 ≠ 0 := left_ne_zero_of_mul hne
    exact lt_of_le_of_ne hdH₀_e0_nonneg h0ne.symm
  have hdet_u0_sgn : (if 0 < LinearMap.det (fderiv ℝ H₀ u₀_vec).toLinearMap then (1 : ℤ) else -1) =
      if flip_b then (-1 : ℤ) else 1 := by
    rw [hdet_u0_eq]
    cases flip_b
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hdH₀_e0_pos]
    · simp only [↓reduceIte, mul_neg, mul_one, Left.neg_pos_iff, not_lt.mpr hdH₀_e0_pos.le]
  -- Pick `u₁ ∈ U₀ ∩ SimpleCz` close to `u₀` so `det (fderiv ℝ H₀ u₁)` has the SAME sign as at `u₀`!
  have hdet_H0_cont : ContinuousAt (fun w => LinearMap.det (fderiv ℝ H₀ w).toLinearMap) u₀_vec := by
    let detFun : (Euc2 →L[ℝ] Euc2) → ℝ := fun L => LinearMap.det L.toLinearMap
    have hdet_cont : Continuous detFun := by
      have hmat : Continuous (fun L : Euc2 →L[ℝ] Euc2 =>
          LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap) := by
        refine continuous_pi fun i => continuous_pi fun j => ?_
        have hrepr : ∀ L : Euc2 →L[ℝ] Euc2,
            LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap i j =
            (L ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j)) i := fun L => by
          simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
        simp_rw [hrepr]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc2 _).continuous
      have hdet_eq : detFun = fun L =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap) := by
        funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
      rw [hdet_eq]; exact continuous_id.matrix_det.comp hmat
    exact hdet_cont.continuousAt.comp ((hH₀_cd.contDiffAt (hU₀_o.mem_nhds hu₀_U₀)).continuousAt_fderiv (by simp))
  have hdet_same_ev : ∀ᶠ w in 𝓝 u₀_vec, w ∈ U₀ ∧
      (if 0 < LinearMap.det (fderiv ℝ H₀ w).toLinearMap then (1 : ℤ) else -1) =
        if flip_b then (-1 : ℤ) else 1 := by
    have hU_ev := hU₀_o.mem_nhds hu₀_U₀
    cases flip_b
    · have hpos : 0 < LinearMap.det (fderiv ℝ H₀ u₀_vec).toLinearMap := by
        rw [hdet_u0_eq]; simpa using hdH₀_e0_pos
      filter_upwards [hU_ev, hdet_H0_cont.eventually (isOpen_Ioi.mem_nhds hpos)] with w hwU hwpos
      exact ⟨hwU, by simp [hwpos]⟩
    · have hneg : LinearMap.det (fderiv ℝ H₀ u₀_vec).toLinearMap < 0 := by
        rw [hdet_u0_eq]; simpa using hdH₀_e0_pos
      filter_upwards [hU_ev, hdet_H0_cont.eventually (isOpen_Iio.mem_nhds hneg)] with w hwU hwneg
      exact ⟨hwU, by simp [not_lt.mpr hwneg.le]⟩
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp hdet_same_ev
  -- Pick `t₁ ∈ (0, min r₁ 1)` so `(1 - t₁) • u₀_vec ∈ ball u₀_vec r₁ ∩ SimpleCz`!
  let ray : ℝ → Euc2 := fun t => (1 - t) • u₀_vec
  have hray_inj : Injective ray := fun t₁ t₂ hEq => by
    have := congrArg (fun v : Euc2 => v 0) hEq; simp [ray, u₀_vec] at this; linarith
  have hBad_ray_fin : (ray ⁻¹' BadCz).Finite := hBadCz_fin.preimage hray_inj.injOn
  obtain ⟨t₁, ht₁_ioo, ht₁_nBad⟩ :=
    ((Ioo_infinite (lt_min hr₁_pos zero_lt_one)).sdiff hBad_ray_fin).nonempty
  let u₁ : Euc2 := ray t₁
  have hu₁_ball : dist u₁ u₀_vec < r₁ := by
    rw [dist_eq_norm]
    have hsub : u₁ - u₀_vec = (-t₁) • u₀_vec := by
      dsimp only [u₁, ray]; rw [sub_smul, one_smul, neg_smul]; abel
    rw [hsub, norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos ht₁_ioo.1]
    exact lt_of_lt_of_le ht₁_ioo.2 (min_le_left _ _)
  have hu₁_open : u₁ ∈ OpenD2 := by
    rw [OpenD2, mem_ball_zero_iff, norm_smul, hu₀_norm, mul_one, Real.norm_of_nonneg]
    · linarith [ht₁_ioo.1]
    · have := lt_of_lt_of_le ht₁_ioo.2 (min_le_right _ _); linarith
  have hu₁_Simple : u₁ ∈ SimpleCz := ⟨hu₁_open, ht₁_nBad⟩
  have hu₁_spec := hr₁_spec hu₁_ball
  have hh_eq_H0_ev : h =ᶠ[𝓝 u₁] H₀ := by
    filter_upwards [(hU₀_o.inter hSimpleCz_open).mem_nhds ⟨hu₁_spec.1, hu₁_Simple⟩] with q hq
    simp only [h, dite_eq_left hq.2]
    exact (hH₀_spec ⟨q, ball_subset_closedBall hq.2.1⟩ hq.1).2.2 _
      (hPre_uniq_simple ⟨q, ball_subset_closedBall hq.2.1⟩ hq.2).choose_spec.1
  have hdet_u1_sgn : (if 0 < LinearMap.det (fderiv ℝ h u₁).toLinearMap then (1 : ℤ) else -1) =
      if flip_b then (-1 : ℤ) else 1 := by
    rw [hh_eq_H0_ev.fderiv_eq]; exact hu₁_spec.2
  -- Step 6: By connectedness of `SimpleCz`, `det (fderiv ℝ h u)` has sign `if flip_b then -1 else 1`!
  have hu_Simple : u.1 ∈ SimpleCz := by
    refine ⟨hu_open, ?_⟩
    rintro ⟨u', ⟨⟨a, b⟩, ⟨hab, habEq⟩, haEq⟩, hu'Eq⟩
    have hu_eq : u' = u := Subtype.ext hu'Eq
    subst hu_eq
    have ha_v : a = v := hSimple a (haEq.trans hEq_uv)
    have hb_v : b = v := hSimple b (habEq.symm.trans (haEq.trans hEq_uv))
    exact hab (ha_v.trans hb_v.symm)
  have hdet_u_sgn := det_sign_const_on_preconnected hSimpleCz_open hSimpleCz_conn hh_cd hh_bij
    hu₁_Simple hdet_u1_sgn u.1 hu_Simple
  have hhu_eq : h u.1 = v.1 := by
    simp only [h, dite_eq_left hu_Simple]
    exact congrArg Subtype.val (hSimple _ ((hPre_uniq_simple u hu_Simple).choose_spec.1.trans hEq_uv))
  have hCz_ev_C : discCoreMap4D D_cz.disc =ᶠ[𝓝 u.1] (discCoreMap4D D_contr.disc ∘ h) := by
    filter_upwards [hSimpleCz_open.mem_nhds hu_Simple] with q hq
    exact (hh_core ⟨q, ball_subset_closedBall hq.1⟩ hq).symm
  have hC_diff_v : DifferentiableAt ℝ (chartAt Euc4 (α x) ∘ discCoreMap4D D_contr.disc) (h u.1) := by
    let e_x := chartAt Euc4 (α x)
    have hsrc : discCoreMap4D D_contr.disc (h u.1) ∈ e_x.source := by
      rw [hhu_eq, discCoreMap4D_eq_core D_contr.disc v, ← hEq_uv, ← discCoreMap4D_eq_core D_cz.disc u, ← hα_eq]
      exact mem_chart_source Euc4 _
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e_x.open_source.mem_nhds hsrc)).comp _ hC_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hh_diff_u : DifferentiableAt ℝ h u.1 := (hh_cd.contDiffAt (hSimpleCz_open.mem_nhds hu_Simple)).differentiableAt (by simp)
  have hdet_ne : LinearMap.det (fderiv ℝ h u.1).toLinearMap ≠ 0 :=
    det_ne_zero_of_bijective_euc2 (hh_bij u.1 hu_Simple)
  rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient EventuallyEq.rfl hCz_ev_C,
    manifoldTransverseSign4D_comp_diffeo_right orient hC_diff_v hh_diff_u hdet_ne,
    hdet_u_sgn, hhu_eq]

end DczOrientationSign

/-! ## Section 2 — `P1BStep3Stage2DualSphere` `F_patch` Orientation Sign -/

section Stage2DualFPatchSign

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma uniDrv02A1_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

set_option maxHeartbeats 1600000 in
/-- **Constant Orientation Sign of `S.F_patch` (`p1bStep3_uniDrv_stage2Dual_F_patch_sign`)**:
For ANY `S : P1BStep3Stage2DualSphere T6 dec i₁`, there is a CONSTANT sign `σ_F ∈ {1, -1}` across
connected `OpenD2` such that for every smooth `α : Euc2 → M`, `y : Euc2`, `x ∈ OpenD2` with
`α y = discCoreMap4D S.F_patch x`:
`manifoldTransverseSign4D P.orient α (discCoreMap4D S.F_patch) y x =
  σ_F * p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ α y
    ((dec.r₂ i₁).surface.sites.planeInclusion (S.z_patch ⟨x, ball_subset_closedBall hx⟩))`! -/
theorem p1bStep3_uniDrv_stage2Dual_F_patch_sign
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    ∃ σ_F : ℤ, (σ_F = 1 ∨ σ_F = -1) ∧
      ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
        α y = discCoreMap4D S.F_patch x →
        manifoldTransverseSign4D P.orient α (discCoreMap4D S.F_patch) y x =
          σ_F * p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ α y
            ((dec.r₂ i₁).surface.sites.planeInclusion (S.z_patch ⟨x, ball_subset_closedBall hx⟩)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let S₂ := (dec.r₂ i₁).surface
  have hS₂_W : S₂.image ⊆ T6.W :=
    ((dec.r₂ i₁).body.trans ((Tower.stage (dec.h₂ i₁)).trans
      (dec.eq₂ i₁ ▸ (Tower.child_subset dec.h₁ i₁).trans (dec.eq₁ ▸ Subset.rfl)))).trans
      (subset_union_left.trans T6.base_sub)
  let K_pl : Set Euc2 := (fun u : ClosedD2 => complexToEuc2CLE_A8 (S.z_patch u)) '' Set.univ
  have hKpl_cpt : IsCompact K_pl := isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp S.z_cont)
  have hKpl_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ S₂.sites.planeChartSource := by
    rintro _ ⟨q, _, rfl⟩
    rw [complexToEuc2CLE_A8.symm_apply_apply]
    exact uniDrv02A1_rem34_sub_chart S₂.sites (S.z_props q).1.2
  have hKpl_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨q, _, rfl⟩
    rw [complexToEuc2CLE_A8_norm]
    exact (mem_ball_zero_iff.mp (S.z_props q).1.1).le
  obtain ⟨W_pl, inv_pl, r_pl, hr_pl_pos, hWpl_o, hFpl_o, hFpl_cd, hinv_cd, hleft, _, _, _, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S₂ T6.openW T6.smooth T6.injective T6.regular hS₂_W
      hKpl_cpt hKpl_src hKpl_disk
  let g_pl : Euc2 → Euc2 := fun x => euc4FstCLM (inv_pl (discCoreMap4D S.F_patch x))
  have hF_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D S.F_patch) :=
    S.F_patch.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hEmb0_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, (0 : Euc2))) :=
    (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hF_eq_pl : ∀ x : ClosedD2,
      discCoreMap4D S.F_patch x.1 =
        p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch x), 0)) := fun x => by
    rw [discCoreMap4D_eq_core S.F_patch x, (S.z_props x).2]
    simp only [p1bStep2_planeChartMap, HandleSites.thickenedBase,
      FramedSurface.parametrization, complexTwoToEuc4CLE_A8_symm_prod, Prod.map_apply, id_eq,
      complexToEuc2CLE_A8.symm_apply_apply, map_zero, S₂]
  have hF_in_Fpl : ∀ x : ClosedD2, discCoreMap4D S.F_patch x.1 ∈ p1bStep2_planeChartMap S₂ T6.Φ '' W_pl := fun x => by
    rw [hF_eq_pl x]
    exact mem_image_of_mem _ (hBox (complexToEuc2CLE_A8 (S.z_patch x)) ⟨x, mem_univ _, rfl⟩ 0 (by simpa using hr_pl_pos))
  have hg_eq_z : ∀ x : ClosedD2, g_pl x.1 = complexToEuc2CLE_A8 (S.z_patch x) := fun x => by
    dsimp only [g_pl]
    rw [hF_eq_pl x, hleft _ (hBox (complexToEuc2CLE_A8 (S.z_patch x)) ⟨x, mem_univ _, rfl⟩ 0 (by simpa using hr_pl_pos))]
    simp [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hg_cd : ContDiffOn ℝ ∞ g_pl OpenD2 := by
    have hcomp : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_pl ∘ discCoreMap4D S.F_patch) OpenD2 :=
      hinv_cd.comp hF_core_sm.contMDiffOn fun x hx => hF_in_Fpl ⟨x, ball_subset_closedBall hx⟩
    exact euc4FstCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp hcomp)
  have hCore_eq_comp : ∀ x ∈ OpenD2,
      discCoreMap4D S.F_patch x =
        (fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) (g_pl x) := fun x hx => by
    rw [hg_eq_z ⟨x, ball_subset_closedBall hx⟩]; exact hF_eq_pl ⟨x, ball_subset_closedBall hx⟩
  have hg_bij : ∀ x ∈ OpenD2, Function.Bijective (fderiv ℝ g_pl x) := fun x hx => by
    let e := chartAt Euc4 (discCoreMap4D S.F_patch x)
    have hEv : (e ∘ discCoreMap4D S.F_patch) =ᶠ[𝓝 x]
        ((e ∘ fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) ∘ g_pl) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with q hq
      exact congrArg e (hCore_eq_comp q hq)
    have hpl_diff : DifferentiableAt ℝ (e ∘ fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) (g_pl x) := by
      have hgx_W : euc2ProdToEuc4 (g_pl x, 0) ∈ W_pl := by
        rw [hg_eq_z ⟨x, ball_subset_closedBall hx⟩]
        exact hBox _ ⟨⟨x, ball_subset_closedBall hx⟩, mem_univ _, rfl⟩ 0 (by simpa using hr_pl_pos)
      have hsrc : p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (g_pl x, 0)) ∈ e.source := by
        change (fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) (g_pl x) ∈ e.source
        rw [← hCore_eq_comp x hx]; exact mem_chart_source Euc4 _
      have hFpl_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2_planeChartMap S₂ T6.Φ) (euc2ProdToEuc4 (g_pl x, 0)) :=
        hFpl_cd.contMDiffAt (hWpl_o.mem_nhds hgx_W)
      have hcd1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (p1bStep2_planeChartMap S₂ T6.Φ ∘ fun u => euc2ProdToEuc4 (u, 0)) (g_pl x) :=
        hFpl_at.comp (g_pl x) hEmb0_sm.contMDiffAt
      have hcd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e
          (p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (g_pl x, 0))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hsrc)
      exact (contMDiffAt_iff_contDiffAt.mp (hcd2.comp (g_pl x) hcd1)).differentiableAt (by simp)
    have hg_diff : DifferentiableAt ℝ g_pl x := (hg_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
    have hF_inj_fd : Function.Injective (fderiv ℝ (e ∘ discCoreMap4D S.F_patch) x) := by
      have hbij_x := S.F_bij (⟨x, ball_subset_closedBall hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hcd_ext_m : ContDiffAt ℝ ∞ (e ∘ S.F_patch.extMap) (euc2ProdToEuc4 (x, 0)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (euc2ProdToEuc4 (x, 0))
            S.F_patch.contMDiff_extMap.contMDiffAt)
      have hcd_ext : DifferentiableAt ℝ (e ∘ S.F_patch.extMap) (euc2ProdToEuc4 (x, 0)) :=
        hcd_ext_m.differentiableAt (by simp)
      have hcomp : e ∘ discCoreMap4D S.F_patch =
          (e ∘ S.F_patch.extMap) ∘ (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) := rfl
      rw [hcomp, fderiv_comp x hcd_ext (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv]
      intro a b hab
      have h1 := hbij_x.1 hab
      have h2 := congrArg (fun z => (euc4ToEuc2Prod z).1) h1
      simpa [euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    have hinj : Function.Injective (fderiv ℝ g_pl x).toLinearMap := fun a b hab => by
      apply hF_inj_fd
      rw [hEv.fderiv_eq, fderiv_comp x hpl_diff hg_diff]
      simp only [ContinuousLinearMap.comp_apply]; exact congrArg _ hab
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let σ_F : ℤ := if 0 < LinearMap.det (fderiv ℝ g_pl 0).toLinearMap then 1 else -1
  have hσ_pm : σ_F = 1 ∨ σ_F = -1 := by dsimp only [σ_F]; split_ifs <;> simp
  have hσ_const := det_sign_const_on_preconnected isOpen_ball (convex_ball (0 : Euc2) 1).isPreconnected
    hg_cd hg_bij (mem_ball_self zero_lt_one) (rfl : _ = σ_F)
  refine ⟨σ_F, hσ_pm, fun α y x hx hα_eq => ?_⟩
  have hEv : discCoreMap4D S.F_patch =ᶠ[𝓝 x]
      ((fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) ∘ g_pl) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with q hq
    exact hCore_eq_comp q hq
  let e_y := chartAt Euc4 (α y)
  have hpl_diff_y : DifferentiableAt ℝ (e_y ∘ fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) (g_pl x) := by
    have hgx_W : euc2ProdToEuc4 (g_pl x, 0) ∈ W_pl := by
      rw [hg_eq_z ⟨x, ball_subset_closedBall hx⟩]
      exact hBox _ ⟨⟨x, ball_subset_closedBall hx⟩, mem_univ _, rfl⟩ 0 (by simpa using hr_pl_pos)
    have hsrc : p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (g_pl x, 0)) ∈ e_y.source := by
      change (fun u => p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (u, 0))) (g_pl x) ∈ e_y.source
      rw [← hCore_eq_comp x hx, ← hα_eq]; exact mem_chart_source Euc4 _
    have hFpl_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2_planeChartMap S₂ T6.Φ) (euc2ProdToEuc4 (g_pl x, 0)) :=
      hFpl_cd.contMDiffAt (hWpl_o.mem_nhds hgx_W)
    have hcd1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (p1bStep2_planeChartMap S₂ T6.Φ ∘ fun u => euc2ProdToEuc4 (u, 0)) (g_pl x) :=
      hFpl_at.comp (g_pl x) hEmb0_sm.contMDiffAt
    have hcd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_y
        (p1bStep2_planeChartMap S₂ T6.Φ (euc2ProdToEuc4 (g_pl x, 0))) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e_y.open_source.mem_nhds hsrc)
    exact (contMDiffAt_iff_contDiffAt.mp (hcd2.comp (g_pl x) hcd1)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ g_pl x := (hg_cd.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hdet_ne : LinearMap.det (fderiv ℝ g_pl x).toLinearMap ≠ 0 := det_ne_zero_of_bijective_euc2 (hg_bij x hx)
  rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hEv,
    manifoldTransverseSign4D_comp_diffeo_right P.orient hpl_diff_y hg_diff hdet_ne,
    hσ_const x hx, hg_eq_z ⟨x, ball_subset_closedBall hx⟩,
    p1bStep2_surfaceOrientedSign4D_plane P.orient S₂ T6.Φ α y
      (uniDrv02A1_rem34_sub_chart S₂.sites (S.z_props ⟨x, ball_subset_closedBall hx⟩).1.2)]

end Stage2DualFPatchSign

/-! ## Section 3 — Explicit Normal-Fiber Shift (`shiftNormal`) Preserving Shared Boundary -/

section ShiftNormal

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper affine map `(u, v) ↦ (u, w + ρ • v)` on `Euc4`. -/
def shiftNormalMap4D (w : Euc2) (ρ : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w + ρ • (euc4ToEuc2Prod z).2)

/-- Helper map on `StandardHandle` `(u, v) ↦ (u, w + ρ • v)` when `‖w‖ + ρ ≤ 1` (`0 < ρ`). -/
def shiftNormalHandle (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1)
    (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨w + ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
    calc ‖w + ρ • p.2.1‖ ≤ ‖w‖ + ‖ρ • p.2.1‖ := norm_add_le _ _
      _ = ‖w‖ + ρ * ‖p.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hρ.le]
      _ ≤ ‖w‖ + ρ * 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      _ ≤ 1 := by linarith)⟩)

lemma shiftNormalHandle_inj (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) :
    Injective (shiftNormalHandle w ρ hρ hw) := fun p q hEq => by
  have h1 : p.1 = q.1 := (Prod.mk.inj hEq).1
  have h2 : w + ρ • p.2.1 = w + ρ • q.2.1 := congrArg Subtype.val (Prod.mk.inj hEq).2
  exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρ.ne' (add_left_cancel h2)))

lemma shiftNormalMap4D_handle (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1)
    (p : StandardHandle) :
    shiftNormalMap4D w ρ (handleToEuc4 p) = handleToEuc4 (shiftNormalHandle w ρ hρ hw p) := by
  simp [shiftNormalMap4D, shiftNormalHandle, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]

/-- Normal-shifted attaching boundary `b.shiftNormal w ρ`: restricts `b.map` to `(u, w + ρ • v)`. -/
def FramedDiskBoundary.shiftNormal {K : Set M} (b : FramedDiskBoundary M K)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) : FramedDiskBoundary M K := by
  let f : attachingRegion → attachingRegion := fun p => ⟨shiftNormalHandle w ρ hρ hw p.1, p.2⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    exact Continuous.subtype_mk (continuous_const.add (Continuous.smul (continuous_const : Continuous fun _ : attachingRegion => ρ) h2)) _
  have hf_inj : Injective f := fun p q hEq =>
    Subtype.ext (shiftNormalHandle_inj w ρ hρ hw (congrArg Subtype.val hEq))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  exact
    { map := fun p => b.map (f p)
      isEmbedding := ((b.isEmbedding.continuous.comp hf_cont).isClosedEmbedding
        (b.isEmbedding.injective.comp hf_inj)).isEmbedding
      disjoint_obstacle := b.disjoint_obstacle.mono_left (by rintro _ ⟨p, rfl⟩; exact mem_range_self (f p)) }

/-- Normal-shifted `SmoothCap4D`: `extMap' (u, v) = C.extMap (u, w + ρ • v)`.
Two caps `M0, Δ0 : SmoothCap4D b_m` share the EXACT same boundary `b_m.shiftNormal w ρ hρ hw`! -/
def SmoothCap4D.shiftNormal {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) :
    SmoothCap4D (b.shiftNormal w ρ hρ hw) := by
  let sc_lin : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((ρ • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
  let sc : Euc4 → Euc4 := fun z => (euc2ProdToEuc4 (0, w) : Euc4) + sc_lin z
  have hsc_lin_eq (z : Euc4) : sc_lin z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) := by
    ext i; fin_cases i <;> simp [sc_lin, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM]
  have hsc_eq (z : Euc4) : sc z = shiftNormalMap4D w ρ z := by
    ext i; fin_cases i <;> simp [sc, sc_lin, shiftNormalMap4D, euc2ProdToEuc4CLM, euc2ProdToEuc4,
      euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM]
  have hsc_cd : ContDiff ℝ ∞ sc := contDiff_const.add sc_lin.contDiff
  have hsc_bij : Function.Bijective sc_lin := by
    let sc_inv : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2).comp euc4SndCLM))
    refine ⟨fun x y hxy => ?_, fun y => ⟨sc_inv y, ?_⟩⟩
    · have h1 := congrArg euc4ToEuc2Prod hxy
      rw [hsc_lin_eq x, hsc_lin_eq y, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have ha := (Prod.mk.inj h1).1
      have hb := smul_right_injective Euc2 hρ.ne' (Prod.mk.inj h1).2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y, Prod.ext ha hb]
    · ext i; fin_cases i <;>
        simp [sc_lin, sc_inv, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM] <;>
        field_simp [hρ.ne']
  have hsc_hfd (z : Euc4) : HasFDerivAt sc sc_lin z := by
    have h0 : HasFDerivAt (fun _ : Euc4 => (euc2ProdToEuc4 (0, w) : Euc4)) (0 : Euc4 →L[ℝ] Euc4) z :=
      hasFDerivAt_const _ z
    have h1 := h0.add (sc_lin.hasFDerivAt (x := z))
    rw [zero_add] at h1
    exact h1
  let E' : Euc4 → M := C.disc.extMap ∘ sc
  have hE'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E' := C.disc.contMDiff_extMap.comp hsc_cd.contMDiff
  have hE'_sub : E' '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨shiftNormalHandle w ρ hρ hw p, by
      change C.disc.framing (shiftNormalHandle w ρ hρ hw p) = C.disc.extMap (sc (handleToEuc4 p))
      rw [hsc_eq, shiftNormalMap4D_handle, C.disc.extMap_eq]⟩
  have hE'_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E' (handleToEuc4 p)) ∘ E') (handleToEuc4 p)) := by
    have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) (sc (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) (hsc_hfd (handleToEuc4 p))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (sc (handleToEuc4 p))) ∘ C.disc.extMap) ∘ sc) (handleToEuc4 p))
    rw [hch.fderiv, hsc_eq, shiftNormalMap4D_handle w ρ hρ hw p]; exact (C.bij_fderiv (shiftNormalHandle w ρ hρ hw p)).comp hsc_bij
  have hBdy_eq (p : attachingRegion) : E' (handleToEuc4 p.1) = (b.shiftNormal w ρ hρ hw).map p := by
    change C.disc.extMap (sc (handleToEuc4 p.1)) = b.map ⟨shiftNormalHandle w ρ hρ hw p.1, p.2⟩
    rw [hsc_eq, shiftNormalMap4D_handle w ρ hρ hw p.1, C.disc.extMap_eq, C.disc.agrees_boundary ⟨shiftNormalHandle w ρ hρ hw p.1, p.2⟩]
  let disc' : CInfFramedDisc (b.shiftNormal w ρ hρ hw) :=
    cinfFramedDisc_of_global_smooth_l4 (b.shiftNormal w ρ hρ hw) E' hE'_cd hBdy_eq
      (C.disc.disjoint_K.mono_left hE'_sub) hE'_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range (b.shiftNormal w ρ hρ hw).map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hp' : disc'.framing p = C.disc.framing (shiftNormalHandle w ρ hρ hw p) := by
      rw [← disc'.extMap_eq]; change C.disc.extMap (sc (handleToEuc4 p)) = _
      rw [hsc_eq, shiftNormalMap4D_handle, C.disc.extMap_eq]
    have h1 : C.disc.framing (shiftNormalHandle w ρ hρ hw p) =
        b.map ⟨shiftNormalHandle w ρ hρ hw q.1, q.2⟩ := by rw [← hp', ← hq]; rfl
    exact disjoint_left.mp C.open_disj_bdy ⟨shiftNormalHandle w ρ hρ hw p, hp, rfl⟩
      ⟨⟨shiftNormalHandle w ρ hρ hw q.1, q.2⟩, h1.symm⟩
  exact ⟨disc', hE'_bij, hOpen_disj⟩

lemma SmoothCap4D.shiftNormal_extMap {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) (z : Euc4) :
    (C.shiftNormal w ρ hρ hw).disc.extMap z = C.disc.extMap (shiftNormalMap4D w ρ z) := by
  change C.disc.extMap _ = C.disc.extMap (shiftNormalMap4D w ρ z)
  congr 1; ext i; fin_cases i <;>
    simp [shiftNormalMap4D, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod, euc4FstCLM, euc4SndCLM]

lemma SmoothCap4D.shiftNormal_framing {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) (p : StandardHandle) :
    (C.shiftNormal w ρ hρ hw).disc.framing p = C.disc.framing (shiftNormalHandle w ρ hρ hw p) := by
  rw [← (C.shiftNormal w ρ hρ hw).disc.extMap_eq, C.shiftNormal_extMap, shiftNormalMap4D_handle, C.disc.extMap_eq]

lemma SmoothCap4D.shiftNormal_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) (u : Euc2) :
    discCoreMap4D (C.shiftNormal w ρ hρ hw).disc u = C.disc.extMap (euc2ProdToEuc4 (u, w)) := by
  change (C.shiftNormal w ρ hρ hw).disc.extMap (euc2ProdToEuc4 (u, 0)) = _
  rw [C.shiftNormal_extMap]
  simp [shiftNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]

lemma SmoothCap4D.shiftNormal_core {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) (u : ClosedD2) :
    (C.shiftNormal w ρ hρ hw).disc.core u = C.disc.extMap (euc2ProdToEuc4 (u.1, w)) := by
  rw [← discCoreMap4D_eq_core, C.shiftNormal_discCoreMap4D]

lemma SmoothCap4D.shiftNormal_range_sub {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) :
    range (C.shiftNormal w ρ hρ hw).disc.framing ⊆ range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; rw [C.shiftNormal_framing]; exact mem_range_self _

lemma SmoothCap4D.shiftNormal_open_sub {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (w : Euc2) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w‖ + ρ ≤ 1) :
    (C.shiftNormal w ρ hρ hw).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩; rw [C.shiftNormal_framing]; exact ⟨shiftNormalHandle w ρ hρ hw p, hp, rfl⟩

end ShiftNormal

/-! ## Section 4 — Global Compact Transverse Stability Under Constant Normal Shifts -/

section ConstShiftStability

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: minimum of a positive function over a finite index type with positive fallback. -/
private lemma finset_fold_min_pos {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ)
    (hc : 0 < c) (hf : ∀ a, 0 < f a) :
    0 < Finset.univ.fold min c f ∧
    Finset.univ.fold min c f ≤ c ∧
    ∀ a : α, Finset.univ.fold min c f ≤ f a := by
  classical
  have hgen : ∀ (s : Finset α),
      0 < s.fold min c f ∧ s.fold min c f ≤ c ∧ ∀ a ∈ s, s.fold min c f ≤ f a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨hc, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      refine ⟨lt_min (hf a) ih.1, (min_le_right _ _).trans ih.2.1, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.2 b hbs)
  obtain ⟨h1, h2, h3⟩ := hgen Finset.univ
  exact ⟨h1, h2, fun a => h3 a (Finset.mem_univ a)⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: uniform separation outside a compact set for two continuous maps `F₁, F₂ : X × Euc2 → M`. -/
private lemma compact_disj_const_shift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ : X → Euc2 → M} {F₂ : Y → Euc2 → M}
    (hF₁ : Continuous (fun p : X × Euc2 => F₁ p.1 p.2))
    (hF₂ : Continuous (fun p : Y × Euc2 => F₂ p.1 p.2))
    {K : Set (X × Y)} (hK : IsCompact K)
    (hdisj : ∀ p ∈ K, F₁ p.1 0 ≠ F₂ p.2 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, ∀ w₁ w₂ : Euc2, ‖w₁‖ < ε → ‖w₂‖ < ε → F₁ p.1 w₁ ≠ F₂ p.2 w₂ := by
  have hopen : IsOpen {q : (X × Y) × (Euc2 × Euc2) | F₁ q.1.1 q.2.1 ≠ F₂ q.1.2 q.2.2} :=
    isOpen_ne_fun (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))
  have hsub : K ×ˢ ({((0 : Euc2), (0 : Euc2))} : Set (Euc2 × Euc2)) ⊆
      {q : (X × Y) × (Euc2 × Euc2) | F₁ q.1.1 q.2.1 ≠ F₂ q.1.2 q.2.2} := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    dsimp only at hp hw ⊢
    rw [mem_singleton_iff] at hw; subst hw; exact hdisj p hp
  obtain ⟨U, V, hUo, hVo, hKU, h0V, hUV⟩ := generalized_tube_lemma hK isCompact_singleton hopen hsub
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hVo ((0 : Euc2), (0 : Euc2)) (h0V rfl)
  refine ⟨ε, hε_pos, fun p hp w₁ w₂ hw₁ hw₂ => ?_⟩
  have hwV : (w₁, w₂) ∈ V := hε_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt hw₁ hw₂)
  exact hUV (Set.mk_mem_prod (hKU hp) hwV)

set_option maxHeartbeats 2400000 in
/-- **Global Compact Transverse Stability Under Constant Normal Shifts (Two Distinct Discs)**:
Given `D : CInfFramedDisc b₁`, `E : CInfFramedDisc b₂` meeting transversely ONLY at interior points,
there exists `ε > 0` such that for EVERY `w₁, w₂ ∈ ball (0 : Euc2) ε`, there is an exact
sign-preserving bijection `e : {p | D.core p.1 = E.core p.2} ≃ {p | D(·, w₁) p.1 = E(·, w₂) p.2}`
keeping each perturbed intersection inside `ball p r_bound`! -/
theorem p1bStep3_uniDrv_constShift_stability_disc
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    (hint : ∀ x y : ClosedD2, D.core x = E.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0)
    {r_bound : ℝ} (hr_bound : 0 < r_bound) :
    let S : Set (ClosedD2 × ClosedD2) := {p | D.core p.1 = E.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ w₁ w₂ : Euc2, ‖w₁‖ < ε → ‖w₂‖ < ε →
        ∃ e : S ≃ {p : ClosedD2 × ClosedD2 |
            D.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = E.extMap (euc2ProdToEuc4 (p.2.1, w₂))},
          ∀ p : S,
            dist (e p).1 p.1 < r_bound ∧
            manifoldTransverseSign4D orient
              (fun u => D.extMap (euc2ProdToEuc4 (u, w₁)))
              (fun v => E.extMap (euc2ProdToEuc4 (v, w₂))) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  classical
  intro S
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hS_cpt : IsCompact S := (isClosed_eq (D.core.continuous.comp continuous_fst)
    (E.core.continuous.comp continuous_snd)).isCompact
  have hloc : ∀ p : S, ∃ (ρ ε_p : ℝ), 0 < ρ ∧ ρ ≤ r_bound ∧ 0 < ε_p ∧
      (∀ u ∈ Metric.closedBall p.1.1.1 ρ, ‖u‖ < 1) ∧
      (∀ v ∈ Metric.closedBall p.1.2.1 ρ, ‖v‖ < 1) ∧
      ∀ w₁ w₂ : Euc2, ‖w₁‖ < ε_p → ‖w₂‖ < ε_p →
        ∃ q : ClosedD2 × ClosedD2,
          q.1.1 ∈ Metric.ball p.1.1.1 ρ ∧ q.2.1 ∈ Metric.ball p.1.2.1 ρ ∧
          D.extMap (euc2ProdToEuc4 (q.1.1, w₁)) = E.extMap (euc2ProdToEuc4 (q.2.1, w₂)) ∧
          manifoldTransverseSign4D orient
            (fun u => D.extMap (euc2ProdToEuc4 (u, w₁)))
            (fun v => E.extMap (euc2ProdToEuc4 (v, w₂))) q.1.1 q.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 ∧
          ∀ q' : ClosedD2 × ClosedD2,
            q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ → q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ →
            D.extMap (euc2ProdToEuc4 (q'.1.1, w₁)) = E.extMap (euc2ProdToEuc4 (q'.2.1, w₂)) →
            q' = q := fun p => by
    have hEq0 : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = E.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      change discCoreMap4D D p.1.1.1 = discCoreMap4D E p.1.2.1
      rw [discCoreMap4D_eq_core D p.1.1, discCoreMap4D_eq_core E p.1.2]; exact p.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
        D.contMDiff_extMap E.contMDiff_extMap hEq0 (htransv p.1.1 p.1.2 p.2)
    have ⟨hn1, hn2⟩ := hint p.1.1 p.1.2 p.2
    let ρ : ℝ := min (min ρ_st r_bound) (min ((1 - ‖p.1.1.1‖) / 2) ((1 - ‖p.1.2.1‖) / 2))
    have hρ_pos : 0 < ρ := lt_min (lt_min hρ_st hr_bound) (lt_min (by linarith) (by linarith))
    have hρ_le_st : ρ ≤ ρ_st := (min_le_left _ _).trans (min_le_left _ _)
    have hρ_le_rb : ρ ≤ r_bound := (min_le_left _ _).trans (min_le_right _ _)
    have hρ_1 : ∀ u ∈ Metric.closedBall p.1.1.1 ρ, ‖u‖ < 1 := fun u hu => by
      have h1 : ‖u - p.1.1.1‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have h2 : ρ ≤ (1 - ‖p.1.1.1‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h3 := norm_sub_norm_le u p.1.1.1; linarith
    have hρ_2 : ∀ v ∈ Metric.closedBall p.1.2.1 ρ, ‖v‖ < 1 := fun v hv => by
      have h1 : ‖v - p.1.2.1‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
      have h2 : ρ ≤ (1 - ‖p.1.2.1‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h3 := norm_sub_norm_le v p.1.2.1; linarith
    -- Continuity at `p` on `Euc2 × Euc2`: ensure the unique solution inside `closedBall ρ_st` lies in `ball ρ`!
    let K_ring : Set (Euc2 × Euc2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \
        (Metric.ball p.1.1.1 ρ ×ˢ Metric.ball p.1.2.1 ρ)
    have hKring_cpt : IsCompact K_ring :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (isOpen_ball.prod isOpen_ball)
    obtain ⟨ε_r, hε_r_pos, hε_r_disj⟩ := compact_disj_const_shift
      (F₁ := fun (x : Euc2) (w : Euc2) => D.extMap (euc2ProdToEuc4 (x, w)))
      (F₂ := fun (y : Euc2) (w : Euc2) => E.extMap (euc2ProdToEuc4 (y, w)))
      (D.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      (E.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      hKring_cpt (fun q hq hEq => by
        obtain ⟨q₀, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
          (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
        have hqp : q = (p.1.1.1, p.1.2.1) :=
          (huniq0 q hq.1.1 hq.1.2 hEq).trans
            (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
        exact hq.2 (hqp ▸ ⟨mem_ball_self hρ_pos, mem_ball_self hρ_pos⟩))
    refine ⟨ρ, min ε_st ε_r, hρ_pos, hρ_le_rb, lt_min hε_st hε_r_pos, hρ_1, hρ_2, fun w₁ w₂ hw₁ hw₂ => ?_⟩
    obtain ⟨q0, hq1, hq2, hqEq, hqSgn, hqUniq⟩ := hstab (fun _ => w₁) (fun _ => w₂) contDiff_const contDiff_const
      (fun _ _ => by simp [lt_of_lt_of_le hw₁ (min_le_left _ _), hε_st])
      (fun _ _ => by simp [lt_of_lt_of_le hw₂ (min_le_left _ _), hε_st])
    have hq_in_ρ : q0.1 ∈ Metric.ball p.1.1.1 ρ ∧ q0.2 ∈ Metric.ball p.1.2.1 ρ := by
      by_contra hnot
      exact hε_r_disj q0 ⟨⟨ball_subset_closedBall hq1, ball_subset_closedBall hq2⟩, hnot⟩ w₁ w₂
        (lt_of_lt_of_le hw₁ (min_le_right _ _)) (lt_of_lt_of_le hw₂ (min_le_right _ _)) hqEq
    let q : ClosedD2 × ClosedD2 :=
      (⟨q0.1, mem_closedBall_zero_iff.mpr (hρ_1 q0.1 (ball_subset_closedBall hq_in_ρ.1)).le⟩,
       ⟨q0.2, mem_closedBall_zero_iff.mpr (hρ_2 q0.2 (ball_subset_closedBall hq_in_ρ.2)).le⟩)
    refine ⟨q, hq_in_ρ.1, hq_in_ρ.2, hqEq, hqSgn, fun q' hq'1 hq'2 hq'Eq => ?_⟩
    have h1 := hqUniq (q'.1.1, q'.2.1) (Metric.closedBall_subset_closedBall hρ_le_st hq'1)
      (Metric.closedBall_subset_closedBall hρ_le_st hq'2) hq'Eq
    exact Prod.ext (Subtype.ext (Prod.mk.inj h1).1) (Subtype.ext (Prod.mk.inj h1).2)
  choose ρL εL hρL_pos hρL_rb hεL_pos hρL_1 hρL_2 hloc_spec using hloc
  -- Finiteness of `S`: each `p ∈ S` is isolated inside `ball p (ρL p)`!
  have hS_fin : S.Finite := by
    have hopen_cov : ∀ p : S, IsOpen (Metric.ball p.1 (ρL p)) := fun _ => isOpen_ball
    obtain ⟨t, ht_cov⟩ := hS_cpt.elim_finite_subcover (fun p : S => Metric.ball p.1 (ρL p)) hopen_cov
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hρL_pos ⟨p, hp⟩)⟩)
    refine (t.finite_toSet.image (fun p : S => p.1)).subset fun x hx => ?_
    obtain ⟨p, hp_t, hx_ball⟩ := mem_iUnion₂.mp (ht_cov hx)
    obtain ⟨q₀, _, _, _, _, huniq0⟩ := hloc_spec p 0 0 (by simpa using hεL_pos p) (by simpa using hεL_pos p)
    have hx_d : dist x.1 p.1.1 < ρL p ∧ dist x.2 p.1.2 < ρL p := by
      simpa [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hx_ball
    have hEq_x : D.extMap (euc2ProdToEuc4 (x.1.1, 0)) = E.extMap (euc2ProdToEuc4 (x.2.1, 0)) := by
      change discCoreMap4D D x.1.1 = discCoreMap4D E x.2.1
      rw [discCoreMap4D_eq_core D x.1, discCoreMap4D_eq_core E x.2]; exact hx
    have hEq_p : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = E.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      change discCoreMap4D D p.1.1.1 = discCoreMap4D E p.1.2.1
      rw [discCoreMap4D_eq_core D p.1.1, discCoreMap4D_eq_core E p.1.2]; exact p.2
    have hxp : x = p.1 :=
      (huniq0 x (ball_subset_closedBall hx_d.1) (ball_subset_closedBall hx_d.2) hEq_x).trans
        (huniq0 p.1 (mem_closedBall_self (hρL_pos p).le) (mem_closedBall_self (hρL_pos p).le) hEq_p).symm
    exact ⟨p, hp_t, hxp.symm⟩
  -- Shrink radii `r_p` so balls `closedBall p r_p` are pairwise disjoint across finite `S`!
  have : Fintype S := hS_fin.fintype
  have hPair_sep : ∀ p : S, ∃ d : ℝ, 0 < d ∧ d ≤ ρL p ∧
      ∀ p' : S, p' ≠ p → d < dist p.1 p'.1 / 2 := fun p => by
    let S_oth : Finset S := Finset.univ.erase p
    have hpos : ∀ q ∈ S_oth, 0 < dist p.1 q.1 / 4 := fun q hq =>
      div_pos (dist_pos.mpr (fun h => (Finset.ne_of_mem_erase hq) (Subtype.ext h.symm))) (by norm_num)
    let d : ℝ := S_oth.fold min (ρL p) (fun q => dist p.1 q.1 / 4)
    have hd_gen : ∀ s : Finset S, (∀ q ∈ s, 0 < dist p.1 q.1 / 4) →
        0 < s.fold min (ρL p) (fun q => dist p.1 q.1 / 4) ∧
        s.fold min (ρL p) (fun q => dist p.1 q.1 / 4) ≤ ρL p ∧
        ∀ q ∈ s, s.fold min (ρL p) (fun q => dist p.1 q.1 / 4) ≤ dist p.1 q.1 / 4 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨hρL_pos p, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        refine ⟨lt_min (hs a (Finset.mem_insert_self _ _)) ih'.1, (min_le_right _ _).trans ih'.2.1, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih'.2.2 b hbs)
    obtain ⟨hd_pos, hd_le, hd_oth⟩ := hd_gen S_oth hpos
    refine ⟨d, hd_pos, hd_le, fun p' hne => ?_⟩
    have hmem : p' ∈ S_oth := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p'⟩
    have hdist_pos : 0 < dist p.1 p'.1 := dist_pos.mpr (fun h => hne (Subtype.ext h.symm))
    linarith [hd_oth p' hmem]
  choose r_p hrp_pos hrp_le hrp_sep using hPair_sep
  -- Complement of `⋃ p ∈ S, ball p.1 (r_p p)` in `ClosedD2 × ClosedD2` is compact and avoids `D = E`!
  let K_out : Set (ClosedD2 × ClosedD2) := (⋃ p : S, Metric.ball p.1 (r_p p))ᶜ
  have hKout_cpt : IsCompact K_out :=
    (isOpen_iUnion fun _ => isOpen_ball).isClosed_compl.isCompact
  obtain ⟨ε_out, hε_out_pos, hε_out_disj⟩ := compact_disj_const_shift
    (F₁ := fun (x : ClosedD2) (w : Euc2) => D.extMap (euc2ProdToEuc4 (x.1, w)))
    (F₂ := fun (y : ClosedD2) (w : Euc2) => E.extMap (euc2ProdToEuc4 (y.1, w)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (E.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hKout_cpt (fun q hq hEq => by
      have hqS : q ∈ S := by
        change D.core q.1 = E.core q.2
        rw [← discCoreMap4D_eq_core D q.1, ← discCoreMap4D_eq_core E q.2]; exact hEq
      exact hq (mem_iUnion.mpr ⟨⟨q, hqS⟩, mem_ball_self (hrp_pos ⟨q, hqS⟩)⟩))
  -- Also ensure for each `p`, the unique solution in `ball p (ρL p)` actually lands inside `ball p (r_p p)`!
  have hRing_p : ∀ p : S, ∃ ε_rp : ℝ, 0 < ε_rp ∧
      ∀ w₁ w₂ : Euc2, ‖w₁‖ < ε_rp → ‖w₂‖ < ε_rp →
        ∀ q : ClosedD2 × ClosedD2, q ∈ Metric.closedBall p.1 (ρL p) → r_p p ≤ dist q p.1 →
          D.extMap (euc2ProdToEuc4 (q.1.1, w₁)) ≠ E.extMap (euc2ProdToEuc4 (q.2.1, w₂)) := fun p => by
    let Kp : Set (ClosedD2 × ClosedD2) := Metric.closedBall p.1 (ρL p) \ Metric.ball p.1 (r_p p)
    have hKp_cpt : IsCompact Kp := (Metric.isClosed_closedBall.sdiff isOpen_ball).isCompact
    obtain ⟨ε_rp, hε_rp_pos, hε_rp_disj⟩ := compact_disj_const_shift
      (F₁ := fun (x : ClosedD2) (w : Euc2) => D.extMap (euc2ProdToEuc4 (x.1, w)))
      (F₂ := fun (y : ClosedD2) (w : Euc2) => E.extMap (euc2ProdToEuc4 (y.1, w)))
      (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (E.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hKp_cpt (fun q hq hEq => by
        obtain ⟨q₀, _, _, _, _, huniq0⟩ := hloc_spec p 0 0 (by simpa using hεL_pos p) (by simpa using hεL_pos p)
        have hq_d : dist q.1 p.1.1 ≤ ρL p ∧ dist q.2 p.1.2 ≤ ρL p := by
          simpa [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] using hq.1
        have hEq_p : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = E.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
          change discCoreMap4D D p.1.1.1 = discCoreMap4D E p.1.2.1
          rw [discCoreMap4D_eq_core D p.1.1, discCoreMap4D_eq_core E p.1.2]; exact p.2
        have hqp : q = p.1 :=
          (huniq0 q hq_d.1 hq_d.2 hEq).trans
            (huniq0 p.1 (mem_closedBall_self (hρL_pos p).le) (mem_closedBall_self (hρL_pos p).le) hEq_p).symm
        exact hq.2 (hqp ▸ mem_ball_self (hrp_pos p)))
    exact ⟨ε_rp, hε_rp_pos, fun w₁ w₂ hw₁ hw₂ q hq1 hq2 =>
      hε_rp_disj q ⟨hq1, by simpa [Metric.mem_ball, not_lt] using hq2⟩ w₁ w₂ hw₁ hw₂⟩
  choose ε_rp hεrp_pos hεrp_spec using hRing_p
  obtain ⟨hε_all_pos, hε_all_out, hε_all_p⟩ := finset_fold_min_pos ε_out (fun p : S => min (εL p) (ε_rp p))
    hε_out_pos (fun p => lt_min (hεL_pos p) (hεrp_pos p))
  let ε : ℝ := Finset.univ.fold min ε_out (fun p : S => min (εL p) (ε_rp p))
  refine ⟨hS_fin, ε, hε_all_pos, fun w₁ w₂ hw₁ hw₂ => ?_⟩
  let T : Set (ClosedD2 × ClosedD2) :=
    {p | D.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = E.extMap (euc2ProdToEuc4 (p.2.1, w₂))}
  have hPick : ∀ p : S, ∃ q : T,
      dist q.1 p.1 < r_p p ∧
      manifoldTransverseSign4D orient
        (fun u => D.extMap (euc2ProdToEuc4 (u, w₁)))
        (fun v => E.extMap (euc2ProdToEuc4 (v, w₂))) q.1.1.1 q.1.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 ∧
      ∀ q' : T, dist q'.1 p.1 < r_p p → q' = q := fun p => by
    have hw₁L : ‖w₁‖ < εL p := lt_of_lt_of_le hw₁ ((hε_all_p p).trans (min_le_left _ _))
    have hw₂L : ‖w₂‖ < εL p := lt_of_lt_of_le hw₂ ((hε_all_p p).trans (min_le_left _ _))
    have hw₁r : ‖w₁‖ < ε_rp p := lt_of_lt_of_le hw₁ ((hε_all_p p).trans (min_le_right _ _))
    have hw₂r : ‖w₂‖ < ε_rp p := lt_of_lt_of_le hw₂ ((hε_all_p p).trans (min_le_right _ _))
    obtain ⟨q, hq1, hq2, hqEq, hqSgn, hqUniq⟩ := hloc_spec p w₁ w₂ hw₁L hw₂L
    have hq_cl : q ∈ Metric.closedBall p.1 (ρL p) := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (ball_subset_closedBall hq1) (ball_subset_closedBall hq2)
    have hq_lt : dist q p.1 < r_p p := by
      by_contra hge; push Not at hge
      exact hεrp_spec p w₁ w₂ hw₁r hw₂r q hq_cl hge hqEq
    refine ⟨⟨q, hqEq⟩, hq_lt, hqSgn, fun q' hq' => Subtype.ext ?_⟩
    have hq'd : dist q'.1.1 p.1.1 < r_p p ∧ dist q'.1.2 p.1.2 < r_p p := by
      simpa [Prod.dist_eq, max_lt_iff] using hq'
    exact hqUniq q'.1 (le_trans hq'd.1.le (hrp_le p)) (le_trans hq'd.2.le (hrp_le p)) q'.2
  choose f hf_dist hf_sgn hf_uniq using hPick
  have hf_inj : Injective f := fun p₁ p₂ hEq => by
    by_contra hne
    have h1 := hf_dist p₁
    have h2 := hf_dist p₂
    rw [hEq] at h1
    have htri : dist p₁.1 p₂.1 ≤ dist p₁.1 (f p₂).1 + dist (f p₂).1 p₂.1 := dist_triangle _ _ _
    rw [dist_comm p₁.1 (f p₂).1] at htri
    have hs1 := hrp_sep p₁ p₂ (Ne.symm hne)
    have hs2 := hrp_sep p₂ p₁ hne
    rw [dist_comm p₂.1 p₁.1] at hs2
    linarith
  have hf_surj : Surjective f := fun q => by
    have hnotOut : q.1 ∉ K_out := fun hK =>
      hε_out_disj q.1 hK w₁ w₂ (lt_of_lt_of_le hw₁ hε_all_out) (lt_of_lt_of_le hw₂ hε_all_out) q.2
    simp only [K_out, mem_compl_iff, not_not, mem_iUnion] at hnotOut
    obtain ⟨p, hp⟩ := hnotOut
    exact ⟨p, (hf_uniq p q (Metric.mem_ball.mp hp)).symm⟩
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun p =>
    ⟨lt_of_lt_of_le (hf_dist p) ((hrp_le p).trans (hρL_rb p)), hf_sgn p⟩⟩

set_option maxHeartbeats 2800000 in
/-- **Global Compact Transverse Stability Under Constant Normal Shifts (Self & Cross of One Disc)**:
Given `Δ : SmoothCap4D b` (self-transverse, all self-DPs in `OpenD2`), there exists `ε > 0` such that
for EVERY `w₁, w₂ ∈ ball (0 : Euc2) ε`:
- If `w₁ ≠ w₂`, `{p : ClosedD2 × ClosedD2 | Δ(·, w₁) p.1 = Δ(·, w₂) p.2}` has ZERO diagonal hits
  (by `disc_uniform_local_inj`) and is in exact sign-preserving bijection with the ordered self-DP set
  `S := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ.disc.core p.1 = Δ.disc.core p.2}`!
- If `w₁ = w₂`, `{p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ(·, w₁) p.1 = Δ(·, w₁) p.2}` is in exact
  sign-preserving bijection with `S`! -/
theorem p1bStep3_uniDrv_constShift_stability_self_and_cross
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (Δ : SmoothCap4D b)
    (hint : ∀ x y : ClosedD2, x ≠ y → Δ.disc.core x = Δ.disc.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → Δ.disc.core x = Δ.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) x.1 y.1 ≠ 0)
    {r_bound : ℝ} (hr_bound : 0 < r_bound) :
    let S : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ Δ.disc.core p.1 = Δ.disc.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      (∀ w : Euc2, ‖w‖ < ε →
        ∃ e : S ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, w))},
          ∀ p : S,
            dist (e p).1 p.1 < r_bound ∧
            manifoldTransverseSign4D orient
              (fun u => Δ.disc.extMap (euc2ProdToEuc4 (u, w)))
              (fun v => Δ.disc.extMap (euc2ProdToEuc4 (v, w))) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) p.1.1.1 p.1.2.1) ∧
      (∀ w₁ w₂ : Euc2, ‖w₁‖ < ε → ‖w₂‖ < ε → w₁ ≠ w₂ →
        ∃ e : S ≃ {p : ClosedD2 × ClosedD2 |
            Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))},
          ∀ p : S,
            dist (e p).1 p.1 < r_bound ∧
            manifoldTransverseSign4D orient
              (fun u => Δ.disc.extMap (euc2ProdToEuc4 (u, w₁)))
              (fun v => Δ.disc.extMap (euc2ProdToEuc4 (v, w₂))) (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) p.1.1.1 p.1.2.1) := by
  classical
  intro S
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Uniform local 4D injectivity of `Δ.disc.extMap` around `ClosedD2 × {0}` (prevents ALL near-diagonal hits)!
  have hLoc4D : ∀ u₀ : ClosedD2, ∃ δ : ℝ, 0 < δ ∧
      Set.InjOn Δ.disc.extMap (Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) δ) := fun u₀ => by
    obtain ⟨B, ph, hB_open, hz₀_B, hB_src, hB_eq, _, _⟩ :=
      local_4d_immersion_chart Δ.disc.contMDiff_extMap
        (Δ.bij_fderiv (u₀, ⟨0, mem_closedBall_self zero_le_one⟩))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hB_open _ hz₀_B
    refine ⟨δ, hδ_pos, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
    have h1 := (hB_eq z₁ (hδ_sub hz₁)).2
    have h2 := (hB_eq z₂ (hδ_sub hz₂)).2
    have hph : ph z₁ = ph z₂ := h1.trans ((congrArg _ hEq).trans h2.symm)
    exact (ph.left_inv (hB_src (hδ_sub hz₁))).symm.trans ((congrArg ph.symm hph).trans (ph.left_inv (hB_src (hδ_sub hz₂))))
  choose δL hδL_pos hδL_inj using hLoc4D
  obtain ⟨tU, htU_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).elim_finite_subcover
    (fun u₀ : ClosedD2 => Metric.ball u₀ (δL u₀ / 4)) (fun _ => isOpen_ball)
    (fun u _ => mem_iUnion.mpr ⟨u, mem_ball_self (by linarith [hδL_pos u])⟩)
  have htU_ne : tU.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := htU_cov (mem_univ (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))
    simp [hemp] at this
  let δ_inj : ℝ := tU.inf' htU_ne (fun u₀ => δL u₀ / 4)
  have hδinj_pos : 0 < δ_inj := (Finset.lt_inf'_iff htU_ne).mpr fun u₀ _ => by linarith [hδL_pos u₀]
  have hUnif_inj : ∀ (x y : ClosedD2) (w₁ w₂ : Euc2),
      ‖x.1 - y.1‖ < δ_inj → ‖w₁‖ < δ_inj → ‖w₂‖ < δ_inj →
      Δ.disc.extMap (euc2ProdToEuc4 (x.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (y.1, w₂)) →
      x = y ∧ w₁ = w₂ := by
    intro x y w₁ w₂ hxy hw₁ hw₂ hEq
    obtain ⟨u₀, hu₀_t, hxu₀⟩ := mem_iUnion₂.mp (htU_cov (mem_univ x))
    have hδ_le : δ_inj ≤ δL u₀ / 4 := Finset.inf'_le _ hu₀_t
    have hnorm4 (a b : Euc2) : ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
      have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
    have hx_mem : euc2ProdToEuc4 (x.1, w₁) ∈ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) (δL u₀) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (x.1, w₁) - euc2ProdToEuc4 (u₀.1, 0) = euc2ProdToEuc4 (x.1 - u₀.1, w₁) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hx_d : ‖x.1 - u₀.1‖ < δL u₀ / 4 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hxu₀
      linarith [hnorm4 (x.1 - u₀.1) w₁]
    have hy_mem : euc2ProdToEuc4 (y.1, w₂) ∈ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) (δL u₀) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (y.1, w₂) - euc2ProdToEuc4 (u₀.1, 0) = euc2ProdToEuc4 (y.1 - u₀.1, w₂) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hx_d : ‖x.1 - u₀.1‖ < δL u₀ / 4 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hxu₀
      have hy_d : ‖y.1 - u₀.1‖ ≤ ‖x.1 - y.1‖ + ‖x.1 - u₀.1‖ := by
        rw [norm_sub_rev x.1 y.1]
        simpa [sub_add_sub_cancel] using norm_add_le (y.1 - x.1) (x.1 - u₀.1)
      linarith [hnorm4 (y.1 - u₀.1) w₂]
    have h4 := hδL_inj u₀ hx_mem hy_mem hEq
    have hp := congrArg euc4ToEuc2Prod h4
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    exact ⟨Subtype.ext (Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩
  -- `S` is compact since every off-diagonal self-DP has `δ_inj ≤ ‖p.1 - p.2‖`!
  have hS_sep : ∀ p ∈ S, δ_inj ≤ ‖(p.1 : Euc2) - (p.2 : Euc2)‖ := fun p hp => by
    by_contra hlt
    have hEq : Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, 0)) := by
      change discCoreMap4D Δ.disc p.1.1 = discCoreMap4D Δ.disc p.2.1
      rw [discCoreMap4D_eq_core Δ.disc p.1, discCoreMap4D_eq_core Δ.disc p.2]; exact hp.2
    exact hp.1 (hUnif_inj p.1 p.2 0 0 (not_le.mp hlt) (by simpa using hδinj_pos) (by simpa using hδinj_pos) hEq).1
  have hS_eq : S = {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(p.1 : Euc2) - (p.2 : Euc2)‖ ∧ Δ.disc.core p.1 = Δ.disc.core p.2} := by
    ext p; constructor
    · intro hp; exact ⟨hS_sep p hp, hp.2⟩
    · rintro ⟨hge, hEq⟩; refine ⟨fun h => ?_, hEq⟩; rw [h, sub_self, norm_zero] at hge; linarith
  have hS_cpt : IsCompact S := by
    rw [hS_eq]
    exact ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).inter
      (isClosed_eq (Δ.disc.core.continuous.comp continuous_fst) (Δ.disc.core.continuous.comp continuous_snd))).isCompact
  -- Local stability around each `p ∈ S` (staying off-diagonal: `ρ < dist p.1 p.2 / 2`!).
  have hloc : ∀ p : S, ∃ (ρ ε_p : ℝ), 0 < ρ ∧ ρ ≤ min r_bound (dist p.1.1 p.1.2 / 4) ∧ 0 < ε_p ∧
      ∀ w₁ w₂ : Euc2, ‖w₁‖ < ε_p → ‖w₂‖ < ε_p →
        ∃ q : ClosedD2 × ClosedD2,
          q.1.1 ∈ Metric.ball p.1.1.1 ρ ∧ q.2.1 ∈ Metric.ball p.1.2.1 ρ ∧
          q.1 ≠ q.2 ∧
          Δ.disc.extMap (euc2ProdToEuc4 (q.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (q.2.1, w₂)) ∧
          manifoldTransverseSign4D orient
            (fun u => Δ.disc.extMap (euc2ProdToEuc4 (u, w₁)))
            (fun v => Δ.disc.extMap (euc2ProdToEuc4 (v, w₂))) q.1.1 q.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) p.1.1.1 p.1.2.1 ∧
          ∀ q' : ClosedD2 × ClosedD2,
            q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ → q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ →
            Δ.disc.extMap (euc2ProdToEuc4 (q'.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (q'.2.1, w₂)) →
            q' = q := fun p => by
    have hEq0 : Δ.disc.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = Δ.disc.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      change discCoreMap4D Δ.disc p.1.1.1 = discCoreMap4D Δ.disc p.1.2.1
      rw [discCoreMap4D_eq_core Δ.disc p.1.1, discCoreMap4D_eq_core Δ.disc p.1.2]; exact p.2.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
        Δ.disc.contMDiff_extMap Δ.disc.contMDiff_extMap hEq0 (htransv p.1.1 p.1.2 p.2.1 p.2.2)
    have ⟨hn1, hn2⟩ := hint p.1.1 p.1.2 p.2.1 p.2.2
    have hdp_pos : 0 < dist p.1.1 p.1.2 := dist_pos.mpr p.2.1
    let ρ : ℝ := min (min ρ_st (min r_bound (dist p.1.1 p.1.2 / 4))) (min ((1 - ‖p.1.1.1‖) / 2) ((1 - ‖p.1.2.1‖) / 2))
    have hρ_pos : 0 < ρ := lt_min (lt_min hρ_st (lt_min hr_bound (by linarith))) (lt_min (by linarith) (by linarith))
    have hρ_le_st : ρ ≤ ρ_st := (min_le_left _ _).trans (min_le_left _ _)
    have hρ_le_rb : ρ ≤ min r_bound (dist p.1.1 p.1.2 / 4) := (min_le_left _ _).trans (min_le_right _ _)
    let K_ring : Set (Euc2 × Euc2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \
        (Metric.ball p.1.1.1 ρ ×ˢ Metric.ball p.1.2.1 ρ)
    have hKring_cpt : IsCompact K_ring :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (isOpen_ball.prod isOpen_ball)
    obtain ⟨ε_r, hε_r_pos, hε_r_disj⟩ := compact_disj_const_shift
      (F₁ := fun (x : Euc2) (w : Euc2) => Δ.disc.extMap (euc2ProdToEuc4 (x, w)))
      (F₂ := fun (y : Euc2) (w : Euc2) => Δ.disc.extMap (euc2ProdToEuc4 (y, w)))
      (Δ.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      (Δ.disc.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous)
      hKring_cpt (fun q hq hEq => by
        obtain ⟨q₀, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
          (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
        have hqp : q = (p.1.1.1, p.1.2.1) :=
          (huniq0 q hq.1.1 hq.1.2 hEq).trans
            (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
        exact hq.2 (hqp ▸ ⟨mem_ball_self hρ_pos, mem_ball_self hρ_pos⟩))
    refine ⟨ρ, min ε_st ε_r, hρ_pos, hρ_le_rb, lt_min hε_st hε_r_pos, fun w₁ w₂ hw₁ hw₂ => ?_⟩
    obtain ⟨q0, hq1, hq2, hqEq, hqSgn, hqUniq⟩ := hstab (fun _ => w₁) (fun _ => w₂) contDiff_const contDiff_const
      (fun _ _ => by simp [lt_of_lt_of_le hw₁ (min_le_left _ _), hε_st])
      (fun _ _ => by simp [lt_of_lt_of_le hw₂ (min_le_left _ _), hε_st])
    have hq_in_ρ : q0.1 ∈ Metric.ball p.1.1.1 ρ ∧ q0.2 ∈ Metric.ball p.1.2.1 ρ := by
      by_contra hnot
      exact hε_r_disj q0 ⟨⟨ball_subset_closedBall hq1, ball_subset_closedBall hq2⟩, hnot⟩ w₁ w₂
        (lt_of_lt_of_le hw₁ (min_le_right _ _)) (lt_of_lt_of_le hw₂ (min_le_right _ _)) hqEq
    have hq1_lt1 : ‖q0.1‖ < 1 := by
      have h1 : ‖q0.1 - p.1.1.1‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in_ρ.1
      have h2 : ρ ≤ (1 - ‖p.1.1.1‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [norm_sub_norm_le q0.1 p.1.1.1]
    have hq2_lt1 : ‖q0.2‖ < 1 := by
      have h1 : ‖q0.2 - p.1.2.1‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hq_in_ρ.2
      have h2 : ρ ≤ (1 - ‖p.1.2.1‖) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [norm_sub_norm_le q0.2 p.1.2.1]
    let q : ClosedD2 × ClosedD2 :=
      (⟨q0.1, mem_closedBall_zero_iff.mpr hq1_lt1.le⟩, ⟨q0.2, mem_closedBall_zero_iff.mpr hq2_lt1.le⟩)
    have hq_ne : q.1 ≠ q.2 := fun hEq_q => by
      have htri : dist p.1.1 p.1.2 ≤ dist p.1.1 q.1 + dist q.2 p.1.2 := by
        rw [← hEq_q]; exact dist_triangle _ _ _
      have hd1 : dist p.1.1 q.1 < ρ := by rw [dist_comm]; exact hq_in_ρ.1
      have hd2 : dist q.2 p.1.2 < ρ := hq_in_ρ.2
      have hle4 : ρ ≤ dist p.1.1 p.1.2 / 4 := hρ_le_rb.trans (min_le_right _ _)
      linarith
    refine ⟨q, hq_in_ρ.1, hq_in_ρ.2, hq_ne, hqEq, hqSgn, fun q' hq'1 hq'2 hq'Eq => ?_⟩
    have h1 := hqUniq (q'.1.1, q'.2.1) (Metric.closedBall_subset_closedBall hρ_le_st hq'1)
      (Metric.closedBall_subset_closedBall hρ_le_st hq'2) hq'Eq
    exact Prod.ext (Subtype.ext (Prod.mk.inj h1).1) (Subtype.ext (Prod.mk.inj h1).2)
  choose ρL εL hρL_pos hρL_rb hεL_pos hloc_spec using hloc
  -- Finiteness of `S`!
  have hS_fin : S.Finite := by
    obtain ⟨t, ht_cov⟩ := hS_cpt.elim_finite_subcover (fun p : S => Metric.ball p.1 (ρL p))
      (fun _ => isOpen_ball) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hρL_pos ⟨p, hp⟩)⟩)
    refine (t.finite_toSet.image (fun p : S => p.1)).subset fun x hx => ?_
    obtain ⟨p, hp_t, hx_ball⟩ := mem_iUnion₂.mp (ht_cov hx)
    obtain ⟨q₀, _, _, _, _, _, huniq0⟩ := hloc_spec p 0 0 (by simpa using hεL_pos p) (by simpa using hεL_pos p)
    have hx_d : dist x.1 p.1.1 < ρL p ∧ dist x.2 p.1.2 < ρL p := by
      simpa [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hx_ball
    have hEq_x : Δ.disc.extMap (euc2ProdToEuc4 (x.1.1, 0)) = Δ.disc.extMap (euc2ProdToEuc4 (x.2.1, 0)) := by
      change discCoreMap4D Δ.disc x.1.1 = discCoreMap4D Δ.disc x.2.1
      rw [discCoreMap4D_eq_core Δ.disc x.1, discCoreMap4D_eq_core Δ.disc x.2]; exact hx.2
    have hEq_p : Δ.disc.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = Δ.disc.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      change discCoreMap4D Δ.disc p.1.1.1 = discCoreMap4D Δ.disc p.1.2.1
      rw [discCoreMap4D_eq_core Δ.disc p.1.1, discCoreMap4D_eq_core Δ.disc p.1.2]; exact p.2.2
    have hxp : x = p.1 :=
      (huniq0 x (ball_subset_closedBall hx_d.1) (ball_subset_closedBall hx_d.2) hEq_x).trans
        (huniq0 p.1 (mem_closedBall_self (hρL_pos p).le) (mem_closedBall_self (hρL_pos p).le) hEq_p).symm
    exact ⟨p, hp_t, hxp.symm⟩
  have : Fintype S := hS_fin.fintype
  -- Shrink radii `r_p` so `closedBall p (r_p p)` are pairwise disjoint!
  have hPair_sep : ∀ p : S, ∃ d : ℝ, 0 < d ∧ d ≤ ρL p ∧
      ∀ p' : S, p' ≠ p → d < dist p.1 p'.1 / 2 := fun p => by
    let S_oth : Finset S := Finset.univ.erase p
    have hpos : ∀ q ∈ S_oth, 0 < dist p.1 q.1 / 4 := fun q hq =>
      div_pos (dist_pos.mpr (fun h => (Finset.ne_of_mem_erase hq) (Subtype.ext h.symm))) (by norm_num)
    let d : ℝ := S_oth.fold min (ρL p) (fun q => dist p.1 q.1 / 4)
    have hd_gen : ∀ s : Finset S, (∀ q ∈ s, 0 < dist p.1 q.1 / 4) →
        0 < s.fold min (ρL p) (fun q => dist p.1 q.1 / 4) ∧
        s.fold min (ρL p) (fun q => dist p.1 q.1 / 4) ≤ ρL p ∧
        ∀ q ∈ s, s.fold min (ρL p) (fun q => dist p.1 q.1 / 4) ≤ dist p.1 q.1 / 4 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨hρL_pos p, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        have ih' := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
        refine ⟨lt_min (hs a (Finset.mem_insert_self _ _)) ih'.1, (min_le_right _ _).trans ih'.2.1, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih'.2.2 b hbs)
    obtain ⟨hd_pos, hd_le, hd_oth⟩ := hd_gen S_oth hpos
    refine ⟨d, hd_pos, hd_le, fun p' hne => ?_⟩
    have hmem : p' ∈ S_oth := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p'⟩
    have hdist_pos : 0 < dist p.1 p'.1 := dist_pos.mpr (fun h => hne (Subtype.ext h.symm))
    linarith [hd_oth p' hmem]
  choose r_p hrp_pos hrp_le hrp_sep using hPair_sep
  -- Off-diagonal complement `K_out := {δ_inj ≤ ‖q.1 - q.2‖} \ ⋃ p ∈ S, ball p (r_p p)`!
  let K_out : Set (ClosedD2 × ClosedD2) :=
    {q | δ_inj ≤ ‖(q.1 : Euc2) - (q.2 : Euc2)‖} \ ⋃ p : S, Metric.ball p.1 (r_p p)
  have hKout_cpt : IsCompact K_out :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm)).sdiff
      (isOpen_iUnion fun _ => isOpen_ball)).isCompact
  obtain ⟨ε_out, hε_out_pos, hε_out_disj⟩ := compact_disj_const_shift
    (F₁ := fun (x : ClosedD2) (w : Euc2) => Δ.disc.extMap (euc2ProdToEuc4 (x.1, w)))
    (F₂ := fun (y : ClosedD2) (w : Euc2) => Δ.disc.extMap (euc2ProdToEuc4 (y.1, w)))
    (Δ.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (Δ.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hKout_cpt (fun q hq hEq => by
      have hne : q.1 ≠ q.2 := fun h => by
        have hge : δ_inj ≤ ‖(q.1 : Euc2) - (q.2 : Euc2)‖ := hq.1
        rw [h, sub_self, norm_zero] at hge; linarith
      have hqS : q ∈ S := ⟨hne, by
        rw [← discCoreMap4D_eq_core Δ.disc q.1, ← discCoreMap4D_eq_core Δ.disc q.2]; exact hEq⟩
      exact hq.2 (mem_iUnion.mpr ⟨⟨q, hqS⟩, mem_ball_self (hrp_pos ⟨q, hqS⟩)⟩))
  have hRing_p : ∀ p : S, ∃ ε_rp : ℝ, 0 < ε_rp ∧
      ∀ w₁ w₂ : Euc2, ‖w₁‖ < ε_rp → ‖w₂‖ < ε_rp →
        ∀ q : ClosedD2 × ClosedD2, q ∈ Metric.closedBall p.1 (ρL p) → r_p p ≤ dist q p.1 →
          Δ.disc.extMap (euc2ProdToEuc4 (q.1.1, w₁)) ≠ Δ.disc.extMap (euc2ProdToEuc4 (q.2.1, w₂)) := fun p => by
    let Kp : Set (ClosedD2 × ClosedD2) := Metric.closedBall p.1 (ρL p) \ Metric.ball p.1 (r_p p)
    have hKp_cpt : IsCompact Kp := (Metric.isClosed_closedBall.sdiff isOpen_ball).isCompact
    obtain ⟨ε_rp, hε_rp_pos, hε_rp_disj⟩ := compact_disj_const_shift
      (F₁ := fun (x : ClosedD2) (w : Euc2) => Δ.disc.extMap (euc2ProdToEuc4 (x.1, w)))
      (F₂ := fun (y : ClosedD2) (w : Euc2) => Δ.disc.extMap (euc2ProdToEuc4 (y.1, w)))
      (Δ.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      (Δ.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hKp_cpt (fun q hq hEq => by
        obtain ⟨q₀, _, _, _, _, _, huniq0⟩ := hloc_spec p 0 0 (by simpa using hεL_pos p) (by simpa using hεL_pos p)
        have hq_d : dist q.1 p.1.1 ≤ ρL p ∧ dist q.2 p.1.2 ≤ ρL p := by
          simpa [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] using hq.1
        have hEq_p : Δ.disc.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = Δ.disc.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
          change discCoreMap4D Δ.disc p.1.1.1 = discCoreMap4D Δ.disc p.1.2.1
          rw [discCoreMap4D_eq_core Δ.disc p.1.1, discCoreMap4D_eq_core Δ.disc p.1.2]; exact p.2.2
        have hqp : q = p.1 :=
          (huniq0 q hq_d.1 hq_d.2 hEq).trans
            (huniq0 p.1 (mem_closedBall_self (hρL_pos p).le) (mem_closedBall_self (hρL_pos p).le) hEq_p).symm
        exact hq.2 (hqp ▸ mem_ball_self (hrp_pos p)))
    exact ⟨ε_rp, hε_rp_pos, fun w₁ w₂ hw₁ hw₂ q hq1 hq2 =>
      hε_rp_disj q ⟨hq1, by simpa [Metric.mem_ball, not_lt] using hq2⟩ w₁ w₂ hw₁ hw₂⟩
  choose ε_rp hεrp_pos hεrp_spec using hRing_p
  obtain ⟨hε_all_pos, hε_all_base, hε_all_p⟩ := finset_fold_min_pos (min ε_out δ_inj)
    (fun p : S => min (εL p) (ε_rp p))
    (lt_min hε_out_pos hδinj_pos) (fun p => lt_min (hεL_pos p) (hεrp_pos p))
  let ε : ℝ := Finset.univ.fold min (min ε_out δ_inj) (fun p : S => min (εL p) (ε_rp p))
  -- Common builder for any `(w₁, w₂)` with `‖w₁‖, ‖w₂‖ < ε` on off-diagonal pairs!
  have hOffDiag : ∀ (w₁ w₂ : Euc2), ‖w₁‖ < ε → ‖w₂‖ < ε →
      ∃ e : S ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))},
        ∀ p : S,
          dist (e p).1 p.1 < r_bound ∧
          manifoldTransverseSign4D orient
            (fun u => Δ.disc.extMap (euc2ProdToEuc4 (u, w₁)))
            (fun v => Δ.disc.extMap (euc2ProdToEuc4 (v, w₂))) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) p.1.1.1 p.1.2.1 := by
    intro w₁ w₂ hw₁ hw₂
    let T : Set (ClosedD2 × ClosedD2) :=
      {p | p.1 ≠ p.2 ∧ Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))}
    have hPick : ∀ p : S, ∃ q : T, dist q.1 p.1 < r_p p ∧
        manifoldTransverseSign4D orient
          (fun u => Δ.disc.extMap (euc2ProdToEuc4 (u, w₁)))
          (fun v => Δ.disc.extMap (euc2ProdToEuc4 (v, w₂))) q.1.1.1 q.1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D Δ.disc) (discCoreMap4D Δ.disc) p.1.1.1 p.1.2.1 ∧
        ∀ q' : T, dist q'.1 p.1 < r_p p → q' = q := fun p => by
      have hw₁L : ‖w₁‖ < εL p := lt_of_lt_of_le hw₁ ((hε_all_p p).trans (min_le_left _ _))
      have hw₂L : ‖w₂‖ < εL p := lt_of_lt_of_le hw₂ ((hε_all_p p).trans (min_le_left _ _))
      have hw₁r : ‖w₁‖ < ε_rp p := lt_of_lt_of_le hw₁ ((hε_all_p p).trans (min_le_right _ _))
      have hw₂r : ‖w₂‖ < ε_rp p := lt_of_lt_of_le hw₂ ((hε_all_p p).trans (min_le_right _ _))
      obtain ⟨q, hq1, hq2, hq_ne, hqEq, hqSgn, hqUniq⟩ := hloc_spec p w₁ w₂ hw₁L hw₂L
      have hq_cl : q ∈ Metric.closedBall p.1 (ρL p) := by
        rw [Metric.mem_closedBall, Prod.dist_eq]
        exact max_le (ball_subset_closedBall hq1) (ball_subset_closedBall hq2)
      have hq_lt : dist q p.1 < r_p p := by
        by_contra hge; push Not at hge
        exact hεrp_spec p w₁ w₂ hw₁r hw₂r q hq_cl hge hqEq
      refine ⟨⟨q, hq_ne, hqEq⟩, hq_lt, hqSgn, fun q' hq' => Subtype.ext ?_⟩
      have hq'd : dist q'.1.1 p.1.1 < r_p p ∧ dist q'.1.2 p.1.2 < r_p p := by
        simpa [Prod.dist_eq, max_lt_iff] using hq'
      exact hqUniq q'.1 (le_trans hq'd.1.le (hrp_le p)) (le_trans hq'd.2.le (hrp_le p)) q'.2.2
    choose f hf_dist hf_sgn hf_uniq using hPick
    have hf_inj : Injective f := fun p₁ p₂ hEq => by
      by_contra hne
      have h1 := hf_dist p₁; have h2 := hf_dist p₂; rw [hEq] at h1
      have htri : dist p₁.1 p₂.1 ≤ dist p₁.1 (f p₂).1 + dist (f p₂).1 p₂.1 := dist_triangle _ _ _
      rw [dist_comm p₁.1 (f p₂).1] at htri
      have hs1 := hrp_sep p₁ p₂ (Ne.symm hne)
      have hs2 := hrp_sep p₂ p₁ hne
      rw [dist_comm p₂.1 p₁.1] at hs2
      linarith
    have hf_surj : Surjective f := fun q => by
      have hsep : δ_inj ≤ ‖(q.1.1 : Euc2) - (q.1.2 : Euc2)‖ := by
        by_contra hlt
        exact q.2.1 (hUnif_inj q.1.1 q.1.2 w₁ w₂ (not_le.mp hlt)
          (lt_of_lt_of_le hw₁ (hε_all_base.trans (min_le_right _ _)))
          (lt_of_lt_of_le hw₂ (hε_all_base.trans (min_le_right _ _))) q.2.2).1
      have hnotOut : q.1 ∉ K_out := fun hK =>
        hε_out_disj q.1 hK w₁ w₂
          (lt_of_lt_of_le hw₁ (hε_all_base.trans (min_le_left _ _)))
          (lt_of_lt_of_le hw₂ (hε_all_base.trans (min_le_left _ _))) q.2.2
      have hmem : q.1 ∈ ⋃ p : S, Metric.ball p.1 (r_p p) := by
        by_contra hni; exact hnotOut ⟨hsep, hni⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp hmem
      exact ⟨p, (hf_uniq p q (Metric.mem_ball.mp hp)).symm⟩
    exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun p =>
      ⟨lt_of_lt_of_le (hf_dist p) ((hrp_le p).trans ((hρL_rb p).trans (min_le_left _ _))), hf_sgn p⟩⟩
  refine ⟨hS_fin, ε, hε_all_pos, fun w hw => hOffDiag w w hw hw, fun w₁ w₂ hw₁ hw₂ hne => ?_⟩
  obtain ⟨e, he⟩ := hOffDiag w₁ w₂ hw₁ hw₂
  -- When `w₁ ≠ w₂`, `q.1 = q.2` is impossible by `hUnif_inj`, so `{p.1 ≠ p.2 ∧ ...} = {...}`!
  let e_id : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))} ≃
    {p : ClosedD2 × ClosedD2 |
      Δ.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = Δ.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))} :=
    { toFun := fun q => ⟨q.1, q.2.2⟩
      invFun := fun q => ⟨q.1, fun hEq => hne (hUnif_inj q.1.1 q.1.2 w₁ w₂
        (by rw [hEq, sub_self, norm_zero]; exact hδinj_pos)
        (lt_of_lt_of_le hw₁ (hε_all_base.trans (min_le_right _ _)))
        (lt_of_lt_of_le hw₂ (hε_all_base.trans (min_le_right _ _))) q.2).2, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.trans e_id, fun p => he p⟩

end ConstShiftStability

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_openD2_sdiff_finite_isPreconnected
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_Dcz_orientation_sign
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_stage2Dual_F_patch_sign
#print axioms Poincare4DModern.Core.SmoothCap4D.shiftNormal
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_constShift_stability_disc
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_constShift_stability_self_and_cross

