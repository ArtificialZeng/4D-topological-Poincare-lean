import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

open scoped Manifold ContDiff InnerProductSpace Classical
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-- Helper: `‖r2bTorusUnpackTheta z - e₀‖² + ‖r2bTorusUnpackPhi z - e₀‖²` has nonzero `fderiv` at
every point `z = torusThickMap θ_s φ_s w` with `(θ_s, φ_s) ∈ torusPuncturedBdry` (`Q = 1/16`). -/
lemma bdyV2_r2bTorusQ_fderiv_ne_zero {θ_s φ_s w : BoundaryS1}
    (hseam : (θ_s, φ_s) ∈ torusPuncturedBdry) :
    fderiv ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) ≠ 0 := by
  have hQeq : ‖θ_s.1 - torusBaseE0‖ ^ 2 + ‖φ_s.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hseam
  have hw0 : -4 < w.1 0 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
    linarith [(abs_le.mp this).1]
  have hw1 : -4 < w.1 1 := by
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
    linarith [(abs_le.mp this).1]
  -- Parameterize the two tangent curves in `θ` and `φ` through `torusThickMap θ_s φ_s w`:
  let γ₁ : ℝ → Euc4 := fun t => torusThickMap (rotAngle2D t θ_s.1) φ_s.1 w.1
  let γ₂ : ℝ → Euc4 := fun t => torusThickMap θ_s.1 (rotAngle2D t φ_s.1) w.1
  have hrot_cd (u : Euc 2) : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t u) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
    · exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)
  have hγ₁_cd : ContDiff ℝ ∞ γ₁ :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 0))).smul (hrot_cd θ_s.1)).prodMk
        (contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 1) • φ_s.1)))
  have hγ₂_cd : ContDiff ℝ ∞ γ₂ :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 0) • θ_s.1)).prodMk
        ((contDiff_const (c := (1 + (1 / 4 : ℝ) * w.1 1))).smul (hrot_cd φ_s.1)))
  have hQ_eval (θ φ : BoundaryS1) : r2bTorusQ (torusThickMap θ.1 φ.1 w.1) =
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := by
    obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hw0 hw1
    simp [r2bTorusQ, hθ, hφ]
  have hnorm_sub_rot (u : Euc 2) (hu : ‖u‖ = 1) (t : ℝ) :
      ‖rotAngle2D t u - torusBaseE0‖ ^ 2 = 2 - 2 * (Real.cos t * u 0 - Real.sin t * u 1) := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq u
      rw [Fin.sum_univ_two, hu, one_pow] at this
      simpa [Real.norm_eq_abs, sq_abs] using this.symm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    have hcs := Real.cos_sq_add_sin_sq t
    nlinarith
  have hderiv1 : HasDerivAt (r2bTorusQ ∘ γ₁) (2 * θ_s.1 1) 0 := by
    have hfun : (r2bTorusQ ∘ γ₁) = fun t : ℝ =>
        (2 - 2 * (Real.cos t * θ_s.1 0 - Real.sin t * θ_s.1 1)) + ‖φ_s.1 - torusBaseE0‖ ^ 2 := by
      funext t
      let θt : BoundaryS1 := ⟨rotAngle2D t θ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      change r2bTorusQ (torusThickMap θt.1 φ_s.1 w.1) = _
      rw [hQ_eval θt φ_s, hnorm_sub_rot θ_s.1 (norm_eq_one_of_boundaryS1 θ_s) t]
    rw [hfun]
    have hd := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
      ((((Real.hasDerivAt_cos 0).mul_const (θ_s.1 0)).sub
        ((Real.hasDerivAt_sin 0).mul_const (θ_s.1 1))).const_mul 2)).add
      (hasDerivAt_const (0 : ℝ) (‖φ_s.1 - torusBaseE0‖ ^ 2))
    convert hd using 1; simp
  have hderiv2 : HasDerivAt (r2bTorusQ ∘ γ₂) (2 * φ_s.1 1) 0 := by
    have hfun : (r2bTorusQ ∘ γ₂) = fun t : ℝ =>
        ‖θ_s.1 - torusBaseE0‖ ^ 2 + (2 - 2 * (Real.cos t * φ_s.1 0 - Real.sin t * φ_s.1 1)) := by
      funext t
      let φt : BoundaryS1 := ⟨rotAngle2D t φ_s.1, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_eq_one_of_boundaryS1]⟩
      change r2bTorusQ (torusThickMap θ_s.1 φt.1 w.1) = _
      rw [hQ_eval θ_s φt, hnorm_sub_rot φ_s.1 (norm_eq_one_of_boundaryS1 φ_s) t]
    rw [hfun]
    have hd := (hasDerivAt_const (0 : ℝ) (‖θ_s.1 - torusBaseE0‖ ^ 2)).add
      ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
        ((((Real.hasDerivAt_cos 0).mul_const (φ_s.1 0)).sub
          ((Real.hasDerivAt_sin 0).mul_const (φ_s.1 1))).const_mul 2))
    convert hd using 1; simp
  have hQ_diff : DifferentiableAt ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) := by
    have hdom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0 hw1).1
    have hth_cd : ContDiffAt ℝ ∞ r2bTorusUnpackTheta (torusThickMap θ_s.1 φ_s.1 w.1) := by
      unfold r2bTorusUnpackTheta
      exact ((euc4FstCLM.contDiff.contDiffAt.norm ℝ hdom.1).inv (norm_ne_zero_iff.mpr hdom.1)).smul
        euc4FstCLM.contDiff.contDiffAt
    have hph_cd : ContDiffAt ℝ ∞ r2bTorusUnpackPhi (torusThickMap θ_s.1 φ_s.1 w.1) := by
      unfold r2bTorusUnpackPhi
      exact ((euc4SndCLM.contDiff.contDiffAt.norm ℝ hdom.2).inv (norm_ne_zero_iff.mpr hdom.2)).smul
        euc4SndCLM.contDiff.contDiffAt
    have hcd : ContDiffAt ℝ ∞ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1) :=
      ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hth_cd.sub contDiffAt_const)).add
        ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hph_cd.sub contDiffAt_const))
    exact hcd.differentiableAt (by simp)
  intro hzero
  have hγ₁0 : γ₁ 0 = torusThickMap θ_s.1 φ_s.1 w.1 := by simp [γ₁, rotAngle2D_zero]
  have hγ₂0 : γ₂ 0 = torusThickMap θ_s.1 φ_s.1 w.1 := by simp [γ₂, rotAngle2D_zero]
  have h10 : 2 * θ_s.1 1 = 0 := by
    have hQ1 : HasFDerivAt r2bTorusQ (fderiv ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1)) (γ₁ 0) := by rw [hγ₁0]; exact hQ_diff.hasFDerivAt
    have hc := hQ1.comp_hasDerivAt 0 (hγ₁_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
    rw [hzero, zero_apply] at hc
    exact hderiv1.unique hc
  have h20 : 2 * φ_s.1 1 = 0 := by
    have hQ2 : HasFDerivAt r2bTorusQ (fderiv ℝ r2bTorusQ (torusThickMap θ_s.1 φ_s.1 w.1)) (γ₂ 0) := by rw [hγ₂0]; exact hQ_diff.hasFDerivAt
    have hc := hQ2.comp_hasDerivAt 0 (hγ₂_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt
    rw [hzero, zero_apply] at hc
    exact hderiv2.unique hc
  have hθ1 : θ_s.1 1 = 0 := by linarith
  have hφ1 : φ_s.1 1 = 0 := by linarith
  have hθ0_sq : θ_s.1 0 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq θ_s.1
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 θ_s, one_pow, hθ1] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hφ0_sq : φ_s.1 0 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq φ_s.1
    rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 φ_s, one_pow, hφ1] at this
    simpa [Real.norm_eq_abs, sq_abs] using this.symm
  have hθ_cases : θ_s.1 0 = 1 ∨ θ_s.1 0 = -1 := sq_eq_one_iff.mp hθ0_sq
  have hφ_cases : φ_s.1 0 = 1 ∨ φ_s.1 0 = -1 := sq_eq_one_iff.mp hφ0_sq
  have hdθ : ‖θ_s.1 - torusBaseE0‖ ^ 2 = (θ_s.1 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusBaseE0, hθ1, Real.norm_eq_abs, sq_abs]
  have hdφ : ‖φ_s.1 - torusBaseE0‖ ^ 2 = (φ_s.1 0 - 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [torusBaseE0, hφ1, Real.norm_eq_abs, sq_abs]
  rw [hdθ, hdφ] at hQeq
  rcases hθ_cases with h | h <;> rcases hφ_cases with h' | h' <;> rw [h, h'] at hQeq <;> norm_num at hQeq


section SeamRadialStrip

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1200000 in
/-- **Reusable Seam Radial-Strip Clearance (`bdyV2_seam_radial_strip_avoids_torus`)**:
At ANY puncture seam point `u_s = u_c + δ_c • e_rad` (`‖e_rad‖ = 1`) where `F` and `G` glue along
`‖u - u_c‖ = δ_c` preserving normal fiber `v ∈ ClosedD2` and `F (u, v) ∉ G '' modelPuncturedTorus4D`
for `‖u - u_c‖ > δ_c, ‖v‖ ≤ 1`, there exist uniform `t₀, ε₀ > 0` such that on the ENTIRE rectangle
`0 ≤ t ≤ t₀, 0 < s ≤ ε₀, w ∈ BoundaryS1`,
`F (euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D`!
Reusable identically for BOTH Stage-1 seams AND Stage-2 seams! -/
theorem bdyV2_seam_radial_strip_avoids_torus
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_dom : modelPuncturedTorus4D ⊆ UG)
    (hG_inj : Set.InjOn G modelPuncturedTorus4D)
    {u_c e_rad : Euc 2} {δ_c : ℝ} (hδc0 : 0 < δ_c) (herad : ‖e_rad‖ = 1)
    {seamParam : BoundaryS1 ≃ₜ torusPuncturedBdry}
    (hglue : ∀ (α : BoundaryS1) (v : ClosedD2),
      euc2ProdToEuc4 (u_c + δ_c • α.1, v.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + δ_c • α.1, v.1)) =
        G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1))
    {t_max : ℝ} (htmax0 : 0 < t_max)
    (houtside : ∀ (t : ℝ), 0 < t → t ≤ t_max → ∀ v : ClosedD2,
      euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1) ∈ UF ∧
      F (euc2ProdToEuc4 (u_c + (δ_c + t) • e_rad, v.1)) ∉ G '' modelPuncturedTorus4D) :
    let u_s : Euc 2 := u_c + δ_c • e_rad
    ∃ (t₀ ε₀ : ℝ), 0 < t₀ ∧ t₀ ≤ t_max ∧ 0 < ε₀ ∧
      ∀ (t : ℝ), 0 ≤ t → t ≤ t₀ → ∀ (s : ℝ), 0 < s → s ≤ ε₀ → ∀ w : BoundaryS1,
        euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1) ∈ UF ∧
        F (euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
  classical
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let u_s : Euc 2 := u_c + δ_c • e_rad
  let α₀ : BoundaryS1 := ⟨e_rad, mem_sphere_zero_iff_norm.mpr herad⟩
  let θ_s : BoundaryS1 := (seamParam α₀).1.1
  let φ_s : BoundaryS1 := (seamParam α₀).1.2
  have hseam : (θ_s, φ_s) ∈ torusPuncturedBdry := (seamParam α₀).2
  -- Extend `G` injectively to an open `rG`-thickening of compact `modelPuncturedTorus4D`:
  have hMod_cpt : IsCompact modelPuncturedTorus4D := by
    have hP_cl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    exact (hP_cl.isCompact.prod isCompact_univ).image
      (s32c_torusThickMap_continuous.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨r_G, hrG0, hrG_sub, hrG_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUG_open hMod_cpt hG_dom hG_cd hG_bij hG_inj
  let e_tan : Euc 2 := rotAngle2D (Real.pi / 2) e_rad
  have hetan_norm : ‖e_tan‖ = 1 := by rw [norm_rotAngle2D, herad]
  -- Pointwise around each `w₀ ∈ BoundaryS1`:
  have hloc : ∀ w₀ : BoundaryS1,
      ∃ (r_w t_w ε_w : ℝ), 0 < r_w ∧ 0 < t_w ∧ t_w ≤ t_max ∧ 0 < ε_w ∧
        ∀ w : BoundaryS1, dist w w₀ < r_w →
          ∀ t : ℝ, 0 ≤ t → t ≤ t_w → ∀ s : ℝ, 0 < s → s ≤ ε_w →
            euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1) ∈ UF ∧
            F (euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)) ∉ G '' modelPuncturedTorus4D := by
    intro w₀
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w₀.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w₀.1
    have hgl₀ := hglue α₀ (boundaryS1ToD2 w₀)
    have hzF₀_UF : zF₀ ∈ UF := hgl₀.1
    have hFG₀ : F zF₀ = G zG₀ := hgl₀.2
    have hzG₀_mod : zG₀ ∈ modelPuncturedTorus4D :=
      ⟨((θ_s, φ_s), boundaryS1ToD2 w₀), ⟨le_of_eq hseam.symm, trivial⟩, rfl⟩
    have hzG₀_UG : zG₀ ∈ UG := hG_dom hzG₀_mod
    have hw₀0 : -4 < w₀.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hw₀1 : -4 < w₀.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w₀.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w₀).le
      linarith [(abs_le.mp this).1]
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1).1
    -- Local chart & inverse `Φ = phG.symm ∘ e ∘ F`:
    let e := chartAt Euc4 (G zG₀)
    have hG0_src : G zG₀ ∈ e.source := mem_chart_source Euc4 (G zG₀)
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hG0_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG₀_UG)))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF₀_UF)))
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap (hG_bij zG₀ hzG₀_UG)).toContinuousLinearEquiv
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt_fderiv (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    have hzG₀_ph : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    let Φ : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    have hΦ_cd : ContDiffAt ℝ ∞ Φ zF₀ :=
      ((by rw [hFG₀]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp) :
        ContDiffAt ℝ ∞ phG.symm (e (F zF₀)))).comp zF₀ hfF_cd
    have hΦ0 : Φ zF₀ = zG₀ := by dsimp only [Φ]; rw [hFG₀]; exact phG.left_inv hzG₀_ph
    have hΦ_bij : Function.Bijective (fderiv ℝ Φ zF₀) := by
      have hfd_F : Function.Bijective (fderiv ℝ (e ∘ F) zF₀) := by
        simpa [e, hFG₀] using hF_bij zF₀ hzF₀_UF
      have hev : ((e ∘ G) ∘ Φ) =ᶠ[𝓝 zF₀] (e ∘ F) := by
        filter_upwards [hfF_cd.continuousAt.preimage_mem_nhds
          (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG₀]; exact phG.map_source hzG₀_ph))] with z hz
        exact phG.right_inv hz
      have hcomp : (LG : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ Φ zF₀) = fderiv ℝ (e ∘ F) zF₀ := by
        rw [← hev.fderiv_eq]
        have h1 := hLG_st.hasFDerivAt
        rw [← hΦ0] at h1
        exact ((h1.comp zF₀ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
      have hEq : fderiv ℝ Φ zF₀ = (LG.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ F) zF₀) := by
        apply ContinuousLinearMap.ext; intro v
        have := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LG.symm (L v)) hcomp
        simpa using this
      rw [hEq]; exact LG.symm.bijective.comp hfd_F
    -- Smooth functions `q := r2bTorusQ ∘ Φ` and `n := ‖r2bTorusUnpackV ∘ Φ‖²`:
    have hQ_cdG : ContDiffAt ℝ ∞ r2bTorusQ zG₀ := by
      have hth_cd : ContDiffAt ℝ ∞ r2bTorusUnpackTheta zG₀ := by
        unfold r2bTorusUnpackTheta
        exact ((euc4FstCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.1).inv (norm_ne_zero_iff.mpr hzG₀_dom.1)).smul
          euc4FstCLM.contDiff.contDiffAt
      have hph_cd : ContDiffAt ℝ ∞ r2bTorusUnpackPhi zG₀ := by
        unfold r2bTorusUnpackPhi
        exact ((euc4SndCLM.contDiff.contDiffAt.norm ℝ hzG₀_dom.2).inv (norm_ne_zero_iff.mpr hzG₀_dom.2)).smul
          euc4SndCLM.contDiff.contDiffAt
      exact ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hth_cd.sub contDiffAt_const)).add
        ((contDiff_norm_sq ℝ).contDiffAt.comp _ (hph_cd.sub contDiffAt_const))
    have hN_cdG : ContDiffAt ℝ ∞ (fun z => ‖r2bTorusUnpackV z‖ ^ 2) zG₀ :=
      (contDiff_norm_sq ℝ).contDiffAt.comp _
        (contDiffOn_r2bTorusUnpackV.contDiffAt (r2bTorusUnpackDom_isOpen.mem_nhds hzG₀_dom))
    let q : Euc4 → ℝ := r2bTorusQ ∘ Φ
    let n : Euc4 → ℝ := fun z => ‖r2bTorusUnpackV (Φ z)‖ ^ 2
    have hq_cd : ContDiffAt ℝ ∞ q zF₀ := (hΦ0.symm ▸ hQ_cdG).comp zF₀ hΦ_cd
    have hn_cd : ContDiffAt ℝ ∞ n zF₀ := (hΦ0.symm ▸ hN_cdG).comp zF₀ hΦ_cd
    have hq_st : HasStrictFDerivAt q (fderiv ℝ q zF₀) zF₀ := hq_cd.hasStrictFDerivAt_fderiv (by simp)
    have hn_st : HasStrictFDerivAt n (fderiv ℝ n zF₀) zF₀ := hn_cd.hasStrictFDerivAt_fderiv (by simp)
    -- Eventual `G (Φ z) = F z` and `Φ z ∈ thickening r_G modelPuncturedTorus4D ∩ r2bTorusUnpackDom`:
    have hΦ_ev : ∀ᶠ z in 𝓝 zF₀,
        z ∈ UF ∧ Φ z ∈ UG ∧ Φ z ∈ Metric.thickening r_G modelPuncturedTorus4D ∧
        Φ z ∈ r2bTorusUnpackDom ∧ G (Φ z) = F z := by
      have h1 : ∀ᶠ z in 𝓝 zF₀, z ∈ UF := hUF_open.mem_nhds hzF₀_UF
      have h2 : ∀ᶠ z in 𝓝 zF₀, F z ∈ e.source :=
        (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hzF₀_UF)).preimage_mem_nhds
          (e.open_source.mem_nhds (hFG₀.symm ▸ hG0_src))
      have h3 : ∀ᶠ z in 𝓝 zF₀, e (F z) ∈ phG.target :=
        hfF_cd.continuousAt.preimage_mem_nhds (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG₀]; exact phG.map_source hzG₀_ph))
      have h4 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ Metric.thickening r_G modelPuncturedTorus4D :=
        hΦ_cd.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds
          (hΦ0.symm ▸ Metric.self_subset_thickening hrG0 _ hzG₀_mod))
      have h5 : ∀ᶠ z in 𝓝 zF₀, Φ z ∈ r2bTorusUnpackDom :=
        hΦ_cd.continuousAt.preimage_mem_nhds (r2bTorusUnpackDom_isOpen.mem_nhds (hΦ0.symm ▸ hzG₀_dom))
      have h6 : ∀ᶠ z in 𝓝 zF₀, G (Φ z) ∈ e.source :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hΦ0.symm ▸ hzG₀_UG))).comp hΦ_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (Φ zF₀) ∈ e.source; rw [hΦ0]; exact hG0_src))
      filter_upwards [h1, h2, h3, h4, h5, h6] with z h1z h2z h3z h4z h5z h6z
      refine ⟨h1z, hrG_sub h4z, h4z, h5z, e.injOn h6z h2z (phG.right_inv h3z)⟩
    -- Compute directional derivatives of `q` and `n` along the 4 basis vectors at `zF₀`:
    -- Helper: if `γ 0 = zF₀`, `HasDerivAt γ v 0`, and `F (γ r) = G (torusThickMap θ φ (v_r))` near `0`!
    have hΦ_eq_on_seam : ∀ᶠ z in 𝓝 zF₀,
        ∀ (α : BoundaryS1) (v : ClosedD2), z = euc2ProdToEuc4 (u_c + δ_c • α.1, v.1) →
          Φ z = torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 := by
      filter_upwards [hΦ_ev] with z hz α v hEq
      have hFG : G (Φ z) = G (torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1) :=
        hz.2.2.2.2.trans (hEq ▸ (hglue α v).2)
      have hmem_m : torusThickMap (seamParam α).1.1.1 (seamParam α).1.2.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨((seamParam α).1, v), ⟨le_of_eq (seamParam α).2.symm, trivial⟩, rfl⟩
      exact hrG_inj hz.2.2.1 (Metric.self_subset_thickening hrG0 _ hmem_m) hFG
    -- (a) `v = (0, w₀)`: radial in `v`, along `r ↦ (u_s, (1 - r) • w₀)` (`r ∈ [0, 1]`):
    have hdq_w0 : fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w₀.1)) = 0 ∧
        fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w₀.1)) = 2 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, (1 - r) • w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (0, -w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => ((u_s : Euc 2), (1 - r) • w₀.1)) (0, -w₀.1) 0 :=
          (hasDerivAt_const (0 : ℝ) u_s).prodMk
            (by simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).smul_const w₀.1)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 h1
      have hq_ev_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), q (γ r) = 1 / 16 ∧ n (γ r) = (1 - r) ^ 2 := by
        have htend : Filter.Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 zF₀) :=
          hγ0 ▸ (hγ_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hmem := htend.eventually hΦ_eq_on_seam
        filter_upwards [hmem, Ioo_mem_nhdsGT zero_lt_one] with r hr ⟨hr0, hr1⟩
        have hvn : ‖(1 - r) • w₀.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; linarith
        let vc : ClosedD2 := ⟨(1 - r) • w₀.1, mem_closedBall_zero_iff.mpr hvn⟩
        have hΦr : Φ (γ r) = torusThickMap θ_s.1 φ_s.1 vc.1 := hr α₀ vc rfl
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn; linarith [(abs_le.mp this).1]
        obtain ⟨_, hv_eq, hθ_eq, hφ_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        constructor
        · change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ_eq, hφ_eq]; exact hseam
        · change ‖r2bTorusUnpackV (Φ (γ r))‖ ^ 2 = (1 - r) ^ 2; rw [hΦr, hv_eq]
          change ‖(1 - r) • w₀.1‖ ^ 2 = (1 - r) ^ 2
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]
      have hq_f : HasFDerivAt q (fderiv ℝ q zF₀) (γ 0) := by rw [hγ0]; exact (hq_cd.differentiableAt (by simp)).hasFDerivAt
      have hn_f : HasFDerivAt n (fderiv ℝ n zF₀) (γ 0) := by rw [hγ0]; exact (hn_cd.differentiableAt (by simp)).hasFDerivAt
      have hq_hd : HasDerivAt (q ∘ γ) (fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, -w₀.1))) 0 := hq_f.comp_hasDerivAt 0 hγ_hd
      have hn_hd : HasDerivAt (n ∘ γ) (fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, -w₀.1))) 0 := hn_f.comp_hasDerivAt 0 hγ_hd
      have hq_0 : HasDerivWithinAt (q ∘ γ) 0 (Set.Ioi 0) 0 :=
        (hasDerivWithinAt_const 0 (Set.Ioi 0) (1 / 16 : ℝ)).congr_of_eventuallyEq
          (hq_ev_r.mono fun r hr => hr.1) (by
            change r2bTorusQ (Φ (γ 0)) = 1 / 16; rw [hγ0, hΦ0]
            obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
            dsimp only [zG₀]; simp only [r2bTorusQ, hθ, hφ]; exact hseam)
      have hn_0 : HasDerivWithinAt (n ∘ γ) (-2) (Set.Ioi 0) 0 := by
        have hsq : HasDerivAt (fun r : ℝ => (1 - r) ^ 2) (-2) 0 := by
          have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2
          exact hd.congr_deriv (by norm_num)
        exact hsq.hasDerivWithinAt.congr_of_eventuallyEq (hq_ev_r.mono fun r hr => hr.2) (by
          change ‖r2bTorusUnpackV (Φ (γ 0))‖ ^ 2 = (1 - 0) ^ 2; rw [hγ0, hΦ0]
          obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
          dsimp only [zG₀]; rw [hv, norm_eq_one_of_boundaryS1 w₀]; norm_num)
      have hq_eq := (hq_hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hq_0.derivWithin (uniqueDiffWithinAt_Ioi 0))
      have hn_eq := (hn_hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (hn_0.derivWithin (uniqueDiffWithinAt_Ioi 0))
      have hneg : euc2ProdToEuc4 (0, -w₀.1) = -euc2ProdToEuc4 (0, w₀.1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hneg, map_neg] at hq_eq hn_eq
      exact ⟨by linarith, by linarith⟩
    -- (b) `v = (0, rotAngle2D (π/2) w₀)`: tangent to `S¹_v`, `q` and `n` constant!
    let w_perp : Euc 2 := rotAngle2D (Real.pi / 2) w₀.1
    have hdq_wperp : fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w_perp)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s, rotAngle2D r w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (0, w_perp)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r w₀.1) w_perp 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r w₀.1) i) (fun i => w_perp i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_
            fin_cases i
            · have hd := ((Real.hasDerivAt_cos 0).mul_const (w₀.1 0)).sub ((Real.hasDerivAt_sin 0).mul_const (w₀.1 1))
              exact hd.congr_deriv (by simp [w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
            · have hd := ((Real.hasDerivAt_sin 0).mul_const (w₀.1 0)).add ((Real.hasDerivAt_cos 0).mul_const (w₀.1 1))
              exact hd.congr_deriv (by simp [w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) u_s).prodMk hrot_hd)
      have hq_ev_r : ∀ᶠ r in 𝓝 (0 : ℝ), q (γ r) = 1 / 16 := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_eq_on_seam)] with r hr
        have hvn : ‖rotAngle2D r w₀.1‖ = 1 := by rw [norm_rotAngle2D, norm_eq_one_of_boundaryS1]
        let vc : ClosedD2 := ⟨rotAngle2D r w₀.1, mem_closedBall_zero_iff.mpr hvn.le⟩
        have hΦr : Φ (γ r) = torusThickMap θ_s.1 φ_s.1 vc.1 := hr α₀ vc rfl
        have hv0 : -4 < vc.1 0 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (0 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        have hv1 : -4 < vc.1 1 := by
          have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vc.1 (1 : Fin 2)).trans hvn.le; linarith [(abs_le.mp this).1]
        obtain ⟨_, _, hθ_eq, hφ_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hv0 hv1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ_eq, hφ_eq]; exact hseam
      have hq_f : HasFDerivAt q (fderiv ℝ q zF₀) (γ 0) := by rw [hγ0]; exact (hq_cd.differentiableAt (by simp)).hasFDerivAt
      have hq_hd : HasDerivAt (q ∘ γ) (fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w_perp))) 0 := hq_f.comp_hasDerivAt 0 hγ_hd
      exact hq_hd.unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hq_ev_r)
    -- (c) `v = (e_tan, 0)`: tangent to the seam circle `u_c + δ_c • rotAngle2D r e_rad`, `q = 1/16` identically!
    have hdq_etan : fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_tan, 0)) = 0 := by
      let γ : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_c + δ_c • rotAngle2D r e_rad, w₀.1)
      have hγ0 : γ 0 = zF₀ := by simp [γ, zF₀, u_s, rotAngle2D_zero]
      have hγ_hd : HasDerivAt γ (euc2ProdToEuc4 (δ_c • e_tan, 0)) 0 := by
        have hrot_hd : HasDerivAt (fun r : ℝ => rotAngle2D r e_rad) e_tan 0 := by
          have hpi : HasDerivAt (fun r : ℝ => fun i : Fin 2 => (rotAngle2D r e_rad) i) (fun i => e_tan i) 0 := by
            refine hasDerivAt_pi.mpr fun i => ?_
            fin_cases i
            · have hd := ((Real.hasDerivAt_cos 0).mul_const (e_rad 0)).sub ((Real.hasDerivAt_sin 0).mul_const (e_rad 1))
              exact hd.congr_deriv (by simp [e_tan, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
            · have hd := ((Real.hasDerivAt_sin 0).mul_const (e_rad 0)).add ((Real.hasDerivAt_cos 0).mul_const (e_rad 1))
              exact hd.congr_deriv (by simp [e_tan, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two])
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpi
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (((hrot_hd.const_smul δ_c).const_add u_c).prodMk (hasDerivAt_const (0 : ℝ) w₀.1))
      have hq_ev_r : ∀ᶠ r in 𝓝 (0 : ℝ), q (γ r) = 1 / 16 := by
        filter_upwards [hγ_hd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hΦ_eq_on_seam)] with r hr
        let αr : BoundaryS1 := ⟨rotAngle2D r e_rad, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, herad]⟩
        have hΦr : Φ (γ r) = torusThickMap (seamParam αr).1.1.1 (seamParam αr).1.2.1 w₀.1 := hr αr (boundaryS1ToD2 w₀) rfl
        obtain ⟨_, _, hθ_eq, hφ_eq⟩ := r2bTorusUnpack_torusThickMap
          (θ := (seamParam αr).1.1) (φ := (seamParam αr).1.2) hw₀0 hw₀1
        change r2bTorusQ (Φ (γ r)) = 1 / 16; rw [hΦr]; simp only [r2bTorusQ, hθ_eq, hφ_eq]; exact (seamParam αr).2
      have hq_f : HasFDerivAt q (fderiv ℝ q zF₀) (γ 0) := by rw [hγ0]; exact (hq_cd.differentiableAt (by simp)).hasFDerivAt
      have hq_hd : HasDerivAt (q ∘ γ) (fderiv ℝ q zF₀ (euc2ProdToEuc4 (δ_c • e_tan, 0))) 0 := hq_f.comp_hasDerivAt 0 hγ_hd
      have h0 := hq_hd.unique ((hasDerivAt_const (0 : ℝ) (1 / 16 : ℝ)).congr_of_eventuallyEq hq_ev_r)
      have hsm : euc2ProdToEuc4 (δ_c • e_tan, (0 : Euc 2)) = δ_c • euc2ProdToEuc4 (e_tan, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsm, map_smul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hδc0.ne'
    -- (d) Show `fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, 0)) < 0` strictly!
    let a_val : ℝ := -(fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, 0)))
    let b_val : ℝ := fderiv ℝ n zF₀ (euc2ProdToEuc4 (e_rad, 0))
    have ha_ne : fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, 0)) ≠ 0 := by
      intro h0
      -- Since `{e_rad, e_tan}` spans `Euc 2` and `{w₀, w_perp}` spans `Euc 2`, `fderiv ℝ q zF₀ = 0`!
      have hspan2 (u : Euc 2) (hu : ‖u‖ = 1) (x : Euc 2) :
          x = (inner ℝ x u) • u + (inner ℝ x (rotAngle2D (Real.pi / 2) u)) • rotAngle2D (Real.pi / 2) u := by
        have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two, hu, one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        ext i; fin_cases i
        · simp [PiLp.inner_apply, Fin.sum_univ_two, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]
          linear_combination -x.ofLp 0 * hsq
        · simp [PiLp.inner_apply, Fin.sum_univ_two, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]
          linear_combination -x.ofLp 1 * hsq
      have hq_zero : fderiv ℝ q zF₀ = 0 := by
        ext z
        have hdecomp : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) :=
          (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
        rw [hdecomp, hspan2 e_rad herad (euc4ToEuc2Prod z).1,
          hspan2 w₀.1 (norm_eq_one_of_boundaryS1 w₀) (euc4ToEuc2Prod z).2]
        have hsplit : euc2ProdToEuc4
            (inner ℝ (euc4ToEuc2Prod z).1 e_rad • e_rad + inner ℝ (euc4ToEuc2Prod z).1 e_tan • e_tan,
             inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • w₀.1 + inner ℝ (euc4ToEuc2Prod z).2 w_perp • w_perp) =
            inner ℝ (euc4ToEuc2Prod z).1 e_rad • euc2ProdToEuc4 (e_rad, 0) +
            inner ℝ (euc4ToEuc2Prod z).1 e_tan • euc2ProdToEuc4 (e_tan, 0) +
            inner ℝ (euc4ToEuc2Prod z).2 w₀.1 • euc2ProdToEuc4 (0, w₀.1) +
            inner ℝ (euc4ToEuc2Prod z).2 w_perp • euc2ProdToEuc4 (0, w_perp) := by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
        change fderiv ℝ q zF₀ _ = 0
        rw [hsplit]
        simp only [map_add, map_smul, h0, hdq_etan, hdq_w0.1, hdq_wperp, smul_zero, add_zero]
      have hchain : fderiv ℝ q zF₀ = (fderiv ℝ r2bTorusQ zG₀).comp (fderiv ℝ Φ zF₀) := by
        have h1 : HasFDerivAt r2bTorusQ (fderiv ℝ r2bTorusQ zG₀) (Φ zF₀) :=
          hΦ0.symm ▸ (hQ_cdG.differentiableAt (by simp)).hasFDerivAt
        exact (h1.comp zF₀ (hΦ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hchain] at hq_zero
      apply bdyV2_r2bTorusQ_fderiv_ne_zero hseam
      ext v; obtain ⟨u, rfl⟩ := hΦ_bij.2 v
      exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L u) hq_zero
    have ha_pos : 0 < a_val := by
      -- Along `γ_M(r) = (u_s + r • e_rad, (1 - M * r) • w₀)` (`M = |b_val| + 2`), `n < 1`, so `houtside` forces `q < 1/16`!
      let M_sl : ℝ := |b_val| + 2
      have hMpos : 0 < M_sl := by positivity
      let γM : ℝ → Euc4 := fun r => euc2ProdToEuc4 (u_s + r • e_rad, (1 - M_sl * r) • w₀.1)
      have hγM0 : γM 0 = zF₀ := by simp [γM, zF₀]
      have hγM_hd : HasDerivAt γM (euc2ProdToEuc4 (e_rad, (-M_sl) • w₀.1)) 0 := by
        have h1 : HasDerivAt (fun r : ℝ => u_s + r • e_rad) e_rad 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e_rad).const_add u_s
        have h2 : HasDerivAt (fun r : ℝ => (1 - M_sl * r) • w₀.1) ((-M_sl) • w₀.1) 0 := by
          have hd := (((hasDerivAt_id (0 : ℝ)).const_mul M_sl).const_sub (1 : ℝ)).smul_const w₀.1
          exact hd.congr_deriv (by simp)
        exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.prodMk h2)
      have hsplitM : euc2ProdToEuc4 (e_rad, (-M_sl) • w₀.1) =
          euc2ProdToEuc4 (e_rad, 0) + (-M_sl) • euc2ProdToEuc4 (0, w₀.1) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      have hqM_f : HasFDerivAt q (fderiv ℝ q zF₀) (γM 0) := by rw [hγM0]; exact (hq_cd.differentiableAt (by simp)).hasFDerivAt
      have hnM_f : HasFDerivAt n (fderiv ℝ n zF₀) (γM 0) := by rw [hγM0]; exact (hn_cd.differentiableAt (by simp)).hasFDerivAt
      have hqM_hd : HasDerivAt (q ∘ γM) (-a_val) 0 := by
        have hc : HasDerivAt (q ∘ γM) (fderiv ℝ q zF₀ (euc2ProdToEuc4 (e_rad, (-M_sl) • w₀.1))) 0 :=
          hqM_f.comp_hasDerivAt 0 hγM_hd
        rw [hsplitM, map_add, map_smul, hdq_w0.1, smul_zero, add_zero] at hc
        exact hc.congr_deriv (by dsimp only [a_val]; ring)
      have hnM_hd : HasDerivAt (n ∘ γM) (b_val - 2 * M_sl) 0 := by
        have hc : HasDerivAt (n ∘ γM) (fderiv ℝ n zF₀ (euc2ProdToEuc4 (e_rad, (-M_sl) • w₀.1))) 0 :=
          hnM_f.comp_hasDerivAt 0 hγM_hd
        rw [hsplitM, map_add, map_smul, hdq_w0.2, smul_eq_mul] at hc
        exact hc.congr_deriv (by dsimp only [b_val]; ring)
      have hnM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), n (γM r) < 1 := by
        have hslope_neg : b_val - 2 * M_sl < 0 := by
          dsimp only [M_sl]; linarith [le_abs_self b_val, abs_nonneg b_val]
        have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hnM_hd))
          (show 0 < -(b_val - 2 * M_sl) / 2 by linarith)
        filter_upwards [ho.filter_mono nhdsWithin_le_nhds, (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r)] with r hr hr0
        have hn0 : n (γM 0) = 1 := by
          change ‖r2bTorusUnpackV (Φ (γM 0))‖ ^ 2 = 1; rw [hγM0, hΦ0]
          obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
          dsimp only [zG₀]; rw [hv, norm_eq_one_of_boundaryS1 w₀]; norm_num
        have hr0' : (0 : ℝ) < r := hr0
        simp only [Function.comp_apply, hn0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
        have := (abs_le.mp hr).2
        nlinarith
      have hqM_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ), q (γM r) < 1 / 16 := by
        have htend : Filter.Tendsto γM (𝓝[>] (0 : ℝ)) (𝓝 zF₀) :=
          hγM0 ▸ (hγM_hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hmem := htend.eventually hΦ_ev
        filter_upwards [hmem, hnM_lt, Ioo_mem_nhdsGT (lt_min htmax0 (inv_pos.mpr hMpos))] with r hr hnr ⟨hr0, hr1⟩
        have hr_le_tmax : r ≤ t_max := hr1.le.trans (min_le_left _ _)
        have hMr_lt1 : M_sl * r < 1 := by
          have : r < M_sl⁻¹ := lt_of_lt_of_le hr1 (min_le_right _ _)
          exact (mul_lt_mul_of_pos_left this hMpos).trans_eq (mul_inv_cancel₀ hMpos.ne')
        let vc : ClosedD2 := ⟨(1 - M_sl * r) • w₀.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w₀, mul_one]; nlinarith)⟩
        have hγ_eq : γM r = euc2ProdToEuc4 (u_c + (δ_c + r) • e_rad, vc.1) := by
          dsimp only [γM, u_s, vc]; rw [add_smul, add_assoc]
        have hout := (houtside r hr0 hr_le_tmax vc).2
        rw [← hγ_eq, ← hr.2.2.2.2] at hout
        by_contra hge; push Not at hge
        have hdom := hr.2.2.2.1
        have hv_le1 : ‖r2bTorusUnpackV (Φ (γM r))‖ ≤ 1 := by
          dsimp only [n] at hnr; nlinarith [norm_nonneg (r2bTorusUnpackV (Φ (γM r)))]
        have hth1 : ‖r2bTorusUnpackTheta (Φ (γM r))‖ = 1 := by
          unfold r2bTorusUnpackTheta
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.1)]
        have hph1 : ‖r2bTorusUnpackPhi (Φ (γM r))‖ = 1 := by
          unfold r2bTorusUnpackPhi
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdom.2)]
        refine hout ⟨Φ (γM r), ?_, rfl⟩
        refine ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hth1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hph1⟩),
          ⟨_, mem_closedBall_zero_iff.mpr hv_le1⟩), ⟨hge, trivial⟩, r2bTorusUnpack_reconstruct hdom⟩
      have ha_nn : 0 ≤ a_val := by
        by_contra hlt; push Not at hlt
        have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hqM_hd)) (show 0 < -a_val / 2 by linarith)
        have hcomb := (ho.filter_mono nhdsWithin_le_nhds).and (hqM_lt.and (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r))
        obtain ⟨r, hr, hqr, hr0⟩ := hcomb.exists
        have hq0 : q (γM 0) = 1 / 16 := by
          change r2bTorusQ (Φ (γM 0)) = 1 / 16; rw [hγM0, hΦ0]
          obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw₀0 hw₀1
          dsimp only [zG₀]; simp only [r2bTorusQ, hθ, hφ]; exact hseam
        have hr0' : (0 : ℝ) < r := hr0
        simp only [Function.comp_apply, hq0, sub_zero, Real.norm_eq_abs, abs_of_pos hr0', smul_eq_mul] at hr
        have := (abs_le.mp hr).1
        nlinarith
      exact lt_of_le_of_ne ha_nn (fun h0 => ha_ne (by dsimp only [a_val] at h0; linarith))
    -- (e) Apply `HasStrictFDerivAt` on a uniform neighborhood of `zF₀`!
    let η_err : ℝ := min (1 / 8) (a_val / (4 * (|b_val| + 2)))
    have hη_pos : 0 < η_err := lt_min (by norm_num) (by positivity)
    have hη_4 : η_err ≤ 1 / 8 := min_le_left _ _
    have hη_a : η_err ≤ a_val / (4 * (|b_val| + 2)) := min_le_right _ _
    have hq_o := (Asymptotics.isLittleO_iff.mp hq_st.isLittleO) hη_pos
    have hn_o := (Asymptotics.isLittleO_iff.mp hn_st.isLittleO) hη_pos
    have hprod_ev : ∀ᶠ p : Euc4 × Euc4 in 𝓝 (zF₀, zF₀),
        ‖q p.1 - q p.2 - fderiv ℝ q zF₀ (p.1 - p.2)‖ ≤ η_err * ‖p.1 - p.2‖ ∧
        ‖n p.1 - n p.2 - fderiv ℝ n zF₀ (p.1 - p.2)‖ ≤ η_err * ‖p.1 - p.2‖ :=
      hq_o.and hn_o
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hprod_ev
    obtain ⟨p1, hp1, p2, hp2, hp12⟩ := hprod_ev
    obtain ⟨r_b, hrb0, hrb_sub⟩ := Metric.mem_nhds_iff.mp (hΦ_ev.and (hΦ_eq_on_seam.and (hp1.and hp2)))
    -- Also require `fderiv ℝ q zF₀ (0, w.1) = 0` and `fderiv ℝ n zF₀ (0, w.1) ≥ 3/2` for `w` close to `w₀`:
    have hw_cont : Continuous (fun w : BoundaryS1 => fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w.1))) :=
      (fderiv ℝ n zF₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_subtype_val))
    have hqn_w : Continuous (fun w : BoundaryS1 => |fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w.1))|) :=
      ((fderiv ℝ q zF₀).continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_subtype_val))).abs
    obtain ⟨r_w1, hrw10, hrw1_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hw_cont) w₀ (by
      change (3 / 2 : ℝ) < fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w₀.1)); linarith [hdq_w0.2])
    let r_w : ℝ := min r_w1 (r_b / 4)
    let t_w : ℝ := min t_max (r_b / 4)
    let ε_w : ℝ := r_b / 4
    refine ⟨r_w, t_w, ε_w, lt_min hrw10 (by positivity), lt_min htmax0 (by positivity), min_le_left _ _, by positivity,
      fun w hw t ht0 ht_le s hs0 hs_le => ?_⟩
    let z₁ : Euc4 := euc2ProdToEuc4 (u_s, w.1)
    let z₂ : Euc4 := euc2ProdToEuc4 (u_s + t • e_rad, (1 + s) • w.1)
    have hdist_z1_4 : dist z₁ zF₀ < r_b / 4 := by
      rw [dist_eq_norm, show z₁ - zF₀ = euc2ProdToEuc4 (0, w.1 - w₀.1) by
        ext i; fin_cases i <;> simp [z₁, zF₀, euc2ProdToEuc4]]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w.1 - w₀.1)‖ ^ 2 = ‖w.1 - w₀.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hdw : ‖w.1 - w₀.1‖ < r_b / 4 := (show dist w w₀ < r_b / 4 from hw.trans_le (min_le_right _ _))
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w.1 - w₀.1)), norm_nonneg (w.1 - w₀.1)]
    have hdist_z1 : dist z₁ zF₀ < r_b := by linarith
    have hdiff_eq : z₂ - z₁ = euc2ProdToEuc4 (t • e_rad, s • w.1) := by
      ext i; fin_cases i <;> simp [z₁, z₂, euc2ProdToEuc4] <;> ring
    have hdiff_norm : ‖z₂ - z₁‖ ≤ t + s := by
      rw [hdiff_eq]
      have hsq : ‖euc2ProdToEuc4 (t • e_rad, s • w.1)‖ ^ 2 = t ^ 2 + s ^ 2 := by
        have h1 : ‖t • e_rad‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0, herad, mul_one]
        have h2 : ‖s • w.1‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, norm_eq_one_of_boundaryS1 w, mul_one]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hs1 := EuclideanSpace.norm_sq_eq (t • e_rad)
        have hs2 := EuclideanSpace.norm_sq_eq (s • w.1)
        rw [h1, Fin.sum_univ_two] at hs1; rw [h2, Fin.sum_univ_two] at hs2
        simp [euc2ProdToEuc4, Real.norm_eq_abs] at hs1 hs2 ⊢
        linarith
      nlinarith [norm_nonneg (euc2ProdToEuc4 (t • e_rad, s • w.1))]
    have hdist_z2 : dist z₂ zF₀ < r_b := by
      have htri := dist_triangle z₂ z₁ zF₀
      have ht4 : t ≤ r_b / 4 := ht_le.trans (min_le_right _ _)
      have hs4 : s ≤ r_b / 4 := hs_le
      rw [dist_eq_norm z₂ z₁] at htri
      linarith [hdist_z1_4]
    have hz₁_pr := hrb_sub hdist_z1
    have hz₂_pr := hrb_sub hdist_z2
    refine ⟨hz₂_pr.1.1, fun hmem_G => ?_⟩
    -- Unpack `Φ z₂ ∈ modelPuncturedTorus4D` via `hrG_inj`:
    rcases hmem_G with ⟨z_m, hzm_mod, hEq_m⟩
    have hΦ2_eq : Φ z₂ = z_m := hrG_inj hz₂_pr.1.2.2.1 (Metric.self_subset_thickening hrG0 _ hzm_mod)
      (hz₂_pr.1.2.2.2.2.trans hEq_m.symm)
    -- Hence `q z₂ ≥ 1/16` AND `n z₂ ≤ 1`:
    have hq2_ge : 1 / 16 ≤ q z₂ := by
      change 1 / 16 ≤ r2bTorusQ (Φ z₂); rw [hΦ2_eq]
      rcases hzm_mod with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, _⟩, rfl⟩
      have hv0 : -4 < v.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      have hv1 : -4 < v.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      obtain ⟨_, _, hθ, hφ⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
      simp only [r2bTorusQ, hθ, hφ]; exact hQ
    have hn2_le : n z₂ ≤ 1 := by
      dsimp only [n]; rw [hΦ2_eq]
      rcases hzm_mod with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
      have hv0 : -4 < v.1 0 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      have hv1 : -4 < v.1 1 := by
        have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
        linarith [(abs_le.mp this).1]
      obtain ⟨_, hv, _, _⟩ := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) hv0 hv1
      rw [hv]; have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      nlinarith [norm_nonneg v.1]
    -- Compute `q z₁ = 1/16`, `n z₁ = 1`, and `fderiv ℝ q zF₀ (0, w.1) = 0`:
    have hΦ1 : Φ z₁ = torusThickMap θ_s.1 φ_s.1 w.1 := hz₁_pr.2.1 α₀ (boundaryS1ToD2 w) rfl
    have hw0' : -4 < w.1 0 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
      linarith [(abs_le.mp this).1]
    have hw1' : -4 < w.1 1 := by
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 (1 : Fin 2)).trans (norm_eq_one_of_boundaryS1 w).le
      linarith [(abs_le.mp this).1]
    obtain ⟨_, hv1_eq, hθ1_eq, hφ1_eq⟩ := r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s) hw0' hw1'
    have hq1 : q z₁ = 1 / 16 := by change r2bTorusQ (Φ z₁) = 1 / 16; rw [hΦ1]; simp only [r2bTorusQ, hθ1_eq, hφ1_eq]; exact hseam
    have hn1 : n z₁ = 1 := by change ‖r2bTorusUnpackV (Φ z₁)‖ ^ 2 = 1; rw [hΦ1, hv1_eq, norm_eq_one_of_boundaryS1 w]; norm_num
    -- `fderiv ℝ q zF₀ (0, w.1) = 0` for EVERY `w : BoundaryS1` (since `{w₀, w_perp}` spans `Euc 2`!)
    have hdq_w : fderiv ℝ q zF₀ (euc2ProdToEuc4 (0, w.1)) = 0 := by
      have hsq : w₀.1 0 ^ 2 + w₀.1 1 ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq w₀.1
        rw [Fin.sum_univ_two, norm_eq_one_of_boundaryS1 w₀, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hsp : w.1 = (inner ℝ w.1 w₀.1) • w₀.1 + (inner ℝ w.1 w_perp) • w_perp := by
        ext i; fin_cases i
        · simp [PiLp.inner_apply, Fin.sum_univ_two, w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]
          linear_combination -w.1.ofLp 0 * hsq
        · simp [PiLp.inner_apply, Fin.sum_univ_two, w_perp, rotAngle2D, Real.cos_pi_div_two, Real.sin_pi_div_two]
          linear_combination -w.1.ofLp 1 * hsq
      have hlin : euc2ProdToEuc4 (0, w.1) =
          (inner ℝ w.1 w₀.1) • euc2ProdToEuc4 (0, w₀.1) + (inner ℝ w.1 w_perp) • euc2ProdToEuc4 (0, w_perp) := by
        conv_lhs => rw [hsp]
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hlin, map_add, map_smul, map_smul, hdq_w0.1, hdq_wperp, smul_zero, smul_zero, add_zero]
    have hdn_w : (3 / 2 : ℝ) < fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w.1)) :=
      hrw1_sub (hw.trans_le (min_le_left _ _))
    have hpair := hp12 hz₂_pr.2.2.1 hz₁_pr.2.2.2
    have hdiff_split : z₂ - z₁ = t • euc2ProdToEuc4 (e_rad, 0) + s • euc2ProdToEuc4 (0, w.1) := by
      rw [hdiff_eq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    have hq_lin : fderiv ℝ q zF₀ (z₂ - z₁) = -a_val * t := by
      rw [hdiff_split, map_add, map_smul, map_smul, hdq_w, smul_zero, add_zero, smul_eq_mul]
      dsimp only [a_val]; ring
    have hn_lin : fderiv ℝ n zF₀ (z₂ - z₁) = b_val * t + s * fderiv ℝ n zF₀ (euc2ProdToEuc4 (0, w.1)) := by
      rw [hdiff_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [b_val]; ring
    have hq_est : q z₂ - 1 / 16 ≤ -a_val * t + η_err * (t + s) := by
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair.1)).2
      rw [hq1, hq_lin] at h1
      nlinarith [hdiff_norm]
    have hn_est : b_val * t + (3 / 2 : ℝ) * s - η_err * (t + s) ≤ n z₂ - 1 := by
      have h1 := (abs_le.mp (Real.norm_eq_abs _ ▸ hpair.2)).1
      rw [hn1, hn_lin] at h1
      nlinarith [hdiff_norm, hs0, hdn_w]
    -- Two cases: `t ≤ s / (|b_val| + 1)` gives `n z₂ > 1`; `t > s / (|b_val| + 1)` gives `q z₂ < 1/16`!
    by_cases hcase : t ≤ s / (|b_val| + 1)
    · have hbt : -|b_val| * t ≤ b_val * t := by
        have := neg_abs_le b_val; nlinarith [ht0]
      have hbt2 : |b_val| * t ≤ s * (|b_val| / (|b_val| + 1)) := by
        have := mul_le_mul_of_nonneg_left hcase (abs_nonneg b_val)
        linarith [show |b_val| * (s / (|b_val| + 1)) = s * (|b_val| / (|b_val| + 1)) by ring]
      have hfrac : |b_val| / (|b_val| + 1) ≤ 1 :=
        (div_le_one (by positivity : 0 < |b_val| + 1)).mpr (by linarith)
      have hts : t ≤ s := hcase.trans ((div_le_self hs0.le (by linarith [abs_nonneg b_val])))
      have hbt3 : |b_val| * t ≤ s := hbt2.trans (by nlinarith [hs0, hfrac])
      nlinarith [hη_4, hn_est, hn2_le, hbt, hbt3, hts, hs0, ht0]
    · push Not at hcase
      have hts : s < (|b_val| + 1) * t := by
        have := (div_lt_iff₀ (by positivity : 0 < |b_val| + 1)).mp hcase
        linarith
      have ht_pos : 0 < t := lt_trans (by positivity) hcase
      have hsum : t + s < (|b_val| + 2) * t := by linarith
      have hη_mul : η_err * (t + s) ≤ (a_val / 4) * t := by
        have h1 : η_err * (t + s) ≤ (a_val / (4 * (|b_val| + 2))) * ((|b_val| + 2) * t) :=
          mul_le_mul hη_a hsum.le (by linarith) (by positivity)
        have h2 : (a_val / (4 * (|b_val| + 2))) * ((|b_val| + 2) * t) = (a_val / 4) * t := by
          field_simp [show (|b_val| + 2 : ℝ) ≠ 0 by positivity]
        linarith
      nlinarith [hq_est, hq2_ge, hη_mul, ht_pos, ha_pos]
  -- Compactness of `BoundaryS1` gives uniform `t₀, ε₀ > 0`!
  choose r_w t_w ε_w hrw0 htw0 htw_le hεw0 hloc_w using hloc
  obtain ⟨fs, hfs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun w₀ : BoundaryS1 => Metric.ball w₀ (r_w w₀)) (fun _ => Metric.isOpen_ball)
    (fun w _ => Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hrw0 w)⟩)
  have hfs_ne : fs.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ basePointS1)) with ⟨w₀, hw₀, _⟩
    exact ⟨w₀, hw₀⟩
  let t₀ : ℝ := (fs.image t_w).min' (hfs_ne.image t_w)
  let ε₀ : ℝ := (fs.image ε_w).min' (hfs_ne.image ε_w)
  have ht0_pos : 0 < t₀ := by
    dsimp only [t₀]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨w₀, _, rfl⟩; exact htw0 w₀
  have hε0_pos : 0 < ε₀ := by
    dsimp only [ε₀]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨w₀, _, rfl⟩; exact hεw0 w₀
  have ht0_le_tmax : t₀ ≤ t_max := by
    rcases hfs_ne with ⟨w₀, hw₀⟩
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem t_w hw₀)).trans (htw_le w₀)
  refine ⟨t₀, ε₀, ht0_pos, ht0_le_tmax, hε0_pos, fun t ht0 ht_le s hs0 hs_le w => ?_⟩
  rcases Set.mem_iUnion₂.mp (hfs_cov (Set.mem_univ w)) with ⟨w₀, hw₀, hww₀⟩
  exact hloc_w w₀ w (Metric.mem_ball.mp hww₀) t ht0
    (ht_le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem t_w hw₀)))
    s hs0 (hs_le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem ε_w hw₀)))

end SeamRadialStrip

#print axioms bdyV2_r2bTorusQ_fderiv_ne_zero
#print axioms bdyV2_seam_radial_strip_avoids_torus

end Poincare4DModern.Core
