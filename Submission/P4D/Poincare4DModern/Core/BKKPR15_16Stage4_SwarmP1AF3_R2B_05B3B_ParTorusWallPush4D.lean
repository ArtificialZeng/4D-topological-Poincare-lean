import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3A_Stage1SeamAndPathCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# R2B_05B3B — 100% `b_B`-Free Parallel-Torus Wall Push & Punctured-Cylinder Path (4D)

Implements the exact two-step `b_B`-free wall clearance on any `.parallelTorus` Stage-1 chart:
1. `r2b_push_in_immersion_chart`: generic continuous surgery pushing a map inside an injective
   immersion chart via a compactly supported continuous self-map `Ψ`.
2. `r2bVWallPush` (Step 1A): explicit continuous 2D normal-fiber retraction preserving
   `v 0 ≠ -(stripDeriv (v 1))⁻¹` everywhere (using monotonicity of
   `g(s) = (stripDeriv s)⁻² + s² = 1 + s² * st(4s² - 1)`) and clearing `closedBall 0 (1 + ε)`.
3. `r2b_parTorus_clear_wall_bB_free` (Steps 1A + 1B): clears `{r2bThetaAbsAlphaClamped θ < α_*} ×
   S¹ × closedBall 0 (1 + ε/2)` off `parabLens2D` while remaining 100% disjoint from
   `K_avoid ∪ v6StepDKbB Qv`, inside `U_shell`, and fixing `parabLensBdry2D`.
4. `r2b_parTorus_punctured_cyl_path_to_seam`: explicit 3-segment continuous path in
   `{q ∈ torusPunctured2D | α₁ ≤ r2bThetaAbsAlphaClamped q.1}` to `r2bOrthoPathB 1 ∈ torusPuncturedBdry`.
-/

noncomputable section

namespace Poincare4DModern.Core

open Poincare4DModern.DiffTop
open scoped Manifold Topology ContDiff unitInterval

section ImmersionChartPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- An `Euc4 → M` smooth immersion maps open subsets of its domain to open subsets of `M`. -/
lemma r2b_immersion_isOpen_image
    {G : Euc4 → M} {UG V : Set Euc4}
    (hUG_open : IsOpen UG) (hV_open : IsOpen V) (hVU : V ⊆ UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) :
    IsOpen (G '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z₀, hz₀V, rfl⟩
  let e := chartAt Euc4 (G z₀)
  have hG_at := hG_cd.contMDiffAt (hUG_open.mem_nhds (hVU hz₀V))
  have he_mem : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (G z₀)
  have he_at := (contMDiffOn_of_mem_maximalAtlas he_mem).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 (G z₀)))
  have hg_cd : ContDiffAt ℝ ∞ (e ∘ G) z₀ := contMDiffAt_iff_contDiffAt.mp (he_at.comp z₀ hG_at)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) z₀).toLinearMap (hG_bij z₀ (hVU hz₀V))).toContinuousLinearEquiv
  have hg_strict : HasStrictFDerivAt (e ∘ G) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    have hL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) z₀ := by ext v; rfl
    rw [hL]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hg_strict.toOpenPartialHomeomorph (e ∘ G)
  have hz₀_ph : z₀ ∈ ph.source := hg_strict.mem_toOpenPartialHomeomorph_source
  let V' : Set Euc4 := (V ∩ ph.source) ∩ G ⁻¹' e.source
  have hV'_open : IsOpen V' :=
    (hG_cd.continuousOn.mono (by exact fun _ h => hVU h.1)).isOpen_inter_preimage
      (hV_open.inter ph.open_source) e.open_source
  have hz₀_V' : z₀ ∈ V' := ⟨⟨hz₀V, hz₀_ph⟩, mem_chart_source Euc4 (G z₀)⟩
  have hIm_open : IsOpen (ph '' V') :=
    ph.isOpen_image_of_subset_source hV'_open (fun _ h => h.1.2)
  let W : Set M := e.source ∩ e ⁻¹' (ph '' V')
  have hW_open : IsOpen W := e.continuousOn_toFun.isOpen_inter_preimage e.open_source hIm_open
  have hGz₀_W : G z₀ ∈ W := ⟨mem_chart_source Euc4 (G z₀), z₀, hz₀_V', rfl⟩
  refine Filter.mem_of_superset (hW_open.mem_nhds hGz₀_W) ?_
  rintro y ⟨hy_src, z, hzV', hzeq⟩
  have hyeq : y = G z := e.injOn hy_src hzV'.2 (by simpa [ph] using hzeq.symm)
  exact ⟨z, hzV'.1.1, hyeq.symm⟩

omit [SecondCountableTopology M] in
/-- Generic continuous self-push of `f` inside an injective smooth immersion chart `G`. -/
theorem r2b_push_in_immersion_chart
    {G : Euc4 → M} {UG K_supp V_supp : Set Euc4}
    (hUG_open : IsOpen UG) (hKcpt : IsCompact K_supp) (hKU : K_supp ⊆ UG)
    (hVopen : IsOpen V_supp) (hVK : V_supp ⊆ K_supp)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    (hG_inj : Set.InjOn G K_supp)
    {Ψ : Euc4 → Euc4} (hΨ_cont : ContinuousOn Ψ K_supp)
    (hΨ_maps : ∀ z ∈ K_supp, Ψ z ∈ K_supp)
    (hΨ_id : ∀ z ∈ K_supp, z ∉ V_supp → Ψ z = z)
    {S : Set (Euc 2)} {f : Euc 2 → M} (hf_cont : ContinuousOn f S) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' S ∧
      (∀ p, ∀ z ∈ K_supp, f p = G z → f' p = G (Ψ z)) ∧
      (∀ p, f p ∉ G '' V_supp → f' p = f p) := by
  classical
  have : CompactSpace K_supp := isCompact_iff_compactSpace.mp hKcpt
  let gMap : K_supp → G '' K_supp := fun z => ⟨G z.1, z.1, z.2, rfl⟩
  have hg_cont : Continuous gMap :=
    Continuous.subtype_mk ((hG_cd.continuousOn.mono hKU).comp_continuous continuous_subtype_val (fun z => z.2)) _
  have hg_bij : Function.Bijective gMap := by
    refine ⟨fun a b hab => Subtype.ext (hG_inj a.2 b.2 (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  let eG : K_supp ≃ G '' K_supp := Equiv.ofBijective gMap hg_bij
  let hG : K_supp ≃ₜ G '' K_supp := Continuous.homeoOfEquivCompactToT2 (f := eG) hg_cont
  have hG_inv_eq : ∀ z (hz : z ∈ K_supp), (hG.symm ⟨G z, z, hz, rfl⟩).1 = z := fun z hz => by
    have := hG.symm_apply_apply ⟨z, hz⟩
    exact congrArg Subtype.val this
  let f' : Euc 2 → M := fun p =>
    if h : f p ∈ G '' K_supp then G (Ψ (hG.symm ⟨f p, h⟩).1) else f p
  have hf'_on : ∀ p, ∀ z ∈ K_supp, f p = G z → f' p = G (Ψ z) := fun p z hz hp => by
    have hmem : f p ∈ G '' K_supp := ⟨z, hz, hp.symm⟩
    dsimp only [f']; rw [dite_eq_left hmem]
    have hsub : (⟨f p, hmem⟩ : G '' K_supp) = ⟨G z, z, hz, rfl⟩ := Subtype.ext hp
    rw [hsub, hG_inv_eq z hz]
  have hf'_out : ∀ p, f p ∉ G '' V_supp → f' p = f p := fun p hnot => by
    by_cases hmem : f p ∈ G '' K_supp
    · rcases hmem with ⟨z, hz, hp⟩
      rw [hf'_on p z hz hp.symm, hΨ_id z hz (fun hzV => hnot ⟨z, hzV, hp⟩), hp]
    · dsimp only [f']; rw [dite_eq_right hmem]
  have hGK_cl : IsClosed (G '' K_supp) :=
    (hKcpt.image_of_continuousOn (hG_cd.continuousOn.mono hKU)).isClosed
  have hGV_open : IsOpen (G '' V_supp) :=
    r2b_immersion_isOpen_image hUG_open hVopen (hVK.trans hKU) hG_cd hG_bij
  have hcont : ContinuousOn f' S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let C₁ : Set S := {p | f p.1 ∈ G '' K_supp}
    let C₂ : Set S := {p | f p.1 ∉ G '' V_supp}
    have hC₁_cl : IsClosed C₁ :=
      hGK_cl.preimage (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    have hC₂_cl : IsClosed C₂ :=
      hGV_open.isClosed_compl.preimage (continuousOn_iff_continuous_domRestrict.mp hf_cont)
    have hcov : C₁ ∪ C₂ = Set.univ := by
      ext p; simp only [C₁, C₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases h : f p.1 ∈ G '' V_supp
      · exact Or.inl (Set.image_mono hVK h)
      · exact Or.inr h
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁_cl hC₂_cl
    · have hsub1 : Continuous (fun p : C₁ => (⟨f p.1.1, p.2⟩ : G '' K_supp)) :=
        Continuous.subtype_mk
          ((continuousOn_iff_continuous_domRestrict.mp hf_cont).comp continuous_subtype_val) _
      have hsub2 : Continuous (fun p : C₁ => (hG.symm ⟨f p.1.1, p.2⟩).1) :=
        continuous_subtype_val.comp (hG.symm.continuous.comp hsub1)
      have hsub3 : Continuous (fun p : C₁ => Ψ (hG.symm ⟨f p.1.1, p.2⟩).1) :=
        hΨ_cont.comp_continuous hsub2 fun p => (hG.symm _).2
      have hsub4 : Continuous (fun p : C₁ => G (Ψ (hG.symm ⟨f p.1.1, p.2⟩).1)) :=
        (hG_cd.continuousOn.mono hKU).comp_continuous hsub3 fun p => hΨ_maps _ (hG.symm _).2
      rw [continuousOn_iff_continuous_domRestrict]
      exact hsub4.congr fun p => by
        show G (Ψ (hG.symm ⟨f p.1.1, p.2⟩).1) = f' p.1.1
        have hp2 : f p.1.1 ∈ G '' K_supp := p.2
        dsimp only [f']; rw [dite_eq_left hp2]
    · exact (continuousOn_iff_continuous_domRestrict.mp hf_cont).continuousOn.congr
        fun p hp => hf'_out p.1 hp
  exact ⟨f', hcont, hf'_on, hf'_out⟩

end ImmersionChartPush

section WallBandAndAngle

/-- Pinch angle thresholds `0 < α₀ < α₀' < α₁ < α_* < 1/4` with
`s(α₀) = 1/10`, `s(α₀') = 1/9`, `s(α₁) = 1252/10000`, `s(α_*) = 1255/10000`. -/
lemma r2b_exists_pinch_thresholds {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ α₀ α₀' α₁ α_s : ℝ,
      0 < α₀ ∧ α₀ < α₀' ∧ α₀' < α₁ ∧ α₁ < α_s ∧ α_s < 1 / 4 ∧
      swarmNarrowPinchAngle ρ α₀ = 1 / 10 ∧
      swarmNarrowPinchAngle ρ α₀' = 1 / 9 ∧
      swarmNarrowPinchAngle ρ α₁ = 1252 / 10000 ∧
      swarmNarrowPinchAngle ρ α_s = 1255 / 10000 := by
  have hcont : Continuous (swarmNarrowPinchAngle ρ) :=
    contDiff_swarmNarrowPinchAngle.continuous.comp (continuous_const.prodMk continuous_id)
  have hsm : StrictMono (swarmNarrowPinchAngle ρ) := swarmNarrowPinchAngle_strictMono hρ0 hρ1
  have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by
    rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
  have hq : (1258 / 10000 : ℝ) < swarmNarrowPinchAngle ρ (1 / 4) :=
    r2b_swarmNarrowPinchAngle_quarter_gt hρ0.le hρ1
  have hpick : ∀ y : ℝ, 0 < y → y < 1258 / 10000 →
      ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) (1 / 4) ∧ swarmNarrowPinchAngle ρ a = y := fun y hy0 hy1 =>
    intermediate_value_Icc (by norm_num) hcont.continuousOn
      ⟨by linarith, by linarith⟩
  obtain ⟨α₀, _, hα₀⟩ := hpick (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨α₀', _, hα₀'⟩ := hpick (1 / 9) (by norm_num) (by norm_num)
  obtain ⟨α₁, _, hα₁⟩ := hpick (1252 / 10000) (by norm_num) (by norm_num)
  obtain ⟨α_s, _, hαs⟩ := hpick (1255 / 10000) (by norm_num) (by norm_num)
  refine ⟨α₀, α₀', α₁, α_s,
    hsm.lt_iff_lt.mp (by rw [h0, hα₀]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₀, hα₀']; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₀', hα₁]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hα₁, hαs]; norm_num),
    hsm.lt_iff_lt.mp (by rw [hαs]; linarith),
    hα₀, hα₀', hα₁, hαs⟩

/-- Raw signed angle `arcsin (-(θ' 1))` of `θ' = swarmPuncDiskDiffeo2D θ`. -/
def r2bThetaRawAlpha (θ : Euc 2) : ℝ :=
  Real.arcsin (-((swarmPuncDiskDiffeo2D.toEquiv θ) 1))

/-- Globally continuous clamped wall-band distance on `BoundaryS1` (`≤ a` iff `θ' = rotAngle2D α (-e₀)`
with `|α| ≤ a`, for every `0 < a < 1/2`). -/
def r2bThetaAbsAlphaClamped (θ : Euc 2) : ℝ :=
  if (swarmPuncDiskDiffeo2D.toEquiv θ) 0 ≤ 0 then min (1 / 2 : ℝ) |r2bThetaRawAlpha θ| else 1 / 2

lemma continuousOn_r2bThetaAbsAlphaClamped :
    ContinuousOn r2bThetaAbsAlphaClamped (Metric.sphere (0 : Euc 2) 1) := by
  have hd_c : Continuous (fun θ : Euc 2 => swarmPuncDiskDiffeo2D.toEquiv θ) :=
    swarmPuncDiskDiffeo2D.contDiff_toFun.continuous
  have hraw_c : Continuous r2bThetaRawAlpha :=
    Real.continuous_arcsin.comp ((continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _ |>.comp hd_c)).neg)
  have hx_c : Continuous (fun θ : Euc 2 => (swarmPuncDiskDiffeo2D.toEquiv θ) 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hd_c)
  rw [continuousOn_iff_continuous_domRestrict]
  let S₁ : Set (Metric.sphere (0 : Euc 2) 1) := {θ | (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0}
  let S₂ : Set (Metric.sphere (0 : Euc 2) 1) := {θ | 0 ≤ (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0}
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext θ; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (isClosed_le (hx_c.comp continuous_subtype_val) continuous_const)
    (isClosed_le continuous_const (hx_c.comp continuous_subtype_val))
  · exact (continuous_const.min (hraw_c.comp continuous_subtype_val).abs).continuousOn.congr
      fun θ hθ => by
        change r2bThetaAbsAlphaClamped θ.1 = min (1 / 2 : ℝ) |r2bThetaRawAlpha θ.1|
        dsimp only [r2bThetaAbsAlphaClamped]; exact ite_eq_left hθ
  · exact continuous_const.continuousOn.congr fun θ hθ => by
      change r2bThetaAbsAlphaClamped θ.1 = (1 / 2 : ℝ)
      dsimp only [r2bThetaAbsAlphaClamped]
      by_cases h0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0
      · rw [ite_eq_left h0]
        have heq0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 = 0 := le_antisymm h0 hθ
        have hn : ‖swarmPuncDiskDiffeo2D.toEquiv θ.1‖ = 1 := by
          rw [norm_swarmPuncDiskDiffeo2D, mem_sphere_zero_iff_norm.mp θ.2]
        have hsq : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ^ 2 +
            (swarmPuncDiskDiffeo2D.toEquiv θ.1) 1 ^ 2 = 1 := by
          have := congrArg (· ^ 2) hn
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        rw [heq0, zero_pow two_ne_zero, zero_add] at hsq
        have ha1 : |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| = 1 := by
          have := sq_eq_one_iff.mp hsq; rcases this with h | h <;> simp [h]
        have hpi : (1 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
        have hraw_eq : |r2bThetaRawAlpha θ.1| = Real.pi / 2 := by
          unfold r2bThetaRawAlpha
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha1 with h | h <;>
            simp [h, Real.arcsin_one, Real.arcsin_neg, abs_of_pos (half_pos Real.pi_pos)]
        rw [hraw_eq, min_eq_left hpi]
      · exact ite_eq_right h0

lemma r2b_theta_eq_rotAnti_of_absAlpha_le {θ : BoundaryS1} {a : ℝ} (ha : a < 1 / 2)
    (h : r2bThetaAbsAlphaClamped θ.1 ≤ a) :
    (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 < 0 ∧
    |r2bThetaRawAlpha θ.1| ≤ a ∧
    swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D (r2bThetaRawAlpha θ.1) torusAntiE0 := by
  have hx_le : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    by_contra hgt; push Not at hgt
    have heq : r2bThetaAbsAlphaClamped θ.1 = 1 / 2 := ite_eq_right (not_le.mpr hgt)
    linarith
  have hmin : min (1 / 2 : ℝ) |r2bThetaRawAlpha θ.1| ≤ a := by
    simpa [r2bThetaAbsAlphaClamped, hx_le] using h
  have habs : |r2bThetaRawAlpha θ.1| ≤ a := by
    rcases le_total (1 / 2 : ℝ) |r2bThetaRawAlpha θ.1| with hm | hm
    · rw [min_eq_left hm] at hmin; linarith
    · rwa [min_eq_right hm] at hmin
  have hpi := Real.pi_gt_three
  have hcos_pos : 0 < Real.cos (r2bThetaRawAlpha θ.1) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hn : ‖swarmPuncDiskDiffeo2D.toEquiv θ.1‖ = 1 := by
    rw [norm_swarmPuncDiskDiffeo2D, norm_eq_one_of_boundaryS1 θ]
  have hy_le : |(swarmPuncDiskDiffeo2D.toEquiv θ.1) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (swarmPuncDiskDiffeo2D.toEquiv θ.1) (1 : Fin 2)).trans_eq hn
  have hsin : Real.sin (r2bThetaRawAlpha θ.1) = -((swarmPuncDiskDiffeo2D.toEquiv θ.1) 1) :=
    Real.sin_arcsin (by linarith [(abs_le.mp hy_le).2]) (by linarith [(abs_le.mp hy_le).1])
  have hsin2 : Real.sin (r2bThetaRawAlpha θ.1) ^ 2 = (swarmPuncDiskDiffeo2D.toEquiv θ.1) 1 ^ 2 := by
    rw [hsin, neg_sq]
  have hsq : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ^ 2 +
      (swarmPuncDiskDiffeo2D.toEquiv θ.1) 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hcs := Real.cos_sq_add_sin_sq (r2bThetaRawAlpha θ.1)
  have hx_eq : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 = -Real.cos (r2bThetaRawAlpha θ.1) := by
    have hsqx : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ^ 2 = Real.cos (r2bThetaRawAlpha θ.1) ^ 2 := by linarith
    nlinarith [hsqx]
  refine ⟨by linarith, habs, ?_⟩
  ext i; fin_cases i
  · simp [rotAngle2D_torusAntiE0, hx_eq]
  · simp [rotAngle2D_torusAntiE0]; linarith

lemma r2b_absAlpha_of_rotAnti {θ : BoundaryS1} {α : ℝ} (hα : |α| < 1 / 2)
    (heq : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D α torusAntiE0) :
    r2bThetaRawAlpha θ.1 = α ∧ r2bThetaAbsAlphaClamped θ.1 = |α| := by
  have hpi := Real.pi_gt_three
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hα).1], by linarith [(abs_lt.mp hα).2]⟩
  have hx0 : (swarmPuncDiskDiffeo2D.toEquiv θ.1) 0 ≤ 0 := by
    rw [heq]; simp [rotAngle2D_torusAntiE0]; linarith
  have hraw : r2bThetaRawAlpha θ.1 = α := by
    unfold r2bThetaRawAlpha; rw [heq]
    simp only [rotAngle2D_torusAntiE0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, neg_neg]
    exact Real.arcsin_sin (by linarith [(abs_lt.mp hα).1]) (by linarith [(abs_lt.mp hα).2])
  exact ⟨hraw, by unfold r2bThetaAbsAlphaClamped; rw [ite_eq_left hx0, hraw, min_eq_right hα.le]⟩

private lemma r2b_pinch_rotAnti {lam α : ℝ} (hα : |α| ≤ 1) :
    swarmNarrowPinchMap lam (rotAngle2D α torusAntiE0) =
      rotAngle2D (swarmNarrowPinchAngle lam α) torusAntiE0 := by
  have ha : rotAngle2D α torusAntiE0 = rotAngle2D (Real.pi + α) torusBaseE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
  rw [ha]; exact r2b_swarmNarrowPinchMap_rotAnti hα

lemma r2b_theta_norm_sub_e0_gt_of_absAlpha_le {ρ α_s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hαs_lt : α_s < 1 / 2) (hαs_val : swarmNarrowPinchAngle ρ α_s ≤ 1258 / 10000)
    {θ : BoundaryS1} (h : r2bThetaAbsAlphaClamped θ.1 ≤ α_s) :
    (7 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ := by
  obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le hαs_lt h
  set α := r2bThetaRawAlpha θ.1
  have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
  have hs_le : |swarmNarrowPinchAngle ρ α| ≤ 1258 / 10000 := by
    rw [abs_le]; constructor
    · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
    · exact (hsm (abs_le.mp habs).2).trans hαs_val
  by_contra hle; push Not at hle
  refine r2b_parTorus_theta_not_in_wall_of_near_e0 hρ0 hρ1 hle hs_le ?_
  rw [heq, r2b_pinch_rotAnti (by linarith)]

lemma r2b_theta_not_wall_of_absAlpha_ge {ρ α₁ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα₁0 : 0 < α₁) (hα₁_lt : α₁ < 1 / 2) (hα₁_gt : (1 / 8 : ℝ) < swarmNarrowPinchAngle ρ α₁)
    {θ : BoundaryS1} (hge : α₁ ≤ r2bThetaAbsAlphaClamped θ.1)
    {s : ℝ} (hs : |s| ≤ 1 / 8) :
    swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ.1) ≠ rotAngle2D s torusAntiE0 := by
  intro hEq
  set u := swarmPuncDiskDiffeo2D.toEquiv θ.1
  have hun : ‖u‖ = 1 := by dsimp only [u]; rw [norm_swarmPuncDiskDiffeo2D, norm_eq_one_of_boundaryS1 θ]
  have hpi := Real.pi_gt_three
  have hcos_s : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
  by_cases hu0 : 0 ≤ u 0
  · rw [swarmNarrowPinchMap_eq_id_of_nonneg hu0] at hEq
    have := congrArg (fun v : Euc 2 => v 0) hEq
    simp [rotAngle2D_torusAntiE0] at this; linarith
  · push Not at hu0
    have hy_le : |u 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_eq hun
    set α := Real.arcsin (-(u 1))
    by_cases hα1 : |α| ≤ 1
    · have hcos_a : 0 < Real.cos α :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hα1).1], by linarith [(abs_le.mp hα1).2]⟩
      have hsin_a : Real.sin α = -(u 1) :=
        Real.sin_arcsin (by linarith [(abs_le.mp hy_le).2]) (by linarith [(abs_le.mp hy_le).1])
      have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hun
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hcs := Real.cos_sq_add_sin_sq α
      have hsin2 : Real.sin α ^ 2 = u 1 ^ 2 := by rw [hsin_a, neg_sq]
      have hux : u 0 = -Real.cos α := by
        have : u 0 ^ 2 = Real.cos α ^ 2 := by linarith
        nlinarith
      have hueq : u = rotAngle2D α torusAntiE0 := by
        ext i; fin_cases i
        · simp [rotAngle2D_torusAntiE0, hux]
        · simp [rotAngle2D_torusAntiE0]; linarith
      rw [hueq, r2b_pinch_rotAnti hα1] at hEq
      have hα_ge : α₁ ≤ |α| := by
        have : r2bThetaAbsAlphaClamped θ.1 = min (1 / 2 : ℝ) |α| := ite_eq_left hu0.le
        rw [this] at hge; exact hge.trans (min_le_right _ _)
      have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
      have hs_eq : swarmNarrowPinchAngle ρ α = s := by
        have hb : |swarmNarrowPinchAngle ρ α| ≤ 1 := by
          rw [abs_le]; constructor
          · have := hsm (abs_le.mp hα1).1
            rwa [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |-1|)] at this
          · have := hsm (abs_le.mp hα1).2
            rwa [swarmNarrowPinchAngle_eq_self (by norm_num : (3 / 8 : ℝ) ≤ |1|)] at this
        have hEq' : rotAngle2D (Real.pi + swarmNarrowPinchAngle ρ α) torusBaseE0 =
            rotAngle2D (Real.pi + s) torusBaseE0 := by
          have ha : ∀ x : ℝ, rotAngle2D x torusAntiE0 = rotAngle2D (Real.pi + x) torusBaseE0 := fun x => by
            ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
          rw [← ha, ← ha]; exact hEq
        have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
          (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2,
            (abs_le.mp hs).1, (abs_le.mp hs).2]) hEq'
        linarith
      rcases le_total 0 α with hnn | hnp
      · rw [abs_of_nonneg hnn] at hα_ge
        linarith [hsm hα_ge, (abs_le.mp hs).2]
      · rw [abs_of_nonpos hnp] at hα_ge
        have := hsm (show α ≤ -α₁ by linarith)
        rw [r2b_swarmNarrowPinchAngle_neg] at this
        linarith [(abs_le.mp hs).1]
    · push Not at hα1
      have hsin1 : (3 / 8 : ℝ) ≤ Real.sin 1 := by linarith [r2b_sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 1)]
      have hsin_u : Real.sin 1 ≤ |u 1| := by
        have hsin_a : |Real.sin α| = |u 1| := by
          rw [Real.sin_arcsin (by linarith [(abs_le.mp hy_le).2]) (by linarith [(abs_le.mp hy_le).1]), abs_neg]
        rw [← hsin_a]
        have ha_hi : |α| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
        have heq_abs : |Real.sin α| = Real.sin |α| := by
          rcases le_total 0 α with hnn | hnp
          · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [(abs_le.mp ha_hi).2]))]
          · rw [abs_of_nonpos hnp, Real.sin_neg, abs_of_nonpos
              (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -α) (by linarith [(abs_le.mp ha_hi).1]), Real.sin_neg α])]
        rw [heq_abs]
        exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith [abs_nonneg α], by linarith [(abs_le.mp ha_hi).2]⟩ hα1.le
      rw [swarmNarrowPinchMap_eq_id_of_abs_ge (by rw [hun]; exact zero_lt_one)
        (by rw [hun, mul_one]; linarith)] at hEq
      have h1 := congrArg (fun v : Euc 2 => |v 1|) hEq
      simp only [rotAngle2D_torusAntiE0, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, abs_neg] at h1
      linarith [Real.abs_sin_le_abs (x := s)]

end WallBandAndAngle

section VWallPush2D

/-- Exact `b_B` wall graph `v₀ = -(stripDeriv v₁)⁻¹`. -/
def r2bVWall (s : ℝ) : ℝ := -(stripDeriv s)⁻¹

lemma continuous_r2bVWall : Continuous r2bVWall :=
  (contDiff_stripDeriv.continuous.inv₀ fun s => by linarith [(stripDeriv_bounds s).1]).neg

lemma r2bVWall_zero : r2bVWall 0 = -1 := by
  unfold r2bVWall; rw [stripDeriv_eq_arcsin_deriv (by norm_num)]; norm_num

lemma r2bVWall_bounds (s : ℝ) : -1 ≤ r2bVWall s ∧ r2bVWall s ≤ -(1 / Real.sqrt 2) := by
  obtain ⟨h1, h2⟩ := stripDeriv_bounds s
  have hpos : 0 < stripDeriv s := by linarith
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold r2bVWall
  constructor
  · have : (stripDeriv s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1; linarith
  · have : 1 / Real.sqrt 2 ≤ (stripDeriv s)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hpos h2
    linarith

lemma r2bVWall_lt_neg_705 (s : ℝ) : r2bVWall s < -(705 / 1000 : ℝ) := by
  have hb := (r2bVWall_bounds s).2
  have hsq2 : Real.sqrt 2 < 1000 / 705 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv : (705 / 1000 : ℝ) < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  linarith

lemma r2bVWall_sq_add_sq (s : ℝ) :
    (r2bVWall s) ^ 2 + s ^ 2 = 1 + s ^ 2 * Real.smoothTransition (4 * s ^ 2 - 1) := by
  unfold r2bVWall stripDeriv
  have hd : 0 < 1 - s ^ 2 * (1 - Real.smoothTransition (4 * s ^ 2 - 1)) := by
    linarith [(stripDeriv_denom_bounds s).1]
  rw [neg_sq, one_div, inv_inv, Real.sq_sqrt hd.le]; ring

lemma r2bVWall_sq_add_sq_mono {s₁ s₂ : ℝ} (h : |s₁| ≤ |s₂|) :
    (r2bVWall s₁) ^ 2 + s₁ ^ 2 ≤ (r2bVWall s₂) ^ 2 + s₂ ^ 2 := by
  rw [r2bVWall_sq_add_sq, r2bVWall_sq_add_sq]
  have hsq : s₁ ^ 2 ≤ s₂ ^ 2 := by
    rw [← sq_abs s₁, ← sq_abs s₂]; nlinarith [abs_nonneg s₁]
  have hst : Real.smoothTransition (4 * s₁ ^ 2 - 1) ≤ Real.smoothTransition (4 * s₂ ^ 2 - 1) :=
    Real.smoothTransition.monotone (by linarith)
  have hnn : 0 ≤ Real.smoothTransition (4 * s₁ ^ 2 - 1) := Real.smoothTransition.nonneg _
  nlinarith [sq_nonneg s₂]

/-- Left-side (`v 0 ≤ r2bVWall (v 1)`) horizontal push to radius `R`. -/
def r2bVWallPushNeg (R lam : ℝ) (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![v 0 - lam * max 0 (v 0 + Real.sqrt (max 0 (R ^ 2 - v 1 ^ 2))), v 1]

/-- Right-side (`v 0 ≥ r2bVWall (v 1)`) Step Q1: moves `v 0` up toward `-7/10`, preserving `‖v‖` on `‖v‖ ≥ 1 + ε`. -/
def r2bVWallQ1 (ε lam : ℝ) (v : Euc 2) : Euc 2 :=
  let w0 : ℝ := v 0 + lam * max 0 (-(7 / 10 : ℝ) - v 0)
  let mu : ℝ := Real.smoothTransition ((‖v‖ - 1) / ε)
  let delta : ℝ := max 0 (v 0 ^ 2 - w0 ^ 2)
  let r1 : ℝ := Real.sqrt (v 1 ^ 2 + mu * delta)
  WithLp.toLp 2 ![w0, if 0 ≤ v 1 then r1 else -r1]

/-- Right-side Step Q2: radial push from `(-19/20, 0)` onto `∂B(0, R)` on `w 0 ≥ -7/10`. -/
def r2bVWallQ2 (R lam : ℝ) (w : Euc 2) : Euc 2 :=
  let c0 : ℝ := -(19 / 20 : ℝ)
  let cH : Euc 2 := WithLp.toLp 2 ![c0, 0]
  let d : Euc 2 := w - cH
  let dn2 : ℝ := max (1 / 100 : ℝ) (‖d‖ ^ 2)
  let b : ℝ := c0 * (w 0 - c0)
  let tq : ℝ := (-b + Real.sqrt (b ^ 2 + dn2 * (R ^ 2 - c0 ^ 2))) / dn2
  let ts : ℝ := max 1 tq
  let chih : ℝ := Real.smoothTransition ((w 0 + 705 / 1000) / (5 / 1000))
  cH + (1 + lam * chih * (ts - 1)) • d

/-- Combined globally continuous 2D wall-avoidance push (`R = 1 + ε`). -/
def r2bVWallPush (ε δ_v lam : ℝ) (v : Euc 2) : Euc 2 :=
  if r2bVWall (v 1) ≤ v 0 then
    let l := lam * Real.smoothTransition ((v 0 - r2bVWall (v 1)) / δ_v)
    r2bVWallQ2 (1 + ε) l (r2bVWallQ1 ε l v)
  else
    let l := lam * Real.smoothTransition ((r2bVWall (v 1) - v 0) / δ_v)
    r2bVWallPushNeg (1 + ε) l v

private lemma r2b_norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma r2bVWallQ1_zero (ε : ℝ) (v : Euc 2) : r2bVWallQ1 ε 0 v = v := by
  ext i; fin_cases i
  · simp [r2bVWallQ1]
  · change (if 0 ≤ v 1 then Real.sqrt (v 1 ^ 2 + _) else -Real.sqrt (v 1 ^ 2 + _)) = v 1
    simp only [zero_mul, add_zero, sub_self, le_refl, max_eq_left, mul_zero]
    rw [Real.sqrt_sq_eq_abs]
    split_ifs with h
    · exact abs_of_nonneg h
    · rw [abs_of_neg (not_le.mp h), neg_neg]

lemma r2bVWallQ2_zero (R : ℝ) (w : Euc 2) : r2bVWallQ2 R 0 w = w := by
  simp [r2bVWallQ2]

lemma r2bVWallPushNeg_zero (R : ℝ) (v : Euc 2) : r2bVWallPushNeg R 0 v = v := by
  ext i; fin_cases i <;> simp [r2bVWallPushNeg]

lemma r2bVWallPush_zero (ε δ_v : ℝ) (v : Euc 2) : r2bVWallPush ε δ_v 0 v = v := by
  unfold r2bVWallPush; split_ifs <;> simp [r2bVWallQ1_zero, r2bVWallQ2_zero, r2bVWallPushNeg_zero]

lemma continuous_r2bVWallPush {ε δ_v : ℝ} (hε0 : 0 < ε) (_hδ0 : 0 < δ_v) :
    Continuous (fun p : ℝ × Euc 2 => r2bVWallPush ε δ_v p.1 p.2) := by
  have hv0_c : Continuous (fun p : ℝ × Euc 2 => p.2 0) :=
    (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hv1_c : Continuous (fun p : ℝ × Euc 2 => p.2 1) :=
    (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
  have hvw_c : Continuous (fun p : ℝ × Euc 2 => r2bVWall (p.2 1)) :=
    continuous_r2bVWall.comp hv1_c
  have hQ2_c : Continuous (fun p : ℝ × Euc 2 => r2bVWallQ2 (1 + ε) p.1 p.2) := by
    unfold r2bVWallQ2
    have hw0 := hv0_c
    have hd : Continuous (fun p : ℝ × Euc 2 => p.2 - WithLp.toLp 2 ![-(19 / 20 : ℝ), 0]) :=
      continuous_snd.sub continuous_const
    have hdn2 : Continuous (fun p : ℝ × Euc 2 => max (1 / 100 : ℝ) (‖p.2 - WithLp.toLp 2 ![-(19 / 20 : ℝ), 0]‖ ^ 2)) :=
      continuous_const.max (hd.norm.pow 2)
    have hb : Continuous (fun p : ℝ × Euc 2 => -(19 / 20 : ℝ) * (p.2 0 - -(19 / 20 : ℝ))) :=
      continuous_const.mul (hw0.sub continuous_const)
    have htq : Continuous (fun p : ℝ × Euc 2 =>
        (-( -(19 / 20 : ℝ) * (p.2 0 - -(19 / 20 : ℝ))) +
          Real.sqrt ((-(19 / 20 : ℝ) * (p.2 0 - -(19 / 20 : ℝ))) ^ 2 +
            max (1 / 100 : ℝ) (‖p.2 - WithLp.toLp 2 ![-(19 / 20 : ℝ), 0]‖ ^ 2) *
              ((1 + ε) ^ 2 - (-(19 / 20 : ℝ)) ^ 2))) /
          max (1 / 100 : ℝ) (‖p.2 - WithLp.toLp 2 ![-(19 / 20 : ℝ), 0]‖ ^ 2)) :=
      (hb.neg.add ((hb.pow 2).add (hdn2.mul continuous_const)).sqrt).div hdn2 fun p =>
        (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne'
    have hch : Continuous (fun p : ℝ × Euc 2 => Real.smoothTransition ((p.2 0 + 705 / 1000) / (5 / 1000))) :=
      Real.smoothTransition.continuous.comp ((hw0.add continuous_const).div_const _)
    exact continuous_const.add ((continuous_const.add ((continuous_fst.mul hch).mul
      ((continuous_const.max htq).sub continuous_const))).smul hd)
  have hPN_c : Continuous (fun p : ℝ × Euc 2 => r2bVWallPushNeg (1 + ε) p.1 p.2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hv0_c.sub (continuous_fst.mul (continuous_const.max
        (hv0_c.add (continuous_const.max (continuous_const.sub (hv1_c.pow 2))).sqrt)))
    · exact hv1_c
  let S_pos : Set (ℝ × Euc 2) := {p | r2bVWall (p.2 1) ≤ p.2 0}
  let S_neg : Set (ℝ × Euc 2) := {p | p.2 0 ≤ r2bVWall (p.2 1)}
  have hQ1_pos : ContinuousOn (fun p : ℝ × Euc 2 => r2bVWallQ1 ε p.1 p.2) S_pos := by
    have hw0_c : Continuous (fun p : ℝ × Euc 2 => p.2 0 + p.1 * max 0 (-(7 / 10 : ℝ) - p.2 0)) :=
      hv0_c.add (continuous_fst.mul (continuous_const.max (continuous_const.sub hv0_c)))
    have hmu_c : Continuous (fun p : ℝ × Euc 2 => Real.smoothTransition ((‖p.2‖ - 1) / ε)) :=
      Real.smoothTransition.continuous.comp ((continuous_snd.norm.sub continuous_const).div_const ε)
    have hr1_c : Continuous (fun p : ℝ × Euc 2 =>
        Real.sqrt (p.2 1 ^ 2 + Real.smoothTransition ((‖p.2‖ - 1) / ε) *
          max 0 (p.2 0 ^ 2 - (p.2 0 + p.1 * max 0 (-(7 / 10 : ℝ) - p.2 0)) ^ 2))) :=
      ((hv1_c.pow 2).add (hmu_c.mul (continuous_const.max ((hv0_c.pow 2).sub (hw0_c.pow 2))))).sqrt
    rw [continuousOn_iff_continuous_domRestrict]
    let A₁ : Set S_pos := {p | 0 ≤ p.1.2 1}
    let A₂ : Set S_pos := {p | p.1.2 1 ≤ 0}
    have hcovA : A₁ ∪ A₂ = Set.univ := by
      ext p; simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcovA]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_const (hv1_c.comp continuous_subtype_val))
      (isClosed_le (hv1_c.comp continuous_subtype_val) continuous_const)
    · let f1 : S_pos → Euc 2 := fun p => WithLp.toLp 2
        ![p.1.2 0 + p.1.1 * max 0 (-(7 / 10 : ℝ) - p.1.2 0),
          Real.sqrt (p.1.2 1 ^ 2 + Real.smoothTransition ((‖p.1.2‖ - 1) / ε) *
            max 0 (p.1.2 0 ^ 2 - (p.1.2 0 + p.1.1 * max 0 (-(7 / 10 : ℝ) - p.1.2 0)) ^ 2))]
      have hf1 : Continuous f1 := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact hw0_c.comp continuous_subtype_val
        · exact hr1_c.comp continuous_subtype_val)
      exact hf1.continuousOn.congr fun p hp => by
        ext i; fin_cases i
        · rfl
        · change (if 0 ≤ p.1.2 1 then _ else -_) = _; exact ite_eq_left hp
    · let f2 : S_pos → Euc 2 := fun p => WithLp.toLp 2
        ![p.1.2 0 + p.1.1 * max 0 (-(7 / 10 : ℝ) - p.1.2 0),
          -Real.sqrt (p.1.2 1 ^ 2 + Real.smoothTransition ((‖p.1.2‖ - 1) / ε) *
            max 0 (p.1.2 0 ^ 2 - (p.1.2 0 + p.1.1 * max 0 (-(7 / 10 : ℝ) - p.1.2 0)) ^ 2))]
      have hf2 : Continuous f2 := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · exact hw0_c.comp continuous_subtype_val
        · exact (hr1_c.comp continuous_subtype_val).neg)
      exact hf2.continuousOn.congr fun p hp => by
        ext i; fin_cases i
        · rfl
        · change (if 0 ≤ p.1.2 1 then _ else -_) = -_
          by_cases h0 : 0 ≤ p.1.2 1
          · rw [ite_eq_left h0]
            have hy0 : p.1.2 1 = 0 := le_antisymm hp h0
            have hx_ge : -1 ≤ p.1.2 0 := by
              have hp' : r2bVWall (p.1.2 1) ≤ p.1.2 0 := p.2
              rw [hy0, r2bVWall_zero] at hp'; exact hp'
            have hmd : Real.smoothTransition ((‖p.1.2‖ - 1) / ε) *
                max 0 (p.1.2 0 ^ 2 - (p.1.2 0 + p.1.1 * max 0 (-(7 / 10 : ℝ) - p.1.2 0)) ^ 2) = 0 := by
              by_cases h7 : p.1.2 0 ≤ -(7 / 10 : ℝ)
              · have hn1 : ‖p.1.2‖ ≤ 1 := by
                  have hsq := r2b_norm_sq_euc2 p.1.2; rw [hy0] at hsq
                  nlinarith [norm_nonneg p.1.2]
                rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le),
                  zero_mul]
              · push Not at h7
                rw [max_eq_left (by linarith : -(7 / 10 : ℝ) - p.1.2 0 ≤ 0), mul_zero, add_zero, sub_self,
                  max_self, mul_zero]
            simp [hy0, hmd]
          · exact ite_eq_right h0
  have hcov : S_pos ∪ S_neg = Set.univ := by
    ext p; simp only [S_pos, S_neg, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hvw_c hv0_c) (isClosed_le hv0_c hvw_c)
  · let lp : ℝ × Euc 2 → ℝ := fun p => p.1 * Real.smoothTransition ((p.2 0 - r2bVWall (p.2 1)) / δ_v)
    have hlp_c : Continuous lp :=
      continuous_fst.mul (Real.smoothTransition.continuous.comp ((hv0_c.sub hvw_c).div_const δ_v))
    have hq1 : ContinuousOn (fun p : ℝ × Euc 2 => r2bVWallQ1 ε (lp p) p.2) S_pos :=
      hQ1_pos.comp (hlp_c.prodMk continuous_snd).continuousOn (fun p hp => hp)
    exact (hQ2_c.comp_continuousOn (hlp_c.continuousOn.prodMk hq1)).congr fun p hp => by
      have hp' : r2bVWall (p.2 1) ≤ p.2 0 := hp
      dsimp only [r2bVWallPush]; rw [ite_eq_left hp']; rfl
  · let ln : ℝ × Euc 2 → ℝ := fun p => p.1 * Real.smoothTransition ((r2bVWall (p.2 1) - p.2 0) / δ_v)
    have hln_c : Continuous ln :=
      continuous_fst.mul (Real.smoothTransition.continuous.comp ((hvw_c.sub hv0_c).div_const δ_v))
    exact (hPN_c.comp (hln_c.prodMk continuous_snd)).continuousOn.congr fun p hp => by
      dsimp only [r2bVWallPush, Function.comp_apply, ln]
      by_cases h0 : r2bVWall (p.2 1) ≤ p.2 0
      · rw [ite_eq_left h0]
        have hp' : p.2 0 ≤ r2bVWall (p.2 1) := hp
        have heq : p.2 0 = r2bVWall (p.2 1) := le_antisymm hp' h0
        have hz1 : Real.smoothTransition ((p.2 0 - r2bVWall (p.2 1)) / δ_v) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by rw [heq, sub_self, zero_div])
        have hz2 : Real.smoothTransition ((r2bVWall (p.2 1) - p.2 0) / δ_v) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by rw [heq, sub_self, zero_div])
        rw [hz1, hz2, mul_zero, r2bVWallQ1_zero, r2bVWallQ2_zero, r2bVWallPushNeg_zero]
      · rw [ite_eq_right h0]

private lemma r2b_quad_root_props {dn2 b c0 R : ℝ} (hdn : 0 < dn2) (hc : c0 ^ 2 < R ^ 2) :
    let disc := b ^ 2 + dn2 * (R ^ 2 - c0 ^ 2)
    let tq := (-b + Real.sqrt disc) / dn2
    dn2 * tq ^ 2 + 2 * b * tq + c0 ^ 2 = R ^ 2 ∧
    (dn2 + 2 * b + c0 ^ 2 ≤ R ^ 2 → 1 ≤ tq) ∧
    (R ^ 2 ≤ dn2 + 2 * b + c0 ^ 2 → tq ≤ 1) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ tq → dn2 * t ^ 2 + 2 * b * t + c0 ^ 2 ≤ R ^ 2) := by
  intro disc tq
  have hdisc : 0 < disc := by dsimp only [disc]; nlinarith [sq_nonneg b]
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
  set tm := (-b - Real.sqrt disc) / dn2
  have htm : tm < 0 := by
    apply div_neg_of_neg_of_pos _ hdn
    have hlt : |b| < Real.sqrt disc := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [disc]; nlinarith)
    linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]
  have hfac : ∀ t : ℝ, dn2 * t ^ 2 + 2 * b * t + c0 ^ 2 - R ^ 2 = dn2 * (t - tq) * (t - tm) := fun t => by
    dsimp only [tq, tm]
    have h1 : (t - (-b + Real.sqrt disc) / dn2) * (t - (-b - Real.sqrt disc) / dn2) =
        ((dn2 * t + b) ^ 2 - Real.sqrt disc ^ 2) / dn2 ^ 2 := by
      field_simp [hdn.ne']; ring
    rw [mul_assoc dn2, h1, hsq]
    dsimp only [disc]; field_simp [hdn.ne']; ring
  refine ⟨by have := hfac tq; linarith, fun hle => ?_, fun hge => ?_, fun t ht1 ht2 => ?_⟩
  · by_contra h; push Not at h
    have := hfac 1; nlinarith [mul_pos (mul_pos hdn (show 0 < 1 - tq by linarith)) (show 0 < 1 - tm by linarith)]
  · by_contra h; push Not at h
    have := hfac 1; nlinarith [mul_pos (mul_pos hdn (show 0 < tq - 1 by linarith)) (show 0 < 1 - tm by linarith)]
  · have := hfac t
    have hnp : dn2 * (t - tq) * (t - tm) ≤ 0 := by
      have : 0 ≤ dn2 * (tq - t) * (t - tm) := mul_nonneg (mul_nonneg hdn.le (by linarith)) (by linarith)
      linarith
    linarith

set_option maxHeartbeats 1200000 in
/-- Key geometric invariants of `r2bVWallPush ε δ_v lam v` for `lam ∈ [0, 1]`. -/
lemma r2bVWallPush_props {ε δ_v lam : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ_v)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (v : Euc 2) :
    let v' := r2bVWallPush ε δ_v lam v
    ‖v'‖ ≤ max ‖v‖ (1 + ε) ∧
    (1 + ε ≤ ‖v‖ → 1 + ε ≤ ‖v'‖) ∧
    (v 0 ≠ r2bVWall (v 1) → v' 0 ≠ r2bVWall (v' 1)) ∧
    (lam = 1 → ‖v‖ ≤ 1 + ε → δ_v ≤ |v 0 - r2bVWall (v 1)| → ‖v'‖ = 1 + ε) := by
  set R := 1 + ε
  have hR1 : 1 < R := by linarith
  have hc0 : (-(19 / 20 : ℝ)) ^ 2 < R ^ 2 := by nlinarith
  have hst_01 : ∀ x, 0 ≤ Real.smoothTransition x ∧ Real.smoothTransition x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  by_cases hside : r2bVWall (v 1) ≤ v 0
  · set l := lam * Real.smoothTransition ((v 0 - r2bVWall (v 1)) / δ_v)
    have hl_0 : 0 ≤ l := mul_nonneg hl0 (hst_01 _).1
    have hl_1 : l ≤ 1 := by
      have h1 := Real.smoothTransition.nonneg ((v 0 - r2bVWall (v 1)) / δ_v)
      have h2 := Real.smoothTransition.le_one ((v 0 - r2bVWall (v 1)) / δ_v)
      dsimp only [l]; nlinarith
    set w := r2bVWallQ1 ε l v
    have hw_def : r2bVWallPush ε δ_v lam v = r2bVWallQ2 R l w := by
      unfold r2bVWallPush; exact ite_eq_left hside
    -- Properties of `w = Q1 ε l v`:
    have hw0_ge_v0 : v 0 ≤ w 0 := by
      change v 0 ≤ v 0 + l * max 0 (-(7 / 10 : ℝ) - v 0)
      nlinarith [le_max_left (0 : ℝ) (-(7 / 10 : ℝ) - v 0)]
    have hw0_sq_le : w 0 ^ 2 ≤ v 0 ^ 2 := by
      change (v 0 + l * max 0 (-(7 / 10 : ℝ) - v 0)) ^ 2 ≤ v 0 ^ 2
      by_cases h7 : v 0 ≤ -(7 / 10 : ℝ)
      · rw [max_eq_right (by linarith)]
        have hlo : v 0 ≤ v 0 + l * (-(7 / 10 : ℝ) - v 0) := by nlinarith
        have hhi : v 0 + l * (-(7 / 10 : ℝ) - v 0) ≤ 0 := by nlinarith
        nlinarith
      · rw [max_eq_left (by linarith), mul_zero, add_zero]
    have hw_norm_sq : ‖w‖ ^ 2 = w 0 ^ 2 + v 1 ^ 2 +
        Real.smoothTransition ((‖v‖ - 1) / ε) * (v 0 ^ 2 - w 0 ^ 2) := by
      rw [r2b_norm_sq_euc2]; dsimp only [w, r2bVWallQ1]
      have hsub_nn : 0 ≤ v 0 ^ 2 - (v 0 + l * max 0 (-(7 / 10 : ℝ) - v 0)) ^ 2 := by
        simpa [w, r2bVWallQ1] using sub_nonneg.mpr hw0_sq_le
      have harg_nn : 0 ≤ v 1 ^ 2 + Real.smoothTransition ((‖v‖ - 1) / ε) *
          (v 0 ^ 2 - (v 0 + l * max 0 (-(7 / 10 : ℝ) - v 0)) ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (hst_01 _).1 hsub_nn)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_right hsub_nn]
      split_ifs <;> simp [Real.sq_sqrt harg_nn, add_assoc]
    have hw_norm_le : ‖w‖ ≤ ‖v‖ := by
      have h1 : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [hw_norm_sq, r2b_norm_sq_euc2]
        nlinarith [(hst_01 ((‖v‖ - 1) / ε)).2, hw0_sq_le]
      nlinarith [norm_nonneg w, norm_nonneg v]
    have hw_norm_eq_of_ge : R ≤ ‖v‖ → ‖w‖ = ‖v‖ := fun hvR => by
      have hmu1 : Real.smoothTransition ((‖v‖ - 1) / ε) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε0]; linarith)
      have h1 : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by rw [hw_norm_sq, hmu1, r2b_norm_sq_euc2]; ring
      nlinarith [norm_nonneg w, norm_nonneg v]
    have hw1_abs_ge : |v 1| ≤ |w 1| := by
      have hsq1 : v 1 ^ 2 ≤ w 1 ^ 2 := by
        have h := hw_norm_sq; rw [r2b_norm_sq_euc2] at h
        nlinarith [(hst_01 ((‖v‖ - 1) / ε)).1, hw0_sq_le]
      rw [← sq_le_sq]; exact hsq1
    have hw_wall : r2bVWall (v 1) < v 0 → r2bVWall (w 1) < w 0 := fun hgt => by
      by_cases h7 : -(7 / 10 : ℝ) ≤ w 0
      · exact (r2bVWall_lt_neg_705 (w 1)).trans_le (by linarith)
      · push Not at h7
        have hv0_neg : v 0 < 0 := by linarith
        have hvw_neg : r2bVWall (v 1) < 0 := (r2bVWall_lt_neg_705 (v 1)).trans (by norm_num)
        have hsq_v : v 0 ^ 2 < (r2bVWall (v 1)) ^ 2 := by nlinarith
        have hmono := r2bVWall_sq_add_sq_mono hw1_abs_ge
        have hw_sq_le : w 0 ^ 2 + w 1 ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by
          rw [← r2b_norm_sq_euc2, ← r2b_norm_sq_euc2]; nlinarith [norm_nonneg w, norm_nonneg v]
        have hsq_w : w 0 ^ 2 < (r2bVWall (w 1)) ^ 2 := by linarith
        have hww_neg : r2bVWall (w 1) < 0 := (r2bVWall_lt_neg_705 (w 1)).trans (by norm_num)
        nlinarith
    -- Properties of `Q2 R l w`:
    set c0 : ℝ := -(19 / 20 : ℝ)
    set cH : Euc 2 := WithLp.toLp 2 ![c0, 0]
    set d : Euc 2 := w - cH
    set dn2 : ℝ := max (1 / 100 : ℝ) (‖d‖ ^ 2)
    set b : ℝ := c0 * (w 0 - c0)
    set disc : ℝ := b ^ 2 + dn2 * (R ^ 2 - c0 ^ 2)
    set tq : ℝ := (-b + Real.sqrt disc) / dn2
    set ts : ℝ := max 1 tq
    set chih : ℝ := Real.smoothTransition ((w 0 + 705 / 1000) / (5 / 1000))
    set t_eff : ℝ := 1 + l * chih * (ts - 1)
    have hq2_eq : r2bVWallQ2 R l w = cH + t_eff • d := rfl
    have hdn2_pos : 0 < dn2 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hdisc_pos : 0 < disc := by
      dsimp only [disc]; nlinarith [sq_nonneg b]
    have hlc0 : 0 ≤ l * chih :=
      mul_nonneg hl_0 (Real.smoothTransition.nonneg ((w 0 + 705 / 1000) / (5 / 1000)))
    have ht_eff_ge1 : 1 ≤ t_eff := by
      dsimp only [t_eff]; nlinarith [le_max_left (1 : ℝ) tq]
    have ht_eff_le_ts : t_eff ≤ ts := by
      have hch0 := Real.smoothTransition.nonneg ((w 0 + 705 / 1000) / (5 / 1000))
      have hch1 := Real.smoothTransition.le_one ((w 0 + 705 / 1000) / (5 / 1000))
      have hlc : l * chih ≤ 1 := by dsimp only [chih]; nlinarith
      dsimp only [t_eff]; nlinarith [le_max_left (1 : ℝ) tq]
    have hquad_id : ∀ t : ℝ, ‖cH + t • d‖ ^ 2 = c0 ^ 2 + 2 * b * t + ‖d‖ ^ 2 * t ^ 2 := fun t => by
      rw [r2b_norm_sq_euc2, r2b_norm_sq_euc2]
      simp only [cH, d, b, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_add]
      ring
    have hd_sq_of_ge : -(705 / 1000 : ℝ) ≤ w 0 → dn2 = ‖d‖ ^ 2 := fun h705 => by
      have h0 : (245 / 1000 : ℝ) ≤ d 0 := by simp [d, cH, c0]; linarith
      have : (1 / 100 : ℝ) ≤ ‖d‖ ^ 2 := by rw [r2b_norm_sq_euc2]; nlinarith [sq_nonneg (d 1)]
      exact max_eq_right this
    obtain ⟨htq_root, htq_ge1_of, htq_le1_of, hquad_le⟩ :=
      r2b_quad_root_props (b := b) (c0 := c0) hdn2_pos (by dsimp only [c0]; exact hc0)
    have htq_root' : dn2 * tq ^ 2 + 2 * b * tq + c0 ^ 2 = R ^ 2 := htq_root
    have hquad_le' : ∀ t : ℝ, 1 ≤ t → t ≤ tq → dn2 * t ^ 2 + 2 * b * t + c0 ^ 2 ≤ R ^ 2 := hquad_le
    have hq2_of_le : w 0 ≤ -(705 / 1000 : ℝ) → r2bVWallQ2 R l w = w := fun hle => by
      have hch0 : chih = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hq2_eq]; dsimp only [t_eff]; rw [hch0, mul_zero, zero_mul, add_zero, one_smul]
      simp [d]
    have h1_eq_of : -(705 / 1000 : ℝ) ≤ w 0 → dn2 + 2 * b + c0 ^ 2 = ‖w‖ ^ 2 := fun h705 => by
      have := hquad_id 1; rw [one_smul] at this; simp only [d, add_sub_cancel] at this
      rw [hd_sq_of_ge h705]; linarith
    have hq2_norm_le : ‖r2bVWallQ2 R l w‖ ≤ max ‖w‖ R := by
      by_cases h705 : w 0 ≤ -(705 / 1000 : ℝ)
      · rw [hq2_of_le h705]; exact le_max_left _ _
      · push Not at h705
        have hdn := hd_sq_of_ge h705.le
        have h1v := h1_eq_of h705.le
        by_cases hwR : ‖w‖ ≤ R
        · have htq1 : 1 ≤ tq := htq_ge1_of (by nlinarith [norm_nonneg w])
          have hle_R2 : ‖r2bVWallQ2 R l w‖ ^ 2 ≤ R ^ 2 := by
            rw [hq2_eq, hquad_id, ← hdn]
            have : t_eff ≤ tq := by simpa [ts, max_eq_right htq1] using ht_eff_le_ts
            linarith [hquad_le' t_eff ht_eff_ge1 this]
          exact le_trans (by nlinarith [norm_nonneg (r2bVWallQ2 R l w)]) (le_max_right _ _)
        · push Not at hwR
          have htq1 : tq ≤ 1 := htq_le1_of (by nlinarith [norm_nonneg w])
          have hte1 : t_eff = 1 := by dsimp only [t_eff, ts]; rw [max_eq_left htq1]; ring
          rw [hq2_eq, hte1, one_smul]; simp only [d, add_sub_cancel]; exact le_max_left _ _
    have hq2_of_norm_ge : R ≤ ‖w‖ → r2bVWallQ2 R l w = w := fun hwR => by
      by_cases h705 : w 0 ≤ -(705 / 1000 : ℝ)
      · exact hq2_of_le h705
      · push Not at h705
        have h1v := h1_eq_of h705.le
        have htq1 : tq ≤ 1 := htq_le1_of (by nlinarith [norm_nonneg w])
        have hte1 : t_eff = 1 := by dsimp only [t_eff, ts]; rw [max_eq_left htq1]; ring
        rw [hq2_eq, hte1, one_smul]; simp [d]
    rw [hw_def]
    refine ⟨hq2_norm_le.trans (max_le_max_right R hw_norm_le),
      fun hvR => by rw [hq2_of_norm_ge (by rw [hw_norm_eq_of_ge hvR]; exact hvR), hw_norm_eq_of_ge hvR]; exact hvR,
      fun hne => by
        have hgt : r2bVWall (v 1) < v 0 := lt_of_le_of_ne hside (Ne.symm hne)
        by_cases h705 : w 0 ≤ -(705 / 1000 : ℝ)
        · rw [hq2_of_le h705]; exact (hw_wall hgt).ne'
        · push Not at h705
          have hq0 : -(705 / 1000 : ℝ) ≤ (r2bVWallQ2 R l w) 0 := by
            rw [hq2_eq]; simp only [cH, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul, Matrix.cons_val_zero]
            have : 0 ≤ w 0 - c0 := by dsimp only [c0]; linarith
            nlinarith
          exact ((r2bVWall_lt_neg_705 _).trans_le hq0).ne',
      fun hl_eq hvR hgap => by
        rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hgap
        have hl1' : l = 1 := by
          dsimp only [l]; rw [hl_eq, one_mul]
          exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ0]; linarith)
        have hw0_7 : -(7 / 10 : ℝ) ≤ w 0 := by
          change -(7 / 10 : ℝ) ≤ v 0 + l * max 0 (-(7 / 10 : ℝ) - v 0)
          rw [hl1', one_mul]; linarith [le_max_right (0 : ℝ) (-(7 / 10 : ℝ) - v 0)]
        have hch1 : chih = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have hdn := hd_sq_of_ge (by linarith)
        have hw_le_R : ‖w‖ ≤ R := hw_norm_le.trans hvR
        have h1v := h1_eq_of (by linarith)
        have htq_ge1 : 1 ≤ tq := htq_ge1_of (by nlinarith [norm_nonneg w])
        have hte : t_eff = tq := by dsimp only [t_eff, ts]; rw [hl1', hch1, max_eq_right htq_ge1]; ring
        have hsq : ‖r2bVWallQ2 R l w‖ ^ 2 = R ^ 2 := by
          rw [hq2_eq, hte, hquad_id, ← hdn]; linarith [htq_root']
        nlinarith [norm_nonneg (r2bVWallQ2 R l w)]⟩
  · push Not at hside
    set l := lam * Real.smoothTransition ((r2bVWall (v 1) - v 0) / δ_v)
    have hl_0 : 0 ≤ l := mul_nonneg hl0 (hst_01 _).1
    have hl_1 : l ≤ 1 := by
      have h1 := Real.smoothTransition.nonneg ((r2bVWall (v 1) - v 0) / δ_v)
      have h2 := Real.smoothTransition.le_one ((r2bVWall (v 1) - v 0) / δ_v)
      dsimp only [l]; nlinarith
    have hv'_def : r2bVWallPush ε δ_v lam v = r2bVWallPushNeg R l v := by
      unfold r2bVWallPush; exact ite_eq_right (not_le.mpr hside)
    have hv0_neg : v 0 < 0 := hside.trans ((r2bVWall_lt_neg_705 (v 1)).trans (by norm_num))
    set sR := Real.sqrt (max 0 (R ^ 2 - v 1 ^ 2))
    have h0_le : (r2bVWallPushNeg R l v) 0 ≤ v 0 := by
      simp only [r2bVWallPushNeg, Matrix.cons_val_zero]
      nlinarith [le_max_left (0 : ℝ) (v 0 + sR)]
    have h1_eq : (r2bVWallPushNeg R l v) 1 = v 1 := by simp [r2bVWallPushNeg]
    rw [hv'_def]
    refine ⟨?_, ?_, fun _ => by rw [h1_eq]; exact (h0_le.trans_lt hside).ne, fun hl_eq hvR hgap => ?_⟩
    · by_cases hle : v 0 + sR ≤ 0
      · have heq : r2bVWallPushNeg R l v = v := by
          ext i; fin_cases i
          · simp [r2bVWallPushNeg, sR, max_eq_left hle]
          · simp [r2bVWallPushNeg]
        rw [heq]; exact le_max_left _ _
      · push Not at hle
        have hge_neg : -sR ≤ (r2bVWallPushNeg R l v) 0 := by
          change -sR ≤ v 0 - l * max 0 (v 0 + sR)
          rw [max_eq_right hle.le]; nlinarith
        have hv1_le_R : v 1 ^ 2 ≤ R ^ 2 := by
          by_contra hgt; push Not at hgt
          have : sR = 0 := by dsimp only [sR]; rw [max_eq_left (by linarith), Real.sqrt_zero]
          linarith
        have hsq : ‖r2bVWallPushNeg R l v‖ ^ 2 ≤ R ^ 2 := by
          rw [r2b_norm_sq_euc2, h1_eq]
          have hsR2 : sR ^ 2 = R ^ 2 - v 1 ^ 2 := by
            dsimp only [sR]; rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
          nlinarith [Real.sqrt_nonneg (max 0 (R ^ 2 - v 1 ^ 2))]
        exact le_trans (by nlinarith [norm_nonneg (r2bVWallPushNeg R l v)]) (le_max_right _ _)
    · intro hvR
      have hsq : ‖v‖ ^ 2 ≤ ‖r2bVWallPushNeg R l v‖ ^ 2 := by
        rw [r2b_norm_sq_euc2, r2b_norm_sq_euc2, h1_eq]; nlinarith
      nlinarith [norm_nonneg v, norm_nonneg (r2bVWallPushNeg R l v)]
    · rw [abs_of_neg (sub_neg.mpr hside), neg_sub] at hgap
      have hl1' : l = 1 := by
        dsimp only [l]; rw [hl_eq, one_mul]
        exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ0]; linarith)
      have hv1_le : v 1 ^ 2 ≤ R ^ 2 := by
        have := r2b_norm_sq_euc2 v; nlinarith [norm_nonneg v, sq_nonneg (v 0)]
      have hsR2 : sR ^ 2 = R ^ 2 - v 1 ^ 2 := by
        dsimp only [sR]; rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]
      have hpos : 0 ≤ v 0 + sR := by
        have hv2 : v 0 ^ 2 ≤ sR ^ 2 := by rw [hsR2]; have := r2b_norm_sq_euc2 v; nlinarith [norm_nonneg v]
        nlinarith [Real.sqrt_nonneg (max 0 (R ^ 2 - v 1 ^ 2))]
      have h0_eq : (r2bVWallPushNeg R l v) 0 = -sR := by
        change v 0 - l * max 0 (v 0 + sR) = -sR
        rw [hl1', one_mul, max_eq_right hpos]; ring
      have hsq : ‖r2bVWallPushNeg R l v‖ ^ 2 = R ^ 2 := by
        rw [r2b_norm_sq_euc2, h0_eq, h1_eq, neg_sq, hsR2]; ring
      nlinarith [norm_nonneg (r2bVWallPushNeg R l v)]

end VWallPush2D

section ParTorusWallClearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma r2b_parTorus_mem_v6KbB_iff
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)) ∈ v6StepDKbB Qv ↔
      ∃ s : ℝ,
        s ^ 2 + (α + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 ∧
        swarmNarrowPinchMap ρ (swarmPuncDiskDiffeo2D.toEquiv θ.1) = rotAngle2D s torusAntiE0 ∧
        v 0 = r2bVWall (v 1) := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgn hα16 hρ0 hρ32
    (norm_eq_one_of_boundaryS1 θ) (norm_eq_one_of_boundaryS1 φ) hv0 hv1).2
  have hz4 : swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  unfold r2bVWall
  rw [← r2b_swarmParTorusMap_mem_meridianB_iff sgn hα0 hα200 hρ0 hρ8 θ φ hv0 hv1]
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, p, hp⟩
    have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
      rw [hLift.basisB_map_eq k p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
    have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
    by_cases hkm : k = m
    · subst hkm
      exact ⟨p, (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
        hz4 hp4 (hp.symm.trans hp_eq)⟩
    · exfalso
      have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
      have h2 := (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le ⟨_, hp4, rfl⟩
      rw [← hp_eq, hp] at h2
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hkm)) h1 h2
  · rintro ⟨p, hp⟩
    refine Set.mem_iUnion.mpr ⟨m, p, ?_⟩
    rw [hLift.basisB_map_eq m p, ← swarmModelMeridianB.agrees_boundary p, hp]

set_option maxHeartbeats 1600000 in
/-- **100% `b_B`-Free Parallel-Torus Wall-Clearance Push (`r2b_parTorus_clear_wall_bB_free`)**:
For any `.parallelTorus m` puncture `(k, j)`, pushes a continuous disc `f : parabLens2D → M`
(disjoint from `K_avoid ∪ v6StepDKbB Qv`, inside open `U_shell`, boundary missing `G '' K_band`)
completely off `{r2bThetaAbsAlphaClamped θ < α_s} × S¹ × closedBall 0 (1 + ε/2)` via Steps 1A + 1B,
introducing **ZERO** `v6StepDKbB Qv` hits, preserving `K_avoid`-disjointness and `U_shell`, and
fixing `parabLensBdry2D`! -/
theorem r2b_parTorus_clear_wall_bB_free
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (m : Qv.Q.S.κ) (sgn : Bool) (α_par ρ : ℝ)
    (hα : |α_par| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB)
    (hkind_eq : S1.kind k j = .parallelTorus m sgn α_par ρ hα hρ0 hρ hA hB)
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) (K_avoid ∪ v6StepDKbB Qv))
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hBand_avoid : ∀ θ φ : BoundaryS1, ∀ v : ClosedD2,
      (7 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ →
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ K_avoid ∧
      (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈ U_shell)
    (hBdry_miss : Disjoint (f '' parabLensBdry2D) ((S1.t k).torusMap j '' modelPuncturedTorus4D)) :
    ∃ (α₁ α_s ε_w : ℝ),
      0 < α₁ ∧ α₁ < α_s ∧ α_s < 1 / 4 ∧ 0 < ε_w ∧ ε_w ≤ 1 / 32 ∧
      (∀ θ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 →
        ∀ φ : BoundaryS1, ∀ v : Euc 2, (θ, φ) ∈ torusPunctured2D → ‖v‖ ≤ 1 + ε_w →
          torusThickMap θ.1 φ.1 v ∈ (S1.t k).torusOpenDom j ∧
          (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∉ v6StepDKbB Qv) ∧
      ∃ f' : Euc 2 → M,
        ContinuousOn f' parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
        Disjoint (f' '' parabLens2D) (K_avoid ∪ v6StepDKbB Qv) ∧
        f' '' parabLens2D ⊆ U_shell ∧
        (∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
          r2bThetaAbsAlphaClamped θ.1 < α_s → ‖v‖ ≤ 1 + ε_w →
          f' p ≠ (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v)) ∧
        f' '' parabLens2D ⊆ f '' parabLens2D ∪
          (S1.t k).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
            torusThickMap p.1.1.1 p.1.2.1 p.2) ''
              ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ
                Metric.closedBall (0 : Euc 2) (1 + 4 * ε_w))) := by
  classical
  have hk_kind := hKind k j; have hk_ext := hExt k j
  rw [hkind_eq] at hk_kind hk_ext
  obtain ⟨hα0, hα200, hρ8, _, _⟩ := hk_kind
  obtain ⟨ε_ext, hεext0, hExt_eq⟩ := hk_ext
  have hρ1 : ρ ≤ 1 := by linarith
  obtain ⟨α₀, α₀', α₁, α_s, hα₀0, hα₀lt, hα₀'lt, hα₁lt, hαs_lt, hval0, hval0', hval1, hvals⟩ :=
    r2b_exists_pinch_thresholds hρ0 hρ1
  obtain ⟨ε_in, hεin0, hin⟩ :=
    r2b_stage1_innerQ_collar_disj_all_capBdy Qv hLift hCorner_pw S1 hKind hExt k j
  let G := (S1.t k).torusMap j
  let UG := (S1.t k).torusOpenDom j
  -- Open neighborhood of `K_band := {r2bThetaAbsAlphaClamped θ ≤ α_s} × S¹ × D²` avoiding `K_avoid ∪ f '' bdry` inside `U_shell`:
  have hQ_gt : ∀ θ φ : BoundaryS1, r2bThetaAbsAlphaClamped θ.1 ≤ α_s →
      (7 / 16 : ℝ) ^ 2 < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := fun θ φ h => by
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) h
    nlinarith [sq_nonneg ‖φ.1 - torusBaseE0‖]
  have hbdry_sub : parabLensBdry2D ⊆ parabLens2D := by
    intro p ⟨hp0, hor⟩
    have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
    refine ⟨hp0, ?_, ?_⟩ <;> (rcases hor with h | h <;> linarith)
  have hBdry_cpt : IsCompact parabLensBdry2D := by
    have hp0 : Continuous (fun p : Euc 2 => p 0) := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
    have hp1 : Continuous (fun p : Euc 2 => p 1) := (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    have hcl : IsClosed parabLensBdry2D :=
      (isClosed_le hp0.abs continuous_const).inter
        ((isClosed_eq hp1 ((hp0.pow 2).sub continuous_const)).union
          (isClosed_eq hp1 (continuous_const.sub (hp0.pow 2))))
    exact isCompact_parabLens2D.of_isClosed_subset hcl hbdry_sub
  have hBdry_cl : IsClosed (f '' parabLensBdry2D) :=
    (hBdry_cpt.image_of_continuousOn (hf_cont.mono hbdry_sub)).isClosed
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact ((S1.t k).htor_open j) v0_isCompact_modelPuncturedTorus4D
      ((S1.t k).htor_dom j) ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) ((S1.t k).htor_inj j)
  let mkT : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hmkT_c : Continuous mkT :=
    s32c_torusThickMap_continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).comp continuous_fst).prodMk continuous_snd)
  have hBand_cpt : ∀ a : ℝ, IsCompact {q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ a} := fun a => by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    exact IsClosed.isCompact (isClosed_le
      ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp continuous_fst)
      continuous_const)
  let K_b0 : Set Euc4 := mkT '' ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ
    Metric.closedBall (0 : Euc 2) 1)
  have hKb0_cpt : IsCompact K_b0 := ((hBand_cpt α_s).prod (isCompact_closedBall 0 1)).image hmkT_c
  let U_b0 : Set Euc4 :=
    Metric.thickening r_inj modelPuncturedTorus4D ∩
      G ⁻¹' (U_shell ∩ (K_avoid ∪ f '' parabLensBdry2D)ᶜ)
  have hUb0_open : IsOpen U_b0 :=
    (((S1.t k).htor_cd j).continuousOn.mono hrinj_sub).isOpen_inter_preimage
      Metric.isOpen_thickening (hU_open.inter (hK_cl.union hBdry_cl).isOpen_compl)
  have hKb0_sub : K_b0 ⊆ U_b0 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
    have h7 := r2b_theta_norm_sub_e0_gt_of_absAlpha_le hρ0 hρ1 (by linarith) (by linarith) hθ
    have hq_mem : (θ, φ) ∈ torusPunctured2D := by
      change (1 / 16 : ℝ) ≤ _; linarith [hQ_gt θ φ hθ]
    have hmod : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
      ⟨((θ, φ), ⟨v, hv⟩), ⟨hq_mem, trivial⟩, rfl⟩
    have hba := hBand_avoid θ φ ⟨v, hv⟩ h7
    refine ⟨Metric.self_subset_thickening hrinj0 _ hmod, hba.2, ?_⟩
    rintro (hKa | hBd)
    · exact hba.1 hKa
    · exact Set.disjoint_left.mp hBdry_miss hBd ⟨_, hmod, rfl⟩
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKb0_cpt.exists_thickening_subset_open hUb0_open hKb0_sub
  -- Choose `ε` small enough for `1 + 2 * ε < min (1 + ε_ext) (5/4)` and inside `r_b` and `ε_in`:
  let ε : ℝ := min (min (1 / 32 : ℝ) (ε_ext / 4)) (min (r_b / 2) (ε_in / 2))
  have hε0 : 0 < ε := lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  have hε32 : ε ≤ 1 / 32 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ext : 2 * ε < ε_ext := by
    have : ε ≤ ε_ext / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε_rb : 2 * ε ≤ r_b := by
    have : ε ≤ r_b / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_in : ε ≤ ε_in := by
    have : ε ≤ ε_in / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let K_supp : Set Euc4 :=
    mkT '' ({q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε))
  have hKsupp_cpt : IsCompact K_supp :=
    ((hBand_cpt α_s).prod (isCompact_closedBall 0 (1 + 2 * ε))).image hmkT_c
  have hKsupp_sub_Ub0 : K_supp ⊆ U_b0 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    by_cases hv1 : ‖v‖ ≤ 1
    · exact hKb0_sub ⟨((θ, φ), v), ⟨hθ, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · push Not at hv1
      let vp : Euc 2 := ‖v‖⁻¹ • v
      have hvpn : ‖vp‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
      have hvd : ‖v - vp‖ = ‖v‖ - 1 := by
        have : v - vp = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg (by
          have : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1.le; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      refine hrb_sub (Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 vp,
        ⟨((θ, φ), vp), ⟨hθ, mem_closedBall_zero_iff.mpr hvpn.le⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hnv : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 vp‖ ≤ (1 / 2 : ℝ) * ‖v - vp‖ := by
        unfold torusThickMap
        have hsubE : ∀ a b c d : Euc 2, euc2ProdToEuc4 (a, b) - euc2ProdToEuc4 (c, d) =
            euc2ProdToEuc4 (a - c, b - d) := fun a b c d => (map_sub euc2ProdToEuc4CLM (a, b) (c, d)).symm
        rw [hsubE]
        have hsq : ∀ a b : Euc 2, ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b => by
          have h : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
          nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
        have hf : (1 + (1 / 4 : ℝ) * v 0) • θ.1 - (1 + (1 / 4 : ℝ) * vp 0) • θ.1 =
            ((1 / 4 : ℝ) * (v - vp) 0) • θ.1 := by rw [← sub_smul]; congr 1; simp [PiLp.sub_apply]; ring
        have hs : (1 + (1 / 4 : ℝ) * v 1) • φ.1 - (1 + (1 / 4 : ℝ) * vp 1) • φ.1 =
            ((1 / 4 : ℝ) * (v - vp) 1) • φ.1 := by rw [← sub_smul]; congr 1; simp [PiLp.sub_apply]; ring
        rw [hf, hs]
        have h1 := hsq (((1 / 4 : ℝ) * (v - vp) 0) • θ.1) (((1 / 4 : ℝ) * (v - vp) 1) • φ.1)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
          abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1
        linarith [Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - vp) 0,
                  Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v - vp) 1]
      linarith
  have hKsupp_UG : K_supp ⊆ UG := fun z hz => hrinj_sub (hKsupp_sub_Ub0 hz).1
  have hKsupp_inj : Set.InjOn G K_supp := hrinj.mono fun z hz => (hKsupp_sub_Ub0 hz).1
  have hKsupp_dom : K_supp ⊆ r2bTorusUnpackDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨_, hv⟩, rfl⟩
    have hv_le : ‖v‖ ≤ 2 := (mem_closedBall_zero_iff.mp hv).trans (by linarith)
    exact (r2bTorusUnpack_torusThickMap
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])).1
  -- Open helper `mkOpen a R` inside `r2bTorusUnpackDom`:
  have hOpen_mk : ∀ (a rad : ℝ), a ≤ α_s → rad ≤ 1 + 2 * ε →
      IsOpen {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
        ‖r2bTorusUnpackV z‖ < rad} := fun a rad _ _ => by
    have hth_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
      (euc4FstCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.1)).smul
        euc4FstCLM.continuous.continuousOn
    have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom :=
      contDiffOn_r2bTorusUnpackV.continuousOn
    have hth_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
    have h1 : IsOpen (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio a) :=
      (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph).isOpen_inter_preimage
        r2bTorusUnpackDom_isOpen isOpen_Iio
    have h2 : IsOpen (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) :=
      hv_c.norm.isOpen_inter_preimage r2bTorusUnpackDom_isOpen isOpen_Iio
    have heq : (r2bTorusUnpackDom ∩ (r2bThetaAbsAlphaClamped ∘ r2bTorusUnpackTheta) ⁻¹' Set.Iio a) ∩
        (r2bTorusUnpackDom ∩ (fun z => ‖r2bTorusUnpackV z‖) ⁻¹' Set.Iio rad) =
        {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < a ∧
          ‖r2bTorusUnpackV z‖ < rad} := by ext z; simp [and_left_comm, and_assoc]
    rw [← heq]; exact h1.inter h2
  have hunpack_mem : ∀ z ∈ r2bTorusUnpackDom,
      r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ≤ α_s →
      ‖r2bTorusUnpackV z‖ ≤ 1 + 2 * ε → z ∈ K_supp := fun z hz ha hv => by
    have hθn : r2bTorusUnpackTheta z ∈ BoundaryS1 := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
    have hφn : r2bTorusUnpackPhi z ∈ BoundaryS1 := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackPhi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.2)]
    exact ⟨((⟨_, hθn⟩, ⟨_, hφn⟩), r2bTorusUnpackV z), ⟨ha, mem_closedBall_zero_iff.mpr hv⟩,
      r2bTorusUnpack_reconstruct hz⟩
  have hβ_lt : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε →
      |α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| < 1 / 100 := fun v hv => by
    have hv1 : |(swarmParFlipV1 sgn v) 1| ≤ 5 / 4 := by
      rw [swarmParFlipV1_apply1]
      have h1 : |v 1| ≤ 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv).trans (by linarith)
      split_ifs <;> simpa
    have hsa : |stripAngle ((swarmParFlipV1 sgn v) 1)| ≤ 2 := by
      have h1 := abs_stripAngle_le ((swarmParFlipV1 sgn v) 1)
      have hsq2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [abs_nonneg ((swarmParFlipV1 sgn v) 1)]
    calc |α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)|
        ≤ |α_par| + |ρ * stripAngle ((swarmParFlipV1 sgn v) 1)| := abs_add_le _ _
      _ = α_par + ρ * |stripAngle ((swarmParFlipV1 sgn v) 1)| := by
          rw [abs_of_pos hα0, abs_mul, abs_of_pos hρ0]
      _ < 1 / 100 := by nlinarith
  -- Step 1A: Compactness gap `δ_v > 0` for `|v 0 - r2bVWall (v 1)|` on `{|α| ≤ α₀'} × S¹ × closedBall 0 (1 + 2ε)`:
  let K_1A_wall : Set Euc4 :=
    mkT '' ({p : (BoundaryS1 × BoundaryS1) × Euc 2 |
      r2bThetaAbsAlphaClamped p.1.1.1 ≤ α₀' ∧ ‖p.2‖ ≤ 1 + 2 * ε ∧ p.2 0 = r2bVWall (p.2 1)})
  have hK1A_sub_bB : G '' K_1A_wall ⊆ v6StepDKbB Qv := by
    rintro _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv, hvw⟩, rfl⟩, rfl⟩
    have hθs : r2bThetaAbsAlphaClamped θ.1 ≤ α_s := by linarith
    dsimp only [G, mkT]; rw [(hExt_eq θ φ v (hQ_gt θ φ hθs) (by linarith)).2]
    have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
    change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv
    rw [r2b_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    refine ⟨swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1), ?_,
      by rw [heq, r2b_pinch_rotAnti (by linarith)], hvw⟩
    have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
    have hs_le : |swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1)| ≤ 1 / 9 := by
      rw [abs_le]; constructor
      · have := hsm (abs_le.mp habs).1; rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
      · exact (hsm (abs_le.mp habs).2).trans_eq hval0'
    have hs2 : (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1)) ^ 2 ≤ (1 / 9 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ (r2bThetaRawAlpha θ.1))]
    have hβ2 : (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 < (1 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hβ_lt v hv, abs_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]
    linarith
  have hex_δv : ∃ δ_v : ℝ, 0 < δ_v ∧
      ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
        r2bThetaAbsAlphaClamped θ.1 ≤ α₀' → ‖v‖ ≤ 1 + 2 * ε →
        f p = G (torusThickMap θ.1 φ.1 v) → δ_v ≤ |v 0 - r2bVWall (v 1)| := by
    let P_hit : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
      {q | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀' ∧ ‖q.2‖ ≤ 1 + 2 * ε ∧ G (mkT q) ∈ f '' parabLens2D}
    have hf_cpt_cl : IsClosed (f '' parabLens2D) :=
      (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
    have hP_sub : P_hit ⊆ {q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ Metric.closedBall 0 (1 + 2 * ε) :=
      fun q hq => ⟨hq.1.trans (by linarith), mem_closedBall_zero_iff.mpr hq.2.1⟩
    have hP_cpt : IsCompact P_hit := by
      have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      let B : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
        {q : BoundaryS1 × BoundaryS1 | r2bThetaAbsAlphaClamped q.1.1 ≤ α_s} ×ˢ Metric.closedBall 0 (1 + 2 * ε)
      have hB_cpt : IsCompact B := (hBand_cpt α_s).prod (isCompact_closedBall 0 (1 + 2 * ε))
      have hGm_c : ContinuousOn (G ∘ mkT) B :=
        (((S1.t k).htor_cd j).continuousOn.mono hKsupp_UG).comp hmkT_c.continuousOn
          fun q hq => ⟨q, hq, rfl⟩
      have h1_cl : IsClosed {q : (BoundaryS1 × BoundaryS1) × Euc 2 | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀'} :=
        isClosed_le ((continuousOn_iff_continuous_domRestrict.mp continuousOn_r2bThetaAbsAlphaClamped).comp
          (continuous_fst.comp continuous_fst)) continuous_const
      have h2_cl : IsClosed {q : (BoundaryS1 × BoundaryS1) × Euc 2 | ‖q.2‖ ≤ 1 + 2 * ε} :=
        isClosed_le continuous_snd.norm continuous_const
      have hP_eq : P_hit = (B ∩ (G ∘ mkT) ⁻¹' (f '' parabLens2D)) ∩
          ({q | r2bThetaAbsAlphaClamped q.1.1.1 ≤ α₀'} ∩ {q | ‖q.2‖ ≤ 1 + 2 * ε}) := by
        ext q; constructor
        · intro h; exact ⟨⟨hP_sub h, h.2.2⟩, h.1, h.2.1⟩
        · rintro ⟨⟨_, h3⟩, h1, h2⟩; exact ⟨h1, h2, h3⟩
      rw [hP_eq]
      exact (hB_cpt.inter_right (h1_cl.inter h2_cl)).of_isClosed_subset
        ((hGm_c.preimage_isClosed_of_isClosed hB_cpt.isClosed hf_cpt_cl).inter (h1_cl.inter h2_cl))
        fun q hq => ⟨hq.1.1, hq.2⟩
    by_cases hne : P_hit.Nonempty
    · have hgap_c : Continuous (fun q : (BoundaryS1 × BoundaryS1) × Euc 2 => |q.2 0 - r2bVWall (q.2 1)|) :=
        (((continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).sub
          (continuous_r2bVWall.comp ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))).abs
      obtain ⟨q₀, hq₀P, hq₀_min⟩ := hP_cpt.exists_isMinOn hne hgap_c.continuousOn
      have hpos : 0 < |q₀.2 0 - r2bVWall (q₀.2 1)| := by
        rw [abs_pos, sub_ne_zero]; intro heq
        exact Set.disjoint_left.mp hf_avoid hq₀P.2.2
          (Or.inr (hK1A_sub_bB ⟨mkT q₀, ⟨q₀, ⟨hq₀P.1, hq₀P.2.1, heq⟩, rfl⟩, rfl⟩))
      exact ⟨|q₀.2 0 - r2bVWall (q₀.2 1)|, hpos, fun p hp θ φ v hθ hv hfp => by
        have hmem : ((θ, φ), v) ∈ P_hit := ⟨hθ, hv, p, hp, hfp⟩
        exact hq₀_min hmem⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun p hp θ φ v hθ hv hfp => by
        have : ((θ, φ), v) ∈ P_hit := ⟨hθ, hv, p, hp, hfp⟩
        rw [hne] at this; exact False.elim this⟩
  obtain ⟨δ_v, hδv0, hδv_gap⟩ := hex_δv
  -- Construct Step 1A self-map `Ψ₁`:
  let lam1 : Euc4 → ℝ := fun z =>
    Real.smoothTransition ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀)) *
    Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2))
  let Ψ₁ : Euc4 → Euc4 := fun z =>
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z)
      (r2bVWallPush ε δ_v (lam1 z) (r2bTorusUnpackV z))
  let V₁ : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α₁ ∧
      ‖r2bTorusUnpackV z‖ < 1 + (7 / 4 : ℝ) * ε}
  have hΨ₁_c : ContinuousOn Ψ₁ K_supp := by
    have hth_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
      (euc4FstCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.1)).smul
        euc4FstCLM.continuous.continuousOn
    have hph_c : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
      (euc4SndCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.2)).smul
        euc4SndCLM.continuous.continuousOn
    have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
    have hth_sph : ∀ z ∈ r2bTorusUnpackDom, r2bTorusUnpackTheta z ∈ Metric.sphere (0 : Euc 2) 1 := fun z hz => by
      rw [mem_sphere_zero_iff_norm]; dsimp only [r2bTorusUnpackTheta]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz.1)]
    have hl1_c : ContinuousOn lam1 r2bTorusUnpackDom :=
      (Real.smoothTransition.continuous.comp_continuousOn
        ((continuousOn_const.sub (continuousOn_r2bThetaAbsAlphaClamped.comp hth_c hth_sph)).div_const _)).mul
      (Real.smoothTransition.continuous.comp_continuousOn
        ((continuousOn_const.sub hv_c.norm).div_const _))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      ((hth_c.prodMk hph_c).prodMk ((continuous_r2bVWallPush hε0 hδv0).comp_continuousOn
        (hl1_c.prodMk hv_c)))).mono hKsupp_dom
  have hlam1_01 : ∀ z, 0 ≤ lam1 z ∧ lam1 z ≤ 1 := fun z =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
      have ha0 := Real.smoothTransition.nonneg ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀))
      have ha1 := Real.smoothTransition.le_one ((α₀' - r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z)) / (α₀' - α₀))
      have hb0 := Real.smoothTransition.nonneg ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2))
      have hb1 := Real.smoothTransition.le_one ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2))
      dsimp only [lam1]; nlinarith⟩
  have hΨ₁_maps : ∀ z ∈ K_supp, Ψ₁ z ∈ K_supp := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
    have hp := (r2bVWallPush_props hε0 hδv0 (hlam1_01 (torusThickMap θ.1 φ.1 v)).1
      (hlam1_01 (torusThickMap θ.1 φ.1 v)).2 v).1
    exact ⟨((θ, φ), r2bVWallPush ε δ_v (lam1 (torusThickMap θ.1 φ.1 v)) v),
      ⟨hθ, mem_closedBall_zero_iff.mpr (hp.trans (max_le hv_le (by linarith)))⟩,
      by dsimp only [Ψ₁]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₁_id : ∀ z ∈ K_supp, z ∉ V₁ → Ψ₁ z = z := by
    intro z hz hnot
    have hzd := hKsupp_dom hz
    have hlam0 : lam1 z = 0 := by
      have hor : α₁ ≤ r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) ∨
          1 + (7 / 4 : ℝ) * ε ≤ ‖r2bTorusUnpackV z‖ := by
        by_contra h; push Not at h; exact hnot ⟨hzd, h.1, h.2⟩
      dsimp only [lam1]
      rcases hor with ha | hv
      · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
      · have hz2 : Real.smoothTransition ((1 + (3 / 2 : ℝ) * ε - ‖r2bTorusUnpackV z‖) / (ε / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        rw [hz2, mul_zero]
    dsimp only [Ψ₁]; rw [hlam0, r2bVWallPush_zero, r2bTorusUnpack_reconstruct hzd]
  obtain ⟨f_a, hfa_cont, hfa_on, hfa_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKsupp_cpt hKsupp_UG
      (hOpen_mk α₁ (1 + (7 / 4) * ε) (by linarith) (by linarith))
      (fun z hz => hunpack_mem z hz.1 (by linarith [hz.2.1]) (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKsupp_inj hΨ₁_c hΨ₁_maps hΨ₁_id hf_cont
  -- Verify `f_a` invariants:
  have hfa_bdry : ∀ p ∈ parabLensBdry2D, f_a p = f p := fun p hp =>
    hfa_out p fun ⟨z, hzV, hzeq⟩ =>
      (hKsupp_sub_Ub0 (hunpack_mem z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]))).2.2
        (Or.inr ⟨p, hp, hzeq.symm⟩)
  have hfa_avoid : Disjoint (f_a '' parabLens2D) (K_avoid ∪ v6StepDKbB Qv) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfp : f p ∈ G '' K_supp
    · rcases hfp with ⟨z, hz, hzeq⟩
      rw [hfa_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · exact (hKsupp_sub_Ub0 (hΨ₁_maps z hz)).2.2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
        by_cases hθ0' : r2bThetaAbsAlphaClamped θ.1 ≤ α₀'
        · have hvne : v 0 ≠ r2bVWall (v 1) := by
            have := hδv_gap p hp θ φ v hθ0' hv_le hzeq.symm
            intro heq; rw [heq, sub_self, abs_zero] at this; linarith
          set v' := r2bVWallPush ε δ_v (lam1 (torusThickMap θ.1 φ.1 v)) v
          have hv'ne : v' 0 ≠ r2bVWall (v' 1) :=
            (r2bVWallPush_props hε0 hδv0 (hlam1_01 _).1 (hlam1_01 _).2 v).2.2.1 hvne
          have hv'le : ‖v'‖ ≤ 1 + 2 * ε :=
            ((r2bVWallPush_props hε0 hδv0 (hlam1_01 _).1 (hlam1_01 _).2 v).1).trans (max_le hv_le (by linarith))
          have hΨeq : Ψ₁ (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v' := by
            dsimp only [Ψ₁, v']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
          rw [hΨeq] at hKb
          rw [(hExt_eq θ φ v' (hQ_gt θ φ hθ) (by linarith)).2] at hKb
          have hv'54 : ∀ i : Fin 2, |v' i| < 5 / 4 := fun i =>
            ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' i).trans hv'le).trans_lt (by linarith)
          change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv at hKb
          obtain ⟨_, _, _, hvw'⟩ := (r2b_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
            θ φ (hv'54 0) (hv'54 1)).mp hKb
          exact hv'ne hvw'
        · push Not at hθ0'
          have hl0 : lam1 (torusThickMap θ.1 φ.1 v) = 0 := by
            dsimp only [lam1]; rw [hu.2.2.1, Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]
          have hΨeq : Ψ₁ (torusThickMap θ.1 φ.1 v) = torusThickMap θ.1 φ.1 v := by
            dsimp only [Ψ₁]; rw [hl0, r2bVWallPush_zero, r2bTorusUnpack_reconstruct hu.1]
          rw [hΨeq] at hKb
          change G (mkT ((θ, φ), v)) ∈ v6StepDKbB Qv at hKb
          rw [hzeq] at hKb
          exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ (Or.inr hKb)
    · rw [hfa_out p (fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_mem z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩)] at hmem
      exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ hmem
  have hfa_clear_α₀ : ∀ p ∈ parabLens2D, ∀ θ φ : BoundaryS1, ∀ v : Euc 2,
      r2bThetaAbsAlphaClamped θ.1 ≤ α₀ → ‖v‖ < 1 + ε → f_a p ≠ G (torusThickMap θ.1 φ.1 v) := by
    intro p hp θ φ v hθ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_supp :=
      ⟨((θ, φ), v), ⟨hθ.trans (by linarith), mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfp : f p ∈ G '' K_supp
    · rcases hfp with ⟨z₀, hz₀, hz₀eq⟩
      rw [hfa_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKsupp_inj (hΨ₁_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hθ₀, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
      set v' := r2bVWallPush ε δ_v (lam1 (torusThickMap θ₀.1 φ₀.1 v₀)) v₀
      have hv'_le : ‖v'‖ ≤ 1 + 2 * ε :=
        ((r2bVWallPush_props hε0 hδv0 (hlam1_01 _).1 (hlam1_01 _).2 v₀).1).trans (max_le hv₀_le (by linarith))
      have hΨeq : Ψ₁ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ₀.1 φ₀.1 v' := by
        dsimp only [Ψ₁, v']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have huv' := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 0).trans hv'_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v' 1).trans hv'_le; linarith [(abs_le.mp this).1])
      have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv.le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv.le; linarith [(abs_le.mp this).1])
      have hθeq : θ₀.1 = θ.1 := by rw [← huv'.2.2.1, hze, huv.2.2.1]
      have hveq : v' = v := by dsimp only [v']; rw [← huv'.2.1, hze, huv.2.1]
      by_cases hv₀R : 1 + ε ≤ ‖v₀‖
      · have hge := (r2bVWallPush_props hε0 hδv0
          (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1
          (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.1 hv₀R
        change 1 + ε ≤ ‖v'‖ at hge; rw [hveq] at hge; linarith
      · push Not at hv₀R
        have hl1 : lam1 (torusThickMap θ₀.1 φ₀.1 v₀) = 1 := by
          dsimp only [lam1]; rw [hu₀.2.2.1, hu₀.2.1, hθeq]
          rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith),
              Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith), mul_one]
        have hgap := hδv_gap p hp θ₀ φ₀ v₀ (by rw [hθeq]; linarith) hv₀_le hz₀eq.symm
        have heq_n := (r2bVWallPush_props hε0 hδv0
          (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).1
          (hlam1_01 (torusThickMap θ₀.1 φ₀.1 v₀)).2 v₀).2.2.2 hl1 hv₀R.le hgap
        change ‖v'‖ = 1 + ε at heq_n; rw [hveq] at heq_n; linarith
    · rw [hfa_out p (fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_mem z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩)] at hEq
      exact hfp ⟨_, hzt, hEq.symm⟩
  -- Step 1B: `α`-push clearing `{r2bThetaAbsAlphaClamped θ < α_s} × S¹ × closedBall 0 (1 + ε/2)` keeping `v` fixed!
  let pushAlpha : ℝ → ℝ → ℝ := fun r α =>
    let cv := Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε - r) / (ε / 8))
    let ca := Real.smoothTransition (|α| / α₀)
    if 0 ≤ α then α + cv * ca * max 0 (α_s - α) else α - cv * ca * max 0 (α_s + α)
  have hpushAlpha_c : Continuous (fun p : ℝ × ℝ => pushAlpha p.1 p.2) := by
    let cv : ℝ × ℝ → ℝ := fun p => Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε - p.1) / (ε / 8))
    let ca : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (|p.2| / α₀)
    have hcv_c : Continuous cv :=
      Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_fst).div_const _)
    have hca_c : Continuous ca :=
      Real.smoothTransition.continuous.comp (continuous_snd.abs.div_const _)
    let A₁ : Set (ℝ × ℝ) := {p | 0 ≤ p.2}
    let A₂ : Set (ℝ × ℝ) := {p | p.2 ≤ 0}
    have hcov : A₁ ∪ A₂ = Set.univ := by
      ext p; simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_const continuous_snd) (isClosed_le continuous_snd continuous_const)
    · exact (continuous_snd.add ((hcv_c.mul hca_c).mul (continuous_const.max (continuous_const.sub continuous_snd)))).continuousOn.congr
        fun p hp => by dsimp only [pushAlpha]; rw [ite_eq_left (show 0 ≤ p.2 from hp)]; rfl
    · exact (continuous_snd.sub ((hcv_c.mul hca_c).mul (continuous_const.max (continuous_const.add continuous_snd)))).continuousOn.congr
        fun p hp => by
          dsimp only [pushAlpha]
          by_cases h0 : 0 ≤ p.2
          · rw [ite_eq_left h0]
            have hp0 : p.2 = 0 := le_antisymm hp h0
            simp [hp0, ca]
          · rw [ite_eq_right h0]; rfl
  let Ψ₂ : Euc4 → Euc4 := fun z =>
    let α' := pushAlpha ‖r2bTorusUnpackV z‖ (r2bThetaRawAlpha (r2bTorusUnpackTheta z))
    torusThickMap (swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0))
      (r2bTorusUnpackPhi z) (r2bTorusUnpackV z)
  let V₂ : Set Euc4 :=
    {z ∈ r2bTorusUnpackDom | r2bThetaAbsAlphaClamped (r2bTorusUnpackTheta z) < α_s ∧
      ‖r2bTorusUnpackV z‖ < 1 + (3 / 4 : ℝ) * ε}
  have hΨ₂_c : ContinuousOn Ψ₂ K_supp := by
    have hth_c : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
      (euc4FstCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.1)).smul
        euc4FstCLM.continuous.continuousOn
    have hph_c : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
      (euc4SndCLM.continuous.norm.continuousOn.inv₀ (by exact fun z hz => norm_ne_zero_iff.mpr hz.2)).smul
        euc4SndCLM.continuous.continuousOn
    have hv_c : ContinuousOn r2bTorusUnpackV r2bTorusUnpackDom := contDiffOn_r2bTorusUnpackV.continuousOn
    have hraw_c : Continuous r2bThetaRawAlpha :=
      Real.continuous_arcsin.comp ((continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _ |>.comp
        swarmPuncDiskDiffeo2D.contDiff_toFun.continuous)).neg)
    have hrot_c : Continuous (fun a : ℝ => rotAngle2D a torusAntiE0) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i
        · simp only [torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
          exact Real.continuous_cos.neg
        · simp only [torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, add_zero]
          exact Real.continuous_sin.neg)
    have hpa_c : ContinuousOn (fun z => pushAlpha ‖r2bTorusUnpackV z‖ (r2bThetaRawAlpha (r2bTorusUnpackTheta z)))
        r2bTorusUnpackDom :=
      hpushAlpha_c.comp_continuousOn (hv_c.norm.prodMk (hraw_c.comp_continuousOn hth_c))
    exact (s32c_torusThickMap_continuous.comp_continuousOn
      (((swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp hrot_c).comp_continuousOn hpa_c |>.prodMk hph_c).prodMk hv_c)).mono
      hKsupp_dom
  have hpa_bounds : ∀ r α : ℝ, |α| ≤ α_s →
      |α| ≤ |pushAlpha r α| ∧ |pushAlpha r α| ≤ α_s ∧
      ((|α| = α_s ∨ 1 + (5 / 8 : ℝ) * ε ≤ r) → pushAlpha r α = α) ∧
      (r ≤ 1 + ε / 2 → α₀ ≤ |α| → |pushAlpha r α| = α_s) := by
    intro r α hα_le
    set cv := Real.smoothTransition ((1 + (5 / 8 : ℝ) * ε - r) / (ε / 8))
    set ca := Real.smoothTransition (|α| / α₀)
    have hcv0 : 0 ≤ cv := Real.smoothTransition.nonneg _
    have hcv1 : cv ≤ 1 := Real.smoothTransition.le_one _
    have hca0 : 0 ≤ ca := Real.smoothTransition.nonneg _
    have hca1 : ca ≤ 1 := Real.smoothTransition.le_one _
    have hc01 : 0 ≤ cv * ca ∧ cv * ca ≤ 1 := ⟨mul_nonneg hcv0 hca0, by nlinarith⟩
    have hα_b := abs_le.mp hα_le
    by_cases hnn : 0 ≤ α
    · have hdef : pushAlpha r α = α + cv * ca * (α_s - α) := by
        dsimp only [pushAlpha]; rw [ite_eq_left hnn, max_eq_right (by linarith)]
      rw [hdef, abs_of_nonneg hnn, abs_of_nonneg (by nlinarith)]
      refine ⟨by nlinarith, by nlinarith, fun hor => ?_, fun hr ha => ?_⟩
      · rcases hor with heq | hr
        · rw [heq]; ring
        · have : cv = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          rw [this, zero_mul, zero_mul, add_zero]
      · have h1 : cv = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
        have h2 : ca = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα₀0, abs_of_nonneg hnn]; linarith)
        rw [h1, h2]; ring
    · push Not at hnn
      have hdef : pushAlpha r α = α - cv * ca * (α_s + α) := by
        dsimp only [pushAlpha]; rw [ite_eq_right (not_le.mpr hnn), max_eq_right (by linarith)]
      rw [hdef, abs_of_neg hnn, abs_of_neg (by nlinarith)]
      refine ⟨by nlinarith, by nlinarith, fun hor => ?_, fun hr ha => ?_⟩
      · rcases hor with heq | hr
        · rw [show α_s + α = 0 by linarith, mul_zero, sub_zero]
        · have : cv = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          rw [this, zero_mul, zero_mul, sub_zero]
      · have h1 : cv = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
        have h2 : ca = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hα₀0, abs_of_neg hnn]; linarith)
        rw [h1, h2]; ring
  have hsymm_norm : ∀ u : Euc 2, ‖u‖ = 1 → ‖swarmPuncDiskDiffeo2D.toEquiv.symm u‖ = 1 := fun u hu => by
    have := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u)
    rw [Equiv.apply_symm_apply] at this; linarith
  have hΨ₂_maps : ∀ z ∈ K_supp, Ψ₂ z ∈ K_supp := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
    obtain ⟨_, habs, _⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    set α' := pushAlpha ‖v‖ (r2bThetaRawAlpha θ.1)
    have hα'_le : |α'| ≤ α_s := (hpa_bounds ‖v‖ _ habs).2.1
    let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
      rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    have hθ'eq : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D α' torusAntiE0 :=
      Equiv.apply_symm_apply _ _
    have hθ'a := (r2b_absAlpha_of_rotAnti (by linarith) hθ'eq).2
    exact ⟨((θ', φ), v), ⟨show r2bThetaAbsAlphaClamped θ'.1 ≤ α_s by rw [hθ'a]; exact hα'_le, hv⟩,
      by dsimp only [Ψ₂, θ', α']; rw [hu.2.1, hu.2.2.1, hu.2.2.2]⟩
  have hΨ₂_id : ∀ z ∈ K_supp, z ∉ V₂ → Ψ₂ z = z := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩ hnot
    have hv_le := mem_closedBall_zero_iff.mp hv
    have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
      (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
    obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
    have hor : |r2bThetaRawAlpha θ.1| = α_s ∨ 1 + (5 / 8 : ℝ) * ε ≤ ‖v‖ := by
      have hc : α_s ≤ r2bThetaAbsAlphaClamped θ.1 ∨ 1 + (3 / 4 : ℝ) * ε ≤ ‖v‖ := by
        by_contra h; push Not at h; exact hnot ⟨hu.1, by rw [hu.2.2.1]; exact h.1, by rw [hu.2.1]; exact h.2⟩
      rcases hc with ha | hr
      · left; have := (r2b_absAlpha_of_rotAnti (by linarith) heq).2; linarith
      · right; linarith
    have hpa := (hpa_bounds ‖v‖ _ habs).2.2.1 hor
    dsimp only [Ψ₂]; rw [hu.2.1, hu.2.2.1, hu.2.2.2, hpa, ← heq, Equiv.symm_apply_apply]
  obtain ⟨f_b, hfb_cont, hfb_on, hfb_out⟩ :=
    r2b_push_in_immersion_chart ((S1.t k).htor_open j) hKsupp_cpt hKsupp_UG
      (hOpen_mk α_s (1 + (3 / 4) * ε) le_rfl (by linarith))
      (fun z hz => hunpack_mem z hz.1 hz.2.1.le (by linarith [hz.2.2]))
      ((S1.t k).htor_cd j) ((S1.t k).htor_bij j) hKsupp_inj hΨ₂_c hΨ₂_maps hΨ₂_id hfa_cont
  -- Assemble all conclusions with `ε_w := ε / 2`:
  refine ⟨α₁, α_s, ε / 2, by linarith, hα₁lt, hαs_lt, half_pos hε0, by linarith, ?_,
    f_b, hfb_cont, ?_, ?_, ?_, ?_, ?_⟩
  · -- Outside `{r2bThetaAbsAlphaClamped θ < α₁}`, the `(1 + ε/2)`-collar is `v6StepDKbB Qv`-free:
    intro θ hθ φ v hq hv
    by_cases hQ : ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (7 / 16 : ℝ) ^ 2
    · obtain ⟨hdom, hnot⟩ := hin (θ, φ) v hq hQ (by linarith)
      exact ⟨hdom, fun hb => hnot (r2b_v6StepDKbB_subset_v0AllCapBdy Qv hb)⟩
    · push Not at hQ
      obtain ⟨hdom, heq⟩ := hExt_eq θ φ v hQ (by linarith)
      refine ⟨hdom, fun hb => ?_⟩
      rw [heq] at hb
      have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv).trans_lt (by linarith)
      change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv at hb
      obtain ⟨s, hsb, hθs, _⟩ := (r2b_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
        θ φ (hv54 0) (hv54 1)).mp hb
      have hs : |s| ≤ 1 / 8 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
      exact r2b_theta_not_wall_of_absAlpha_ge hρ0 hρ1 (by linarith) (by linarith) (by linarith) hθ hs hθs
  · -- Boundary fixed:
    intro p hp
    rw [hfb_out p fun ⟨z, hzV, hzeq⟩ => by
      rw [hfa_bdry p hp] at hzeq
      exact (hKsupp_sub_Ub0 (hunpack_mem z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]))).2.2
        (Or.inr ⟨p, hp, hzeq.symm⟩), hfa_bdry p hp]
  · -- Disjoint from `K_avoid ∪ v6StepDKbB Qv`:
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hmem
    by_cases hfa : f_a p ∈ G '' K_supp
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hfb_on p z hz hzeq.symm] at hmem
      rcases hmem with hKa | hKb
      · exact (hKsupp_sub_Ub0 (hΨ₂_maps z hz)).2.2 (Or.inl hKa)
      · rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hθ, hv⟩, rfl⟩
        have hv_le := mem_closedBall_zero_iff.mp hv
        have hu := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ)
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv_le; linarith [(abs_le.mp this).1])
          (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv_le; linarith [(abs_le.mp this).1])
        obtain ⟨_, habs, heq⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ
        set α := r2bThetaRawAlpha θ.1
        set α' := pushAlpha ‖v‖ α
        have hpa := hpa_bounds ‖v‖ α habs
        let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
          rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        have hθ'eq : swarmPuncDiskDiffeo2D.toEquiv θ'.1 = rotAngle2D α' torusAntiE0 :=
          Equiv.apply_symm_apply _ _
        have hθ'a : r2bThetaAbsAlphaClamped θ'.1 ≤ α_s := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) hθ'eq).2]; exact hpa.2.1
        have hΨeq : Ψ₂ (torusThickMap θ.1 φ.1 v) = torusThickMap θ'.1 φ.1 v := by
          dsimp only [Ψ₂, θ', α', α]; rw [hu.2.1, hu.2.2.1, hu.2.2.2]
        rw [hΨeq, (hExt_eq θ' φ v (hQ_gt θ' φ hθ'a) (by linarith)).2] at hKb
        have hv54 : ∀ i : Fin 2, |v i| < 5 / 4 := fun i =>
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans hv_le).trans_lt (by linarith)
        change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv at hKb
        obtain ⟨s', hs'b, hθ's, hvw⟩ := (r2b_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8
          θ' φ (hv54 0) (hv54 1)).mp hKb
        rw [hθ'eq, r2b_pinch_rotAnti (by linarith)] at hθ's
        have hpi := Real.pi_gt_three
        have hsm := (swarmNarrowPinchAngle_strictMono hρ0 hρ1).monotone
        have hs'abs : |s'| ≤ 1 / 8 := abs_le_of_sq_le_sq
          (by nlinarith [sq_nonneg (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1))]) (by norm_num)
        have hsn_b : |swarmNarrowPinchAngle ρ α'| ≤ 1 / 4 := by
          rw [abs_le]; constructor
          · have := hsm (show (-1 : ℝ) ≤ α' by linarith [(abs_le.mp hpa.2.1).1])
            have := hsm (show (-α_s) ≤ α' by linarith [(abs_le.mp hpa.2.1).1])
            rw [r2b_swarmNarrowPinchAngle_neg] at this; linarith
          · exact (hsm (abs_le.mp hpa.2.1).2).trans (by linarith)
        have hs'_eq : swarmNarrowPinchAngle ρ α' = s' := by
          have ha : ∀ x : ℝ, rotAngle2D x torusAntiE0 = rotAngle2D (Real.pi + x) torusBaseE0 := fun x => by
            ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
          have hEq' : rotAngle2D (Real.pi + swarmNarrowPinchAngle ρ α') torusBaseE0 =
              rotAngle2D (Real.pi + s') torusBaseE0 := by rw [← ha, ← ha]; exact hθ's
          have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
            (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp hsn_b).1, (abs_le.mp hsn_b).2,
              (abs_le.mp hs'abs).1, (abs_le.mp hs'abs).2]) hEq'
          linarith
        have hsn_le : |swarmNarrowPinchAngle ρ α| ≤ |swarmNarrowPinchAngle ρ α'| := by
          have hab : ∀ x : ℝ, |swarmNarrowPinchAngle ρ x| = swarmNarrowPinchAngle ρ |x| := fun x => by
            rcases le_total 0 x with h | h
            · have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
              rw [abs_of_nonneg h, abs_of_nonneg (by linarith [hsm h])]
            · have h0 : swarmNarrowPinchAngle ρ 0 = 0 := by rw [swarmNarrowPinchAngle_eq_mul (by norm_num)]; ring
              rw [abs_of_nonpos h, r2b_swarmNarrowPinchAngle_neg, abs_of_nonpos (by linarith [hsm h])]
          rw [hab, hab]; exact hsm hpa.1
        have hsb : (swarmNarrowPinchAngle ρ α) ^ 2 +
            (α_par + ρ * stripAngle ((swarmParFlipV1 sgn v) 1)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          have hsq : (swarmNarrowPinchAngle ρ α) ^ 2 ≤ s' ^ 2 := by
            rw [← hs'_eq, ← sq_abs, ← sq_abs (swarmNarrowPinchAngle ρ α')]
            nlinarith [abs_nonneg (swarmNarrowPinchAngle ρ α)]
          linarith
        refine Set.disjoint_left.mp hfa_avoid ⟨p, hp, rfl⟩ (Or.inr ?_)
        rw [← hzeq]
        change (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v) ∈ v6StepDKbB Qv
        rw [(hExt_eq θ φ v (hQ_gt θ φ hθ) (by linarith)).2]
        change (Qv.Q.cornerChart m).chart.scaledEmbed _ ∈ v6StepDKbB Qv
        rw [r2b_parTorus_mem_v6KbB_iff Qv hLift hCorner_pw m sgn hα0 hα200 hρ0 hρ8 θ φ (hv54 0) (hv54 1)]
        exact ⟨swarmNarrowPinchAngle ρ α, hsb, by rw [heq, r2b_pinch_rotAnti (by linarith)], hvw⟩
    · rw [hfb_out p (fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_mem z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩)] at hmem
      exact Set.disjoint_left.mp hfa_avoid ⟨p, hp, rfl⟩ hmem
  · -- Contained in `U_shell`:
    rintro _ ⟨p, hp, rfl⟩
    by_cases hfa : f_a p ∈ G '' K_supp
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hfb_on p z hz hzeq.symm]; exact (hKsupp_sub_Ub0 (hΨ₂_maps z hz)).2.1
    · rw [hfb_out p (fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_mem z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩)]
      by_cases hfp : f p ∈ G '' K_supp
      · rcases hfp with ⟨z, hz, hzeq⟩; rw [hfa_on p z hz hzeq.symm]; exact (hKsupp_sub_Ub0 (hΨ₁_maps z hz)).2.1
      · rw [hfa_out p (fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_mem z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩)]
        exact hf_shell ⟨p, hp, rfl⟩
  · -- Cleared `{r2bThetaAbsAlphaClamped θ < α_s} × S¹ × closedBall 0 (1 + ε/2)`:
    intro p hp θ φ v hθ hv hEq
    have hzt : torusThickMap θ.1 φ.1 v ∈ K_supp :=
      ⟨((θ, φ), v), ⟨hθ.le, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    by_cases hfa : f_a p ∈ G '' K_supp
    · rcases hfa with ⟨z₀, hz₀, hz₀eq⟩
      rw [hfb_on p z₀ hz₀ hz₀eq.symm] at hEq
      have hze := hKsupp_inj (hΨ₂_maps z₀ hz₀) hzt hEq
      rcases hz₀ with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hθ₀, hv₀⟩, rfl⟩
      have hv₀_le := mem_closedBall_zero_iff.mp hv₀
      have hu₀ := r2bTorusUnpack_torusThickMap (θ := θ₀) (φ := φ₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
      obtain ⟨_, habs₀, heq₀⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (by linarith) hθ₀
      set α' := pushAlpha ‖v₀‖ (r2bThetaRawAlpha θ₀.1)
      let θ' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D α' torusAntiE0), by
        rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hΨeq : Ψ₂ (torusThickMap θ₀.1 φ₀.1 v₀) = torusThickMap θ'.1 φ₀.1 v₀ := by
        dsimp only [Ψ₂, θ', α']; rw [hu₀.2.1, hu₀.2.2.1, hu₀.2.2.2]
      rw [hΨeq] at hze
      have hu' := r2bTorusUnpack_torusThickMap (θ := θ') (φ := φ₀) (v := v₀)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 0).trans hv₀_le; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₀ 1).trans hv₀_le; linarith [(abs_le.mp this).1])
      have huv := r2bTorusUnpack_torusThickMap (θ := θ) (φ := φ) (v := v)
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv; linarith [(abs_le.mp this).1])
        (by have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv; linarith [(abs_le.mp this).1])
      have hveq : v₀ = v := by rw [← hu'.2.1, hze, huv.2.1]
      have hθeq : θ'.1 = θ.1 := by rw [← hu'.2.2.1, hze, huv.2.2.1]
      have hα₀_le : α₀ ≤ |r2bThetaRawAlpha θ₀.1| := by
        by_contra hlt; push Not at hlt
        have hcl : r2bThetaAbsAlphaClamped θ₀.1 ≤ α₀ := by
          rw [(r2b_absAlpha_of_rotAnti (by linarith) heq₀).2]; exact hlt.le
        exact hfa_clear_α₀ p hp θ₀ φ₀ v₀ hcl (by rw [hveq]; linarith) hz₀eq.symm
      have hα'_eq : |α'| = α_s := (hpa_bounds ‖v₀‖ _ habs₀).2.2.2 (by rw [hveq]; exact hv) hα₀_le
      have hθ'c := (r2b_absAlpha_of_rotAnti (θ := θ') (by linarith) (Equiv.apply_symm_apply _ _)).2
      rw [hθeq, hα'_eq] at hθ'c; linarith
    · rw [hfb_out p (fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_mem z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩)] at hEq
      exact hfa ⟨_, hzt, hEq.symm⟩
  · -- Image containment:
    have h4eq : 1 + 4 * (ε / 2) = 1 + 2 * ε := by ring
    rw [h4eq]
    rintro _ ⟨p, hp, rfl⟩
    by_cases hfa : f_a p ∈ G '' K_supp
    · rcases hfa with ⟨z, hz, hzeq⟩
      rw [hfb_on p z hz hzeq.symm]; exact Or.inr ⟨_, hΨ₂_maps z hz, rfl⟩
    · rw [hfb_out p (fun ⟨z, hzV, hzeq⟩ => hfa ⟨z, hunpack_mem z hzV.1 hzV.2.1.le (by linarith [hzV.2.2]), hzeq⟩)]
      by_cases hfp : f p ∈ G '' K_supp
      · rcases hfp with ⟨z, hz, hzeq⟩
        rw [hfa_on p z hz hzeq.symm]; exact Or.inr ⟨_, hΨ₁_maps z hz, rfl⟩
      · rw [hfa_out p (fun ⟨z, hzV, hzeq⟩ => hfp ⟨z, hunpack_mem z hzV.1 (by linarith [hzV.2.1]) (by linarith [hzV.2.2]), hzeq⟩)]
        exact Or.inl ⟨p, hp, rfl⟩

/-- **Punctured-Cylinder Path Connectivity (`r2b_parTorus_punctured_cyl_path_to_seam`)**:
Any `(θ₀, φ₀) ∈ torusPunctured2D` outside the wall band (`α₁ ≤ r2bThetaAbsAlphaClamped θ₀`)
connects by a continuous path in `{q ∈ torusPunctured2D | α₁ ≤ r2bThetaAbsAlphaClamped q.1}`
directly to `r2bOrthoPathB 1 ∈ torusPuncturedBdry`! -/
theorem r2b_parTorus_punctured_cyl_path_to_seam
    {α₁ : ℝ} (hα₁0 : 0 < α₁) (hα₁_lt : α₁ < 1 / 4)
    (he₀_clear : α₁ ≤ r2bThetaAbsAlphaClamped torusBaseE0)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    (hθ₀_clear : α₁ ≤ r2bThetaAbsAlphaClamped θ₀.1) :
    ∃ γ : C(unitInterval, BoundaryS1 × BoundaryS1),
      γ 0 = (θ₀, φ₀) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      (∀ s : unitInterval, γ s ∈ torusPunctured2D ∧ α₁ ≤ r2bThetaAbsAlphaClamped (γ s).1.1) := by
  have hpi := Real.pi_gt_three
  -- Helper: represent any `u : BoundaryS1` as `rotAngle2D t e₀` with `t ∈ [-π, π]`:
  have hrepr : ∀ u : BoundaryS1, ∃ t : ℝ, -Real.pi ≤ t ∧ t ≤ Real.pi ∧ u = r2bUnitCircle t := fun u => by
    obtain ⟨t, ht_lo, ht_hi, ht_eq⟩ := s32c_exists_angle_boundaryS1 u
    refine ⟨t, ht_lo, ht_hi, ?_⟩
    apply Subtype.ext; ext i; fin_cases i
    · simpa [r2bUnitCircle, rotAngle2D_torusBaseE0] using (congrArg (fun v : BoundaryS1 => v.1 0) ht_eq).symm
    · simpa [r2bUnitCircle, rotAngle2D_torusBaseE0] using (congrArg (fun v : BoundaryS1 => v.1 1) ht_eq).symm
  -- Helper: concatenate two continuous paths:
  have hcat : ∀ (a b : C(unitInterval, BoundaryS1 × BoundaryS1)), a 1 = b 0 →
      ∃ c : C(unitInterval, BoundaryS1 × BoundaryS1), c 0 = a 0 ∧ c 1 = b 1 ∧
        ∀ s, c s ∈ Set.range a ∪ Set.range b := fun a b hm => by
    let t1 : unitInterval → unitInterval := fun s =>
      ⟨min 1 (2 * (s : ℝ)), le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩
    let t2 : unitInterval → unitInterval := fun s =>
      ⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩
    let F : unitInterval → BoundaryS1 × BoundaryS1 := fun s => if (s : ℝ) ≤ 1 / 2 then a (t1 s) else b (t2 s)
    have hFc : Continuous F := by
      let S₁ : Set unitInterval := {s | (s : ℝ) ≤ 1 / 2}
      let S₂ : Set unitInterval := {s | 1 / 2 ≤ (s : ℝ)}
      have hcov : S₁ ∪ S₂ = Set.univ := by ext s; simp [S₁, S₂, le_total]
      rw [← continuousOn_univ, ← hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le continuous_subtype_val continuous_const)
        (isClosed_le continuous_const continuous_subtype_val)
      · exact (a.continuous.comp ((continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _)).continuousOn.congr
          fun s hs => by dsimp only [F]; exact ite_eq_left hs
      · exact (b.continuous.comp ((continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _)).continuousOn.congr
          fun s hs => by
            dsimp only [F]
            by_cases h : (s : ℝ) ≤ 1 / 2
            · rw [ite_eq_left h]
              have he : (s : ℝ) = 1 / 2 := le_antisymm h hs
              have h1 : t1 s = 1 := Subtype.ext (by simp [t1, he])
              have h2 : t2 s = 0 := Subtype.ext (by simp [t2, he])
              change a (t1 s) = b (t2 s); rw [h1, h2, hm]
            · exact ite_eq_right h
    refine ⟨⟨F, hFc⟩, ?_, ?_, ?_⟩
    · change F 0 = a 0; simp only [F, Set.Icc.coe_zero, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [t1]
    · change F 1 = b 1; simp only [F, Set.Icc.coe_one, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [t2]; norm_num
    · intro s; change F s ∈ _; dsimp only [F]; split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  -- Segment 1: hold `θ₀` fixed, rotate `φ₀` to `s32cOrthoS1` keeping `Q ≥ 1/16`:
  obtain ⟨β, hβ_lo, hβ_hi, hφ₀_eq⟩ := hrepr φ₀
  let β_end : ℝ := if 0 ≤ β then Real.pi / 2 else -(3 * Real.pi / 2)
  let γ₁ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s => (θ₀, r2bUnitCircle ((1 - (s : ℝ)) * β + (s : ℝ) * β_end)),
     continuous_const.prodMk (r2bUnitCircle_continuous.comp
       (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
         (continuous_subtype_val.mul continuous_const)))⟩
  have hγ₁0 : γ₁ 0 = (θ₀, φ₀) :=
    Prod.ext rfl (by simp [γ₁, hφ₀_eq])
  have hγ₁1 : γ₁ 1 = (θ₀, s32cOrthoS1) := Prod.ext rfl (by
    apply Subtype.ext
    change rotAngle2D ((1 - (1 : ℝ)) * β + (1 : ℝ) * β_end) torusBaseE0 = s32cOrthoS1.1
    rw [sub_self, zero_mul, one_mul, zero_add]
    by_cases hnn : 0 ≤ β
    · have hbe : β_end = Real.pi / 2 := ite_eq_left hnn
      rw [hbe]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, s32cOrthoS1]
    · have hbe : β_end = -(3 * Real.pi / 2) := ite_eq_right hnn
      rw [hbe, show -(3 * Real.pi / 2) = Real.pi / 2 - 2 * Real.pi by ring]
      ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, s32cOrthoS1, Real.cos_sub_two_pi, Real.sin_sub_two_pi])
  have hγ₁_ok : ∀ s, γ₁ s ∈ torusPunctured2D ∧ α₁ ≤ r2bThetaAbsAlphaClamped (γ₁ s).1.1 := fun s => by
    refine ⟨?_, hθ₀_clear⟩
    set t := (1 - (s : ℝ)) * β + (s : ℝ) * β_end
    change (1 / 16 : ℝ) ≤ ‖θ₀.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D t torusBaseE0 - torusBaseE0‖ ^ 2
    rw [r2b_rotAngle2D_dist_sq_base]
    have hmem' : (1 / 16 : ℝ) ≤ ‖θ₀.1 - torusBaseE0‖ ^ 2 + (2 - 2 * Real.cos β) := by
      have h := hmem; change (1 / 16 : ℝ) ≤ _ at h
      rwa [hφ₀_eq, show (r2bUnitCircle β).1 = rotAngle2D β torusBaseE0 from rfl, r2b_rotAngle2D_dist_sq_base] at h
    by_cases hnn : 0 ≤ β
    · have hbe : β_end = Real.pi / 2 := ite_eq_left hnn
      by_cases hhalf : β ≤ Real.pi / 2
      · have hle : β ≤ t := by dsimp only [t]; rw [hbe]; nlinarith [s.2.1, s.2.2]
        have hhi : t ≤ Real.pi / 2 := by dsimp only [t]; rw [hbe]; nlinarith [s.2.1, s.2.2]
        have := Real.strictAntiOn_cos.antitoneOn ⟨hnn, by linarith⟩ ⟨by linarith, by linarith⟩ hle
        linarith
      · push Not at hhalf
        have hlo : Real.pi / 2 ≤ t := by dsimp only [t]; rw [hbe]; nlinarith [s.2.1, s.2.2]
        have hhi : t ≤ Real.pi := by dsimp only [t]; rw [hbe]; nlinarith [s.2.1, s.2.2]
        have hcn : Real.cos t ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith)
        nlinarith [sq_nonneg ‖θ₀.1 - torusBaseE0‖]
    · push Not at hnn
      have hbe : β_end = -(3 * Real.pi / 2) := ite_eq_right (not_le.mpr hnn)
      have hlo : -(3 * Real.pi / 2) ≤ t := by dsimp only [t]; rw [hbe]; nlinarith [s.2.1, s.2.2]
      have hhi : t ≤ β := by dsimp only [t]; rw [hbe]; nlinarith [s.2.1, s.2.2]
      by_cases htpi : t ≤ -Real.pi
      · have hcn : Real.cos t ≤ 0 := by
          rw [← Real.cos_neg t]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        nlinarith [sq_nonneg ‖θ₀.1 - torusBaseE0‖]
      · push Not at htpi
        have := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (show -β ≤ -t by linarith)
        rw [Real.cos_neg, Real.cos_neg] at this; linarith
  -- Segment 2: hold `φ = s32cOrthoS1`, move `θ` in `swarmPuncDiskDiffeo2D`-angle `[-π + α₁, π - α₁]` to `e₀`:
  have hangle_in : ∀ θ : BoundaryS1, α₁ ≤ r2bThetaAbsAlphaClamped θ.1 →
      ∃ g : ℝ, -Real.pi + α₁ ≤ g ∧ g ≤ Real.pi - α₁ ∧
        swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D g torusBaseE0 := fun θ hcl => by
    let u : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv θ.1, by
      rw [mem_sphere_zero_iff_norm, norm_swarmPuncDiskDiffeo2D, norm_eq_one_of_boundaryS1 θ]⟩
    obtain ⟨g, hg_lo, hg_hi, hgu⟩ := hrepr u
    have heq : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D g torusBaseE0 :=
      congrArg Subtype.val hgu
    refine ⟨g, ?_, ?_, heq⟩
    · by_contra hlt; push Not at hlt
      have hα : |g + Real.pi| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
      have hrot : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D (g + Real.pi) torusAntiE0 := by
        rw [heq]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
      have ha := (r2b_absAlpha_of_rotAnti hα hrot).2
      rw [abs_of_nonneg (by linarith)] at ha; linarith
    · by_contra hlt; push Not at hlt
      have hα : |g - Real.pi| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
      have hrot : swarmPuncDiskDiffeo2D.toEquiv θ.1 = rotAngle2D (g - Real.pi) torusAntiE0 := by
        rw [heq]; ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Real.cos_sub_pi, Real.sin_sub_pi]
      have ha := (r2b_absAlpha_of_rotAnti hα hrot).2
      rw [abs_of_nonpos (by linarith)] at ha; linarith
  obtain ⟨g₀, hg₀_lo, hg₀_hi, hg₀_eq⟩ := hangle_in θ₀ hθ₀_clear
  obtain ⟨ge, hge_lo, hge_hi, hge_eq⟩ := hangle_in r2bBaseE0S1 he₀_clear
  have hsymm_norm : ∀ u : Euc 2, ‖u‖ = 1 → ‖swarmPuncDiskDiffeo2D.toEquiv.symm u‖ = 1 := fun u hu => by
    have := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u)
    rw [Equiv.apply_symm_apply] at this; linarith
  let γ₂ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s =>
      (⟨swarmPuncDiskDiffeo2D.toEquiv.symm (r2bUnitCircle ((1 - (s : ℝ)) * g₀ + (s : ℝ) * ge)).1, by
          rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (norm_eq_one_of_boundaryS1 _)⟩,
       s32cOrthoS1),
     (Continuous.subtype_mk (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp
       (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp
         (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
           (continuous_subtype_val.mul continuous_const)))))
       (fun s => by
         dsimp only [Function.comp_apply]
         rw [mem_sphere_zero_iff_norm]; exact hsymm_norm _ (norm_eq_one_of_boundaryS1 _))).prodMk continuous_const⟩
  have hγ₂0 : γ₂ 0 = (θ₀, s32cOrthoS1) := Prod.ext (by
    apply Subtype.ext
    change swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D ((1 - 0) * g₀ + 0 * ge) torusBaseE0) = θ₀.1
    simp [← hg₀_eq]) rfl
  have hγ₂1 : γ₂ 1 = (r2bBaseE0S1, s32cOrthoS1) := Prod.ext (by
    apply Subtype.ext
    change swarmPuncDiskDiffeo2D.toEquiv.symm (rotAngle2D ((1 - 1) * g₀ + 1 * ge) torusBaseE0) = r2bBaseE0S1.1
    simp [← hge_eq]) rfl
  have hγ₂_ok : ∀ s, γ₂ s ∈ torusPunctured2D ∧ α₁ ≤ r2bThetaAbsAlphaClamped (γ₂ s).1.1 := fun s => by
    refine ⟨s32c_ortho_mem_torusPunctured2D_right _, ?_⟩
    set g := (1 - (s : ℝ)) * g₀ + (s : ℝ) * ge
    have hg_lo : -Real.pi + α₁ ≤ g := by dsimp only [g]; nlinarith [s.2.1, s.2.2]
    have hg_hi : g ≤ Real.pi - α₁ := by dsimp only [g]; nlinarith [s.2.1, s.2.2]
    by_contra hlt; push Not at hlt
    obtain ⟨_, habs, hrot⟩ := r2b_theta_eq_rotAnti_of_absAlpha_le (θ := (γ₂ s).1) (by linarith) hlt.le
    have hrot' : rotAngle2D g torusBaseE0 = rotAngle2D (r2bThetaRawAlpha (γ₂ s).1.1) torusAntiE0 := by
      have : swarmPuncDiskDiffeo2D.toEquiv (γ₂ s).1.1 = rotAngle2D g torusBaseE0 :=
        Equiv.apply_symm_apply _ _
      rw [← this]; exact hrot
    by_cases hgn : 0 ≤ g
    · have hEq' : rotAngle2D g torusBaseE0 = rotAngle2D (Real.pi + r2bThetaRawAlpha (γ₂ s).1.1) torusBaseE0 := by
        rw [hrot']; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
      have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
        (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]) hEq'
      have hne : r2bThetaRawAlpha (γ₂ s).1.1 ≠ -α₁ := by
        intro he; have := (r2b_absAlpha_of_rotAnti (θ := (γ₂ s).1) (by linarith) hrot).2
        rw [he, abs_neg, abs_of_pos hα₁0] at this; linarith
      exact hne (by linarith [(abs_le.mp habs).1])
    · push Not at hgn
      have hEq' : rotAngle2D g torusBaseE0 = rotAngle2D (-Real.pi + r2bThetaRawAlpha (γ₂ s).1.1) torusBaseE0 := by
        rw [hrot']; ext i; fin_cases i <;> simp [rotAngle2D_torusAntiE0, rotAngle2D_torusBaseE0, Real.cos_add, Real.sin_add]
      have := r2b_rotAngle2D_base_eq_of_abs_sub_lt
        (by rw [abs_lt]; constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]) hEq'
      have hne : r2bThetaRawAlpha (γ₂ s).1.1 ≠ α₁ := by
        intro he; have := (r2b_absAlpha_of_rotAnti (θ := (γ₂ s).1) (by linarith) hrot).2
        rw [he, abs_of_pos hα₁0] at this; linarith
      exact hne (by linarith [(abs_le.mp habs).2])
  -- Concatenate `γ₁`, `γ₂`, `r2bOrthoPathB`:
  obtain ⟨hB0, hB1, hBmem, _⟩ := r2bOrthoPathB_props
  obtain ⟨γ₁₂, h12_0, h12_1, h12_rng⟩ := hcat γ₁ γ₂ (hγ₁1.trans hγ₂0.symm)
  obtain ⟨γ, hγ0, hγ1, hγ_rng⟩ := hcat γ₁₂ r2bOrthoPathB (h12_1.trans (hγ₂1.trans hB0.symm))
  refine ⟨γ, hγ0.trans (h12_0.trans hγ₁0), hγ1.symm ▸ hB1, fun s => ?_⟩
  rcases hγ_rng s with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht]
    rcases h12_rng t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]; exact hγ₁_ok u
    · rw [← hu]; exact hγ₂_ok u
  · rw [← ht]; exact ⟨hBmem t, he₀_clear⟩

end ParTorusWallClearance

#print axioms r2b_push_in_immersion_chart
#print axioms continuous_r2bVWallPush
#print axioms r2bVWallPush_props
#print axioms r2b_parTorus_clear_wall_bB_free
#print axioms r2b_parTorus_punctured_cyl_path_to_seam

end Poincare4DModern.Core
