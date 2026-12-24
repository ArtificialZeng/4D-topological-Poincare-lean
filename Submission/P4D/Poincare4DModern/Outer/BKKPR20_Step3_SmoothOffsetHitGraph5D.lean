import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ImmersedPushoffAndArc5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OffDiskCutoff5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth normal-offset graph through a transverse partner hit. Unlike
mere persistence, the solution parameter is jointly smooth in the chosen
normal offset; this supplies the reparametrization that fixes the south
pole for every small partner pushoff. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

private def reflectX1Euc2_i5d : Euc 2 ≃L[ℝ] Euc 2 :=
  ({ toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
     invFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
     left_inv := fun u => by ext i; fin_cases i <;> simp
     right_inv := fun u => by ext i; fin_cases i <;> simp
     map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
     map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 ≃ₗ[ℝ] Euc 2).toContinuousLinearEquiv

private lemma contDiff_sphereLocalParam4D_i5d (x₀ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x₀) := by
  unfold sphereLocalParam4D; split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinus.comp reflectX1Euc2_i5d.contDiff

private lemma sphereLocalParam4D_ne_zero_i5d (x₀ : SphereS2) (u : Euc 2) :
    sphereLocalParam4D x₀ u ≠ 0 := fun h0 => by
  have hn := mem_sphere_zero_iff_norm.mp (sphereLocalParam4D_mem_sphere x₀ u)
  rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma sphereStereoInvFor_param_i5d (x₀ : SphereS2) (u : Euc 2) :
    sphereStereoInvFor x₀ (sphereLocalParam4D x₀ u) = u := by
  unfold sphereStereoInvFor sphereLocalParam4D
  split_ifs with h0le
  · have hden : 0 < stereoDenom u := by unfold stereoDenom; positivity
    have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
      simp only [sphereS2HemispherePlus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      unfold stereoDenom; field_simp [hden.ne']; ring
    refine PiLp.ext fun i => match i with
      | 0 => by
        change (2 * u 0 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 0
        rw [h1z]; field_simp [hden.ne']
      | 1 => by
        change (2 * u 1 / stereoDenom u) / (1 + sphereS2HemispherePlus u 2) = u 1
        rw [h1z]; field_simp [hden.ne']
  · have hden : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) := by unfold stereoDenom; positivity
    have hden_eq : stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) = stereoDenom u := by
      unfold stereoDenom; simp
    have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 = 2 / stereoDenom u := by
      simp only [sphereS2HemisphereMinus, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_zero, Matrix.cons_val_one, hden_eq, neg_sq]
      unfold stereoDenom; field_simp [(hden_eq ▸ hden).ne']; ring
    refine PiLp.ext fun i => match i with
      | 0 => by
        change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
          (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0
        rw [hden_eq, h1z]; field_simp [(hden_eq ▸ hden).ne']
      | 1 => by
        change -((2 * -u 1 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
          (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1
        rw [hden_eq, h1z]; field_simp [(hden_eq ▸ hden).ne']

set_option maxHeartbeats 800000 in
theorem exists_step3_smooth_offset_hit_graph
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K₁ K₂ : Set M}
    (G₁ : AnnularCInfFramedSphere M K₁) (G₂ : AnnularCInfFramedSphere M K₂)
    (x₀ y₀ : SphereS2)
    (hpt : G₁.core x₀ = G₂.core y₀)
    (htrans : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D G₁ x₀)
      (annularSphereLocalCoreMap4D G₂ y₀) (sphereLocalCoord4D x₀)
      (sphereLocalCoord4D y₀) ≠ 0) :
    ∃ (ρ : ℝ) (h : Euc 2 → Euc 3), 0<ρ ∧ ρ≤1 ∧
      ContDiffOn ℝ ∞ h (Metric.ball 0 ρ) ∧ h 0 = y₀.1 ∧
      ∀ v ∈ Metric.ball (0:Euc 2) ρ, h v ∈ SphereS2 ∧
        G₂.extMap (h v,v) ∈ Set.range G₁.core := by
  let e := chartAt Euc4 (G₁.core x₀)
  have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (G₁.core x₀)
  have hsrc : G₁.core x₀ ∈ e.source := mem_chart_source Euc4 (G₁.core x₀)
  let u₀ : Euc 2 := sphereLocalCoord4D x₀
  let w₀ : Euc 2 := sphereLocalCoord4D y₀
  let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
  let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
  have hpL_mk : ∀ a b : Euc 2, pL (euc2ProdToEuc4 (a, b)) = a := fun a b => by ext i; fin_cases i <;> rfl
  have hpR_mk : ∀ a b : Euc 2, pR (euc2ProdToEuc4 (a, b)) = b := fun a b => by ext i; fin_cases i <;> rfl
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, w₀)
  let p₀ : (Euc 2 × Euc 2) × Euc4 := ((0, 0), z₀)
  let f₁ : Euc 2 × Euc 2 → Euc4 := fun q => e (G₁.extMap (sphereLocalParam4D x₀ q.1, q.2))
  let f₂ : Euc 2 × Euc 2 → Euc4 := fun q => e (G₂.extMap (sphereLocalParam4D y₀ q.1, q.2))
  let F : (Euc 2 × Euc 2) × Euc4 → (Euc 2 × Euc 2) × Euc4 :=
    fun p => (p.1, f₁ (pL p.2, p.1.1) - f₂ (pR p.2, p.1.2))
  have hG1_md : ContMDiff (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun q : Euc 2 × Euc 2 => G₁.extMap (sphereLocalParam4D x₀ q.1, q.2)) := fun q =>
    (G₁.contMDiffOn_extMap.contMDiffAt
      (isOpen_annularSphereDomain.mem_nhds (x := (sphereLocalParam4D x₀ q.1, q.2))
        ⟨sphereLocalParam4D_ne_zero_i5d x₀ q.1, trivial⟩)).comp q
      (((contDiff_sphereLocalParam4D_i5d x₀).comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
  have hG2_md : ContMDiff (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (fun q : Euc 2 × Euc 2 => G₂.extMap (sphereLocalParam4D y₀ q.1, q.2)) := fun q =>
    (G₂.contMDiffOn_extMap.contMDiffAt
      (isOpen_annularSphereDomain.mem_nhds (x := (sphereLocalParam4D y₀ q.1, q.2))
        ⟨sphereLocalParam4D_ne_zero_i5d y₀ q.1, trivial⟩)).comp q
      (((contDiff_sphereLocalParam4D_i5d y₀).comp contDiff_fst).prodMk contDiff_snd).contDiffAt.contMDiffAt
  have hG1_0 : G₁.extMap (sphereLocalParam4D x₀ u₀, 0) = G₁.core x₀ := by
    rw [sphereLocalParam4D_apply_coord]; exact G₁.extMap_eq x₀ ⟨0, mem_closedBall_self zero_le_one⟩
  have hG2_0 : G₂.extMap (sphereLocalParam4D y₀ w₀, 0) = G₁.core x₀ := by
    rw [sphereLocalParam4D_apply_coord, hpt]; exact G₂.extMap_eq y₀ ⟨0, mem_closedBall_self zero_le_one⟩
  let U1_src := (fun q : Euc 2 × Euc 2 => G₁.extMap (sphereLocalParam4D x₀ q.1, q.2)) ⁻¹' e.source
  let U2_src := (fun q : Euc 2 × Euc 2 => G₂.extMap (sphereLocalParam4D y₀ q.1, q.2)) ⁻¹' e.source
  have hU1_open : IsOpen U1_src := e.open_source.preimage hG1_md.continuous
  have hU2_open : IsOpen U2_src := e.open_source.preimage hG2_md.continuous
  have hf1_sm : ContDiffOn ℝ ∞ f₁ U1_src :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_max).comp hG1_md.contMDiffOn fun _ h => h)
  have hf2_sm : ContDiffOn ℝ ∞ f₂ U2_src :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_max).comp hG2_md.contMDiffOn fun _ h => h)
  have hF_cd : ContDiffAt ℝ ∞ F p₀ := by
    have hp1 : ContDiffAt ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc4 => (pL p.2, p.1.1)) p₀ :=
      (pL.contDiff.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_fst) |>.contDiffAt
    have hp2 : ContDiffAt ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc4 => (pR p.2, p.1.2)) p₀ :=
      (pR.contDiff.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst) |>.contDiffAt
    have hm1 : (pL p₀.2, p₀.1.1) ∈ U1_src := by
      show G₁.extMap (sphereLocalParam4D x₀ (pL z₀), 0) ∈ e.source; rw [hpL_mk, hG1_0]; exact hsrc
    have hm2 : (pR p₀.2, p₀.1.2) ∈ U2_src := by
      show G₂.extMap (sphereLocalParam4D y₀ (pR z₀), 0) ∈ e.source; rw [hpR_mk, hG2_0]; exact hsrc
    exact contDiffAt_fst.prodMk
      (((hf1_sm.contDiffAt (hU1_open.mem_nhds hm1)).comp p₀ hp1).sub
       ((hf2_sm.contDiffAt (hU2_open.mem_nhds hm2)).comp p₀ hp2))
  -- Compute partial derivatives at `p₀` and verify bijectivity of `fderiv ℝ F p₀`!
  let L₁ : (Euc 2 × Euc 2) →L[ℝ] Euc4 := fderiv ℝ f₁ (u₀, 0)
  let L₂ : (Euc 2 × Euc 2) →L[ℝ] Euc4 := fderiv ℝ f₂ (w₀, 0)
  have hL1_fd : HasFDerivAt f₁ L₁ (u₀, 0) :=
    (hf1_sm.contDiffAt (hU1_open.mem_nhds (by show G₁.extMap _ ∈ e.source; rw [hG1_0]; exact hsrc))).differentiableAt (by simp) |>.hasFDerivAt
  have hL2_fd : HasFDerivAt f₂ L₂ (w₀, 0) :=
    (hf2_sm.contDiffAt (hU2_open.mem_nhds (by show G₂.extMap _ ∈ e.source; rw [hG2_0]; exact hsrc))).differentiableAt (by simp) |>.hasFDerivAt
  let A_z : Euc4 →L[ℝ] Euc4 :=
    (L₁.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp pL -
    (L₂.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).comp pR
  let B_vw : (Euc 2 × Euc 2) →L[ℝ] Euc4 :=
    (L₁.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) -
    (L₂.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))
  let DF₀ : ((Euc 2 × Euc 2) × Euc4) →L[ℝ] ((Euc 2 × Euc 2) × Euc4) :=
    (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4).prod
      (B_vw.comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4) +
       A_z.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4))
  have hF_fd : HasFDerivAt F DF₀ p₀ := by
    have hq1 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => (pL p.2, p.1.1))
        ((pL.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4))) p₀ :=
      (pL.hasFDerivAt.comp p₀ hasFDerivAt_snd).prodMk ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).hasFDerivAt.comp p₀ hasFDerivAt_fst)
    have hq2 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => (pR p.2, p.1.2))
        ((pR.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4))) p₀ :=
      (pR.hasFDerivAt.comp p₀ hasFDerivAt_snd).prodMk ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).hasFDerivAt.comp p₀ hasFDerivAt_fst)
    have h1 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => f₁ (pL p.2, p.1.1))
        (L₁.comp ((pL.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4)))) p₀ := by
      have hpt1 : (pL p₀.2, p₀.1.1) = (u₀, (0 : Euc 2)) := Prod.ext (hpL_mk u₀ w₀) rfl
      have hfd1 : HasFDerivAt f₁ L₁ (pL p₀.2, p₀.1.1) := by
        rw [hpt1]
        exact hL1_fd
      exact hfd1.comp p₀ hq1
    have h2 : HasFDerivAt (fun p : (Euc 2 × Euc 2) × Euc4 => f₂ (pR p.2, p.1.2))
        (L₂.comp ((pR.comp (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) Euc4)).prod
          ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4)))) p₀ := by
      have hpt2 : (pR p₀.2, p₀.1.2) = (w₀, (0 : Euc 2)) := Prod.ext (hpR_mk u₀ w₀) rfl
      have hfd2 : HasFDerivAt f₂ L₂ (pR p₀.2, p₀.1.2) := by
        rw [hpt2]
        exact hL2_fd
      exact hfd2.comp p₀ hq2
    refine ((ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) Euc4).hasFDerivAt.prodMk
      (h1.sub h2)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨⟨dv, dw⟩, dz⟩
    change ((dv, dw), L₁ (pL dz, dv) - L₂ (pR dz, dw)) =
      ((dv, dw), (L₁ (0, dv) - L₂ (0, dw)) + (L₁ (pL dz, 0) - L₂ (pR dz, 0)))
    refine Prod.ext rfl ?_
    have hsplit1 : (pL dz, dv) = (pL dz, (0 : Euc 2)) + ((0 : Euc 2), dv) := Prod.ext (by simp) (by simp)
    have hsplit2 : (pR dz, dw) = (pR dz, (0 : Euc 2)) + ((0 : Euc 2), dw) := Prod.ext (by simp) (by simp)
    conv_lhs => rw [hsplit1, hsplit2, map_add, map_add]
    abel
  -- Relate `A_z` to `transverseDiffMap` and deduce `DF₀` is bijective!
  have hAz_eq : ∀ z : Euc4, A_z z = transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀ (euc2ProdToEuc4 (pL z, -pR z)) := by
    intro z
    have hc1 : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G₁ x₀) u₀ = L₁.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) :=
      (hL1_fd.comp u₀ (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt).fderiv
    have hc2 : fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G₂ y₀) w₀ = L₂.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) :=
      (hL2_fd.comp w₀ (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).hasFDerivAt).fderiv
    change L₁ (pL z, 0) - L₂ (pR z, 0) =
      (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G₁ x₀) u₀)
        (pL (euc2ProdToEuc4 (pL z, -pR z))) +
      (fderiv ℝ (e ∘ annularSphereLocalCoreMap4D G₂ y₀) w₀)
        (pR (euc2ProdToEuc4 (pL z, -pR z)))
    rw [hc1, hc2, hpL_mk, hpR_mk]
    change L₁ (pL z, 0) - L₂ (pR z, 0) = L₁ (pL z, 0) + L₂ (-pR z, 0)
    rw [show (-pR z, (0 : Euc 2)) = -(pR z, (0 : Euc 2)) from Prod.ext rfl (by simp), map_neg, sub_eq_add_neg]
  have htr_det : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀).toLinearMap ≠ 0 := by
    intro h0; apply htrans; unfold manifoldTransverseSign4D; dsimp only
    rw [show chartAt Euc4 (annularSphereLocalCoreMap4D G₁ x₀ u₀) = e by
      rw [annularSphereLocalCoreMap4D_apply_coord]]
    change orient.chartSign e (annularSphereLocalCoreMap4D G₁ x₀ u₀) *
      transverseSign (show 2 + 2 = 4 by norm_num) (e ∘ annularSphereLocalCoreMap4D G₁ x₀)
        (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀ = 0
    simp [transverseSign, h0]
  have hAz_bij : Function.Bijective A_z := by
    have hT_inj : Function.Injective (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (e ∘ annularSphereLocalCoreMap4D G₁ x₀) (e ∘ annularSphereLocalCoreMap4D G₂ y₀) u₀ w₀) :=
      (det_ne_zero_iff_injective _).mp htr_det
    have hinj : Function.Injective A_z := fun a b hab => by
      rw [hAz_eq a, hAz_eq b] at hab
      have h1 := hT_inj hab
      have hL : pL a = pL b := by simpa [hpL_mk] using congrArg pL h1
      have hR : pR a = pR b := neg_injective (by simpa [hpR_mk] using congrArg pR h1)
      have hrecon : ∀ z : Euc4, z = euc2ProdToEuc4 (pL z, pR z) := fun z => by
        ext i; fin_cases i <;> rfl
      rw [hrecon a, hrecon b, hL, hR]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A_z.toLinearMap) rfl).mp hinj⟩
  have hDF_bij : Function.Bijective DF₀ := by
    constructor
    · rintro ⟨vw₁, z₁⟩ ⟨vw₂, z₂⟩ hEq
      have hvw : vw₁ = vw₂ := congrArg Prod.fst hEq
      have hz : B_vw vw₁ + A_z z₁ = B_vw vw₂ + A_z z₂ := congrArg Prod.snd hEq
      rw [hvw] at hz
      exact Prod.ext hvw (hAz_bij.1 (add_left_cancel hz))
    · rintro ⟨vw, y⟩
      obtain ⟨z, hz⟩ := hAz_bij.2 (y - B_vw vw)
      exact ⟨(vw, z), Prod.ext rfl (by simp [DF₀, hz])⟩
  let eDF : ((Euc 2 × Euc 2) × Euc4) ≃L[ℝ] ((Euc 2 × Euc 2) × Euc4) :=
    (LinearEquiv.ofBijective DF₀.toLinearMap hDF_bij).toContinuousLinearEquiv
  have hF_fd' : HasFDerivAt F eDF.toContinuousLinearMap p₀ := hF_fd
  let ph := hF_cd.toOpenPartialHomeomorph F hF_fd' (by simp)
  have hp₀_src : p₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fd' (by simp)
  have hph_coe : ∀ p, ph p = F p := fun p =>
    congrFun (hF_cd.toOpenPartialHomeomorph_coe hF_fd' (by simp)) p
  have hFp₀ : F p₀ = ((0, 0), 0) := Prod.ext rfl (by
    change f₁ (pL z₀, 0) - f₂ (pR z₀, 0) = 0; rw [hpL_mk, hpR_mk]; dsimp only [f₁, f₂]; rw [hG1_0, hG2_0, sub_self])
  have h0_tgt : ((0, 0), (0 : Euc4)) ∈ ph.target := by
    rw [← hFp₀, ← hph_coe]; exact ph.map_source hp₀_src

  -- Restrict the inverse to the genuinely smooth open regularity set.
  let U : Set ((Euc 2 × Euc 2) × Euc4) :=
    {p | (pL p.2,p.1.1) ∈ U1_src ∧ (pR p.2,p.1.2) ∈ U2_src}
  have hU : IsOpen U :=
    (hU1_open.preimage ((pL.continuous.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_fst))).inter
    (hU2_open.preimage ((pR.continuous.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst)))
  have hp₀U : p₀ ∈ U := by
    change (pL z₀,0)∈U1_src ∧ (pR z₀,0)∈U2_src
    rw [hpL_mk,hpR_mk]
    change G₁.extMap (sphereLocalParam4D x₀ u₀,0)∈e.source ∧
      G₂.extMap (sphereLocalParam4D y₀ w₀,0)∈e.source
    rw [hG1_0,hG2_0]; exact ⟨hsrc,hsrc⟩
  have hFOn : ContDiffOn ℝ ∞ F U := by
    intro p hp
    have hp1 : ContDiffAt ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc4 => (pL p.2, p.1.1)) p :=
      ((pL.contDiff.comp contDiff_snd).prodMk (contDiff_fst.comp contDiff_fst)).contDiffAt
    have hp2 : ContDiffAt ℝ ∞ (fun p : (Euc 2 × Euc 2) × Euc4 => (pR p.2, p.1.2)) p :=
      ((pR.contDiff.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)).contDiffAt
    exact (contDiffAt_fst.prodMk
      (((hf1_sm.contDiffAt (hU1_open.mem_nhds hp.1)).comp p hp1).sub
       ((hf2_sm.contDiffAt (hU2_open.mem_nhds hp.2)).comp p hp2))).contDiffWithinAt
  let V := U ∩ {p | Function.Bijective (fderiv ℝ F p)}
  have hV : IsOpen V :=
    isOpen_bijective_clm_on hU (hFOn.fderiv_of_isOpen hU (m:=0) (by simp)).continuousOn
  have hp₀V : p₀ ∈ V := ⟨hp₀U,by change Function.Bijective (fderiv ℝ F p₀); rw [hF_fd.fderiv]; exact hDF_bij⟩
  let W := ph.source ∩ V
  have hW : IsOpen W := ph.open_source.inter hV
  have hp₀W : p₀ ∈ W := ⟨hp₀_src,hp₀V⟩
  let T := ph.target ∩ ph.symm ⁻¹' W
  have hT : IsOpen T := (continuousOn_open_iff ph.open_target).mp ph.continuousOn_symm W hW
  have h₀T : ((0,0),(0:Euc4))∈T := by
    refine ⟨h0_tgt,?_⟩
    change ph.symm ((0,0),0)∈W
    rw [←hFp₀,←hph_coe,ph.left_inv hp₀_src]; exact hp₀W
  have hinv : ContDiffOn ℝ ∞ ph.symm T := by
    intro q hq
    have hz : ph.symm q ∈ V := hq.2.2
    let D := fderiv ℝ F (ph.symm q)
    let eD := (LinearEquiv.ofBijective D.toLinearMap hz.2).toContinuousLinearEquiv
    have hc := hFOn.contDiffAt (hU.mem_nhds hz.1)
    have hfd : HasFDerivAt F eD.toContinuousLinearMap (ph.symm q) :=
      (hc.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hq.1
      (by simpa only [show (ph : _ → _) = F from funext hph_coe] using hfd)
      (by simpa only [show (ph : _ → _) = F from funext hph_coe] using hc)).contDiffWithinAt
  let j : Euc 2 → (Euc 2 × Euc 2) × Euc4 := fun v => ((0,v),0)
  have hj : ContDiff ℝ ∞ j := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hjo : IsOpen (j ⁻¹' T) := hT.preimage hj.continuous
  obtain ⟨ρ,hρ,hρT⟩ := Metric.isOpen_iff.mp hjo 0 h₀T
  let r := min ρ 1
  have hr : 0<r := lt_min hρ zero_lt_one
  have hjT : Set.MapsTo j (Metric.ball 0 r) T :=
    fun v hv => hρT (Metric.ball_subset_ball (min_le_left _ _) hv)
  let c : Euc 2 → Euc4 := fun v => (ph.symm (j v)).2
  let h : Euc 2 → Euc 3 := fun v => sphereLocalParam4D y₀ (pR (c v))
  have hc : ContDiffOn ℝ ∞ c (Metric.ball 0 r) :=
    contDiff_snd.comp_contDiffOn (hinv.comp hj.contDiffOn hjT)
  have hh : ContDiffOn ℝ ∞ h (Metric.ball 0 r) :=
    (contDiff_sphereLocalParam4D_i5d y₀).comp_contDiffOn (pR.contDiff.comp_contDiffOn hc)
  have h0 : ph.symm (j 0)=p₀ := by
    change ph.symm ((0,0),0)=p₀
    rw [←hFp₀,←hph_coe,ph.left_inv hp₀_src]
  refine ⟨r,h,hr,min_le_right _ _,hh,?_,?_⟩
  · change sphereLocalParam4D y₀ (pR ((ph.symm (j 0)).2))=y₀.1
    rw [h0,show p₀.2=z₀ from rfl,hpR_mk,sphereLocalParam4D_apply_coord]
  · intro v hv
    have hqT := hjT hv
    have he : F (ph.symm (j v)) = j v := by
      rw [←hph_coe]; exact ph.right_inv hqT.1
    have hq₁ : (ph.symm (j v)).1 = (0,v) := congrArg Prod.fst he
    have hEq : f₁ (pL (c v),0)=f₂ (pR (c v),v) := by
      have hs := congrArg Prod.snd he
      change f₁ (pL (c v),(ph.symm (j v)).1.1) -
        f₂ (pR (c v),(ph.symm (j v)).1.2)=0 at hs
      rw [hq₁] at hs
      exact sub_eq_zero.mp hs
    have hSrc := hqT.2.2.1
    change (pL (c v),(ph.symm (j v)).1.1)∈U1_src ∧
      (pR (c v),(ph.symm (j v)).1.2)∈U2_src at hSrc
    rw [hq₁] at hSrc
    let x : SphereS2 := ⟨sphereLocalParam4D x₀ (pL (c v)),sphereLocalParam4D_mem_sphere x₀ _⟩
    have hp : G₁.extMap (x.1,0)=G₂.extMap (h v,v) :=
      e.injOn hSrc.1 hSrc.2 hEq
    exact ⟨sphereLocalParam4D_mem_sphere y₀ _,⟨x,(G₁.extMap_eq x
      ⟨0,mem_closedBall_self zero_le_one⟩).symm.trans hp⟩⟩

#print axioms exists_step3_smooth_offset_hit_graph
end Poincare4DModern.Outer
