/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1Docks4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphB_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3c1: Local-Diffeo Pullback & Polar Cap Parametrization (`SwFinal_99B_Step1SigmaGraphC1_4D`)
Zero-`SwFinal_99B`-dependency helper lemmas for `Step1SigmaGraphC_4D`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphGeomC1

/-- Smoothness and derivative-bijectivity of pulling back a smooth map `F : Euc4 → M`
through an injective local diffeomorphism `Φ : Euc4 → M` on open `U`. -/
lemma s1sg_pullback_local_diffeo {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U V : Set Euc4} {Φ F : Euc4 → M}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hΦ_inj : Set.InjOn Φ U)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F V)
    (hF_maps : MapsTo F V (Φ '' U)) :
    let Φ_inv : M → Euc4 := fun m => if h : m ∈ Φ '' U then h.choose else 0
    (∀ z ∈ U, Φ_inv (Φ z) = z) ∧
    (∀ q ∈ V, Φ_inv (F q) ∈ U ∧ Φ (Φ_inv (F q)) = F q) ∧
    ContDiffOn ℝ ∞ (Φ_inv ∘ F) V ∧
    (∀ q ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) →
      Function.Bijective (fderiv ℝ (Φ_inv ∘ F) q)) := by
  classical
  intro Φ_inv
  have hLeft (z : Euc4) (hz : z ∈ U) : Φ_inv (Φ z) = z := by
    have hm : Φ z ∈ Φ '' U := ⟨z, hz, rfl⟩
    simp only [Φ_inv, hm, ↓reduceDIte]
    exact hΦ_inj hm.choose_spec.1 hz hm.choose_spec.2
  have hRight (q : Euc4) (hq : q ∈ V) : Φ_inv (F q) ∈ U ∧ Φ (Φ_inv (F q)) = F q := by
    have hm : F q ∈ Φ '' U := hF_maps hq
    simp only [Φ_inv, hm, ↓reduceDIte]; exact hm.choose_spec
  have hAt (q : Euc4) (hq : q ∈ V) :
      ContDiffAt ℝ ∞ (Φ_inv ∘ F) q ∧
      (Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) →
        Function.Bijective (fderiv ℝ (Φ_inv ∘ F) q)) := by
    set z₀ := Φ_inv (F q)
    have hz₀U : z₀ ∈ U := (hRight q hq).1
    have hΦz₀ : Φ z₀ = F q := (hRight q hq).2
    let e := chartAt Euc4 (Φ z₀)
    have hsrc : Φ z₀ ∈ e.source := mem_chart_source Euc4 (Φ z₀)
    have heΦ_cd : ContDiffAt ℝ ∞ (e ∘ Φ) z₀ := by
      have h1 := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ z₀))).contMDiffAt
        (e.open_source.mem_nhds hsrc)).comp z₀ (hΦ_cd.contMDiffAt (hU.mem_nhds hz₀U))
      exact contMDiffAt_iff_contDiffAt.mp h1
    let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ Φ) z₀)
      (LinearMap.ker_eq_bot.mpr (hΦ_bij z₀ hz₀U).1) (LinearMap.range_eq_top.mpr (hΦ_bij z₀ hz₀U).2)
    have hL_st : HasStrictFDerivAt (e ∘ Φ) (L : Euc4 →L[ℝ] Euc4) z₀ := by
      have : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Φ) z₀ := rfl
      rw [this]; exact heΦ_cd.hasStrictFDerivAt_fderiv (by simp)
    let ph := heΦ_cd.toOpenPartialHomeomorph (e ∘ Φ) hL_st.hasFDerivAt (by simp)
    have hz₀_ph : z₀ ∈ ph.source := heΦ_cd.mem_toOpenPartialHomeomorph_source hL_st.hasFDerivAt (by simp)
    have hph_inv_cd : ContDiffAt ℝ ∞ ph.symm (e (Φ z₀)) :=
      heΦ_cd.to_localInverse hL_st.hasFDerivAt (by simp)
    let W₁ : Set Euc4 := U ∩ ph.source ∩ Φ ⁻¹' e.source
    have hW₁_open : IsOpen W₁ := by
      have hEq : W₁ = (U ∩ ph.source) ∩ (U ∩ Φ ⁻¹' e.source) := by ext z; simp only [W₁, mem_inter_iff]; tauto
      rw [hEq]; exact (hU.inter ph.open_source).inter (hΦ_cd.continuousOn.isOpen_inter_preimage hU e.open_source)
    have hphW₁_open : IsOpen (ph '' W₁) := by
      have hEq : ph '' W₁ = ph.target ∩ ph.symm ⁻¹' W₁ := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨ph.map_source hz.1.2, by show ph.symm (ph z) ∈ W₁; rw [ph.left_inv hz.1.2]; exact hz⟩
        · rintro ⟨hy, hsy⟩; exact ⟨ph.symm y, hsy, ph.right_inv hy⟩
      rw [hEq]; exact ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW₁_open
    have hW₁_mem : z₀ ∈ W₁ := ⟨⟨hz₀U, hz₀_ph⟩, hsrc⟩
    have heF_cd : ContDiffAt ℝ ∞ (e ∘ F) q := by
      have h1 := ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ z₀))).contMDiffAt
        (e.open_source.mem_nhds (hΦz₀ ▸ hsrc))).comp q (hF_cd.contMDiffAt (hV.mem_nhds hq))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hLoc : (Φ_inv ∘ F) =ᶠ[nhds q] (ph.symm ∘ (e ∘ F)) := by
      have hO : IsOpen (V ∩ F ⁻¹' (e.source ∩ e ⁻¹' (ph '' W₁))) :=
        hF_cd.continuousOn.isOpen_inter_preimage hV (e.continuousOn.isOpen_inter_preimage e.open_source hphW₁_open)
      have hqO : q ∈ V ∩ F ⁻¹' (e.source ∩ e ⁻¹' (ph '' W₁)) := ⟨hq, hΦz₀ ▸ hsrc, ⟨z₀, hW₁_mem, congrArg e hΦz₀⟩⟩
      filter_upwards [hO.mem_nhds hqO] with x hx
      rcases hx.2.2 with ⟨z, hzW₁, hzEq⟩
      have hFz : F x = Φ z := e.injOn hx.2.1 hzW₁.2 hzEq.symm
      change Φ_inv (F x) = ph.symm (e (F x))
      rw [hFz, hLeft z hzW₁.1.1, show e (Φ z) = ph z from rfl, ph.left_inv hzW₁.1.2]
    have hcomp_cd : ContDiffAt ℝ ∞ (ph.symm ∘ (e ∘ F)) q := by
      have h1 : ContDiffAt ℝ ∞ ph.symm ((e ∘ F) q) := by change ContDiffAt ℝ ∞ ph.symm (e (F q)); rw [← hΦz₀]; exact hph_inv_cd
      exact h1.comp q heF_cd
    refine ⟨hcomp_cd.congr_of_eventuallyEq hLoc, fun hFbij => ?_⟩
    rw [hLoc.fderiv_eq]
    have hph_bij : Function.Bijective (fderiv ℝ ph.symm (e (Φ z₀))) := by
      have hId : (ph.symm ∘ (e ∘ Φ)) =ᶠ[nhds z₀] id := by
        filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz
        exact ph.left_inv hz
      have hD : fderiv ℝ ph.symm ((e ∘ Φ) z₀) ∘L fderiv ℝ (e ∘ Φ) z₀ = ContinuousLinearMap.id ℝ Euc4 := by
        rw [← fderiv_comp z₀ (hph_inv_cd.differentiableAt (by simp)) (heΦ_cd.differentiableAt (by simp)), hId.fderiv_eq, fderiv_id]
      have hsurj : Function.Surjective (fderiv ℝ ph.symm (e (Φ z₀))) := fun y =>
        ⟨fderiv ℝ (e ∘ Φ) z₀ y, by have := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T y) hD; simpa using this⟩
      exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hph_da : DifferentiableAt ℝ ph.symm ((e ∘ F) q) := by
      change DifferentiableAt ℝ ph.symm (e (F q)); rw [← hΦz₀]; exact hph_inv_cd.differentiableAt (by simp)
    rw [fderiv_comp q hph_da (heF_cd.differentiableAt (by simp))]
    have hFbij' : Function.Bijective (fderiv ℝ (e ∘ F) q) := by dsimp only [e]; rw [hΦz₀]; exact hFbij
    have hph_bij' : Function.Bijective (fderiv ℝ ph.symm ((e ∘ F) q)) := by
      change Function.Bijective (fderiv ℝ ph.symm (e (F q))); rw [← hΦz₀]; exact hph_bij
    exact hph_bij'.comp hFbij'
  exact ⟨hLeft, hRight, fun q hq => (hAt q hq).1.contDiffWithinAt, fun q hq => (hAt q hq).2⟩

/-- Smoothness and bijective differential at `r = 1` of the polar cap parametrization
`P_cap q = (q 1 • rot (lam * q 0) (rot t_p e₀), ![q 2, q 3])`. -/
lemma s1sg_Pcap_smooth_and_bij {t_p lam : ℝ} (hlam0 : 0 < lam) (s₁ : ℝ) :
    let P_cap : Euc4 → Euc4 := fun q =>
      euc2ProdToEuc4 (q 1 • rotAngle2D (lam * q 0) (rotAngle2D t_p torusBaseE0), WithLp.toLp 2 ![q 2, q 3])
    ContDiff ℝ ∞ P_cap ∧ Function.Bijective (fderiv ℝ P_cap (WithLp.toLp 2 ![s₁, 1, 0, 0])) := by
  intro P_cap
  have hproj (k : Fin 4) : ContDiff ℝ ∞ (fun q : Euc4 => q k) := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hP_cd : ContDiff ℝ ∞ P_cap := by
    have hrot : ContDiff ℝ ∞ (fun q : Euc4 => rotAngle2D (lam * q 0) (rotAngle2D t_p torusBaseE0)) := by
      have h1 : ContDiff ℝ ∞ (fun θ : ℝ => rotAngle2D θ (rotAngle2D t_p torusBaseE0)) :=
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)
          · exact (Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const))
      exact h1.comp (contDiff_const.mul (hproj 0))
    have hv2 : ContDiff ℝ ∞ (fun q : Euc4 => (WithLp.toLp 2 ![q 2, q 3] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact hproj 2; exact hproj 3)
    exact euc2ProdToEuc4CLM.contDiff.comp (((hproj 1).smul hrot).prodMk hv2)
  refine ⟨hP_cd, ?_⟩
  let q₀ : Euc4 := WithLp.toLp 2 ![s₁, 1, 0, 0]
  let u0 : Euc 2 := rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0)
  let u1 : Euc 2 := WithLp.toLp 2 ![-(u0 1), u0 0]
  have hu0n : ‖u0‖ = 1 := by dsimp only [u0]; rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
  have hu0sq : (u0 0) ^ 2 + (u0 1) ^ 2 = 1 := by
    have hsq : ‖u0‖ ^ 2 = (u0 0) ^ 2 + (u0 1) ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hu0n, one_pow] at hsq; exact hsq.symm
  have hd_rot : HasDerivAt (fun t : ℝ => rotAngle2D (lam * t) (rotAngle2D t_p torusBaseE0)) (lam • u1) s₁ := by
    have hcoords : ∀ k : Fin 2, HasDerivAt (fun t : ℝ => rotAngle2D (lam * t) (rotAngle2D t_p torusBaseE0) k) ((lam • u1) k) s₁ := by
      intro k; fin_cases k
      · have h1 := ((Real.hasDerivAt_cos (lam * s₁)).comp s₁ ((hasDerivAt_id s₁).const_mul lam)).mul_const (rotAngle2D t_p torusBaseE0 0)
        have h2 := ((Real.hasDerivAt_sin (lam * s₁)).comp s₁ ((hasDerivAt_id s₁).const_mul lam)).mul_const (rotAngle2D t_p torusBaseE0 1)
        convert h1.sub h2 using 1
        · funext t; rfl
        · dsimp only [u1, u0, rotAngle2D]; simp; ring
      · have h1 := ((Real.hasDerivAt_sin (lam * s₁)).comp s₁ ((hasDerivAt_id s₁).const_mul lam)).mul_const (rotAngle2D t_p torusBaseE0 0)
        have h2 := ((Real.hasDerivAt_cos (lam * s₁)).comp s₁ ((hasDerivAt_id s₁).const_mul lam)).mul_const (rotAngle2D t_p torusBaseE0 1)
        convert h1.add h2 using 1
        · funext t; rfl
        · dsimp only [u1, u0, rotAngle2D]; simp; ring
    have hE := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s₁ (hasDerivAt_pi.mpr hcoords)
    convert hE using 1
    · funext t; rfl
    · rfl
  have hcol (j : Fin 4) (v : Euc4) (hd : HasDerivAt (fun t : ℝ => P_cap (q₀ + t • EuclideanSpace.single j (1 : ℝ))) v 0) :
      fderiv ℝ P_cap q₀ (EuclideanSpace.single j (1 : ℝ)) = v := by
    have h1 : HasDerivAt (fun t : ℝ => q₀ + t • EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add q₀
      convert h using 1
      · funext t; rfl
      · exact (one_smul ℝ (EuclideanSpace.single j (1 : ℝ))).symm
    have h2 : HasDerivAt (fun t : ℝ => P_cap (q₀ + t • EuclideanSpace.single j (1 : ℝ)))
        ((fderiv ℝ P_cap q₀) (EuclideanSpace.single j (1 : ℝ))) 0 := by
      have hP0 : HasFDerivAt P_cap (fderiv ℝ P_cap q₀) (q₀ + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
        simpa using (hP_cd.differentiable (by simp) q₀).hasFDerivAt
      exact hP0.comp_hasDerivAt 0 h1
    exact h2.unique hd
  have hc0 : fderiv ℝ P_cap q₀ (EuclideanSpace.single 0 (1 : ℝ)) = euc2ProdToEuc4 (lam • u1, 0) := by
    apply hcol 0; have hE : (fun t : ℝ => P_cap (q₀ + t • EuclideanSpace.single 0 (1 : ℝ))) =
        fun t => euc2ProdToEuc4 (rotAngle2D (lam * (s₁ + t)) (rotAngle2D t_p torusBaseE0), 0) := by
      funext t; dsimp only [P_cap, q₀]; ext k; fin_cases k <;> simp [euc2ProdToEuc4, EuclideanSpace.single]
    rw [hE]
    have hadd : HasDerivAt (fun t : ℝ => s₁ + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add s₁
    have hrot0 : HasDerivAt (fun t : ℝ => rotAngle2D (lam * t) (rotAngle2D t_p torusBaseE0)) (lam • u1) (s₁ + 0) := by
      simpa using hd_rot
    have h1 := hrot0.scomp (0 : ℝ) hadd
    have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 (0 : Euc 2)))
    convert h2 using 1
    · funext t; rfl
    · simp; rfl
  have hc1 : fderiv ℝ P_cap q₀ (EuclideanSpace.single 1 (1 : ℝ)) = euc2ProdToEuc4 (u0, 0) := by
    apply hcol 1; have hE : (fun t : ℝ => P_cap (q₀ + t • EuclideanSpace.single 1 (1 : ℝ))) =
        fun t => euc2ProdToEuc4 ((1 + t) • u0, 0) := by
      funext t; dsimp only [P_cap, q₀, u0]; ext k; fin_cases k <;> simp [euc2ProdToEuc4, EuclideanSpace.single]
    rw [hE]
    have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
      ((((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const u0).prodMk (hasDerivAt_const 0 (0 : Euc 2)))
    convert h2 using 1
    · funext t; rfl
    · simp; rfl
  have hc2 : fderiv ℝ P_cap q₀ (EuclideanSpace.single 2 (1 : ℝ)) = euc2ProdToEuc4 (0, EuclideanSpace.single 0 (1 : ℝ)) := by
    apply hcol 2; have hE : (fun t : ℝ => P_cap (q₀ + t • EuclideanSpace.single 2 (1 : ℝ))) =
        fun t => euc2ProdToEuc4 (u0, t • EuclideanSpace.single 0 (1 : ℝ)) := by
      funext t; dsimp only [P_cap, q₀, u0]; ext k; fin_cases k <;> simp [euc2ProdToEuc4, EuclideanSpace.single]
    rw [hE]
    have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 u0).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))))
    convert h2 using 1
    · funext t; rfl
    · simp; rfl
  have hc3 : fderiv ℝ P_cap q₀ (EuclideanSpace.single 3 (1 : ℝ)) = euc2ProdToEuc4 (0, EuclideanSpace.single 1 (1 : ℝ)) := by
    apply hcol 3; have hE : (fun t : ℝ => P_cap (q₀ + t • EuclideanSpace.single 3 (1 : ℝ))) =
        fun t => euc2ProdToEuc4 (u0, t • EuclideanSpace.single 1 (1 : ℝ)) := by
      funext t; dsimp only [P_cap, q₀, u0]; ext k; fin_cases k <;> simp [euc2ProdToEuc4, EuclideanSpace.single]
    rw [hE]
    have h2 := euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const 0 u0).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 1 (1 : ℝ))))
    convert h2 using 1
    · funext t; rfl
    · simp; rfl
  have hinj : Function.Injective (fderiv ℝ P_cap q₀) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hdecomp : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
        v 2 • EuclideanSpace.single 2 (1 : ℝ) + v 3 • EuclideanSpace.single 3 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hc0, hc1, hc2, hc3] at hv
    have h0 := congrArg (fun z : Euc4 => z 0) hv; have h1 := congrArg (fun z : Euc4 => z 1) hv
    have h2 := congrArg (fun z : Euc4 => z 2) hv; have h3 := congrArg (fun z : Euc4 => z 3) hv
    simp [euc2ProdToEuc4, mkEuc4, EuclideanSpace.single, u1] at h0 h1 h2 h3
    have hv0l : v 0 * lam = 0 := by linear_combination -u0 1 * h0 + u0 0 * h1 - v 0 * lam * hu0sq
    have hv0 : v 0 = 0 := by nlinarith [hlam0]
    have hv1 : v 1 = 0 := by linear_combination u0 0 * h0 + u0 1 * h1 - v 1 * hu0sq
    ext i; fin_cases i <;> simp [hv0, hv1, h2, h3]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end SigmaGraphGeomC1

#print axioms Poincare4DModern.Core.s1sg_pullback_local_diffeo
#print axioms Poincare4DModern.Core.s1sg_Pcap_smooth_and_bij

end Poincare4DModern.Core
