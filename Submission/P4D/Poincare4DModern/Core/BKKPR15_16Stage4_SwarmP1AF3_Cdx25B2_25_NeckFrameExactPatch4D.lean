import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_21_ActualNeckFrame4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Apply the frame-contraction construction to the actual neck map of
a localized regular sphere and a straightened retained-base chart.
It produces a full exact product framing over a prescribed inner
puncture disk, with a constant normal reparametrization on an outer
subannulus. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B2_radial_frame_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ χ : Euc 2 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      (∀ u, ‖u‖ ≤ a → χ u = 1) ∧ (∀ u, b ≤ ‖u‖ → χ u = 0) := by
  let f : Euc 2 → ℝ := fun u => (‖u‖^2-a^2)/(b^2-a^2)
  have hden : 0 < b^2-a^2 := by nlinarith
  have hf : ContDiff ℝ ∞ f := ((contDiff_norm_sq ℝ).sub contDiff_const).div_const _
  let χ : Euc 2 → ℝ := fun u => 1-Real.smoothTransition (f u)
  refine ⟨χ,contDiff_const.sub (Real.smoothTransition.contDiff.comp hf),?_,?_,?_⟩
  · intro u
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · intro u hu
    have hf0 : f u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hden.le
    simp [χ,Real.smoothTransition.zero_of_nonpos hf0]
  · intro u hu
    have hf1 : 1 ≤ f u := (one_le_div hden).mpr (by nlinarith [norm_nonneg u])
    simp [χ,Real.smoothTransition.one_of_one_le hf1]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B2_neck_exact_frame_patch
    {K : Set M} (G : CInfFramedSphere M K)
    (hG : ∀ (q : SphereS2) (w : ClosedD2), Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (q,w)) ∘ sphereLocalFramedMap4D G q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q,w.1))))
    {γ : Euc 2 → Euc 3} {a b R R' : ℝ}
    (ha : 0 < a) (hab : a < b) (hbR : b < R) (hRR' : R < R')
    (hγcd : ContDiffOn ℝ ∞ γ (Metric.ball (0 : Euc 2) R'))
    (hγS : ∀ u, ‖u‖ < R' → ‖γ u‖ = 1)
    (hγimm : ∀ u, ‖u‖ < R' → Injective (fderiv ℝ γ u))
    (Fstr : Euc4 → M) (x : Euc 2) {Ustr : Set Euc4}
    (hUstr : IsOpen Ustr)
    (hStrcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Fstr Ustr)
    (hStrbij : ∀ z ∈ Ustr, Bijective (fderiv ℝ (chartAt Euc4 (Fstr z) ∘ Fstr) z))
    (hStrinj : InjOn Fstr Ustr)
    (hCore : ∀ u : Euc 2, ‖u‖ ≤ R →
      euc2ProdToEuc4 (x,u) ∈ Ustr ∧ G.extMap (γ u,0) = Fstr (euc2ProdToEuc4 (x,u))) :
    ∃ (d : ℝ) (J : Set Euc4) (H : Euc4 → M) (n : Euc 2 → Euc 2),
      0 < d ∧ IsOpen J ∧
      euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) b ×ˢ Metric.closedBall (0 : Euc 2) d) ⊆ J ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H J ∧
      (∀ z ∈ J, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ b → H (euc2ProdToEuc4 (u,0)) = G.extMap (γ u,0)) ∧
      (∀ u w : Euc 2, ‖u‖ ≤ a → ‖w‖ ≤ d →
        H (euc2ProdToEuc4 (u,w)) = Fstr (euc2ProdToEuc4 (x+w,u))) ∧
      (∀ u w : Euc 2, (a+b)/2 ≤ ‖u‖ → ‖u‖ ≤ b → ‖w‖ ≤ d →
        H (euc2ProdToEuc4 (u,w)) = G.extMap (γ u,n w)) ∧
      H '' J ⊆ Set.range G.framing ∧
      n 0 = 0 ∧ ContDiffAt ℝ ∞ n 0 ∧ Bijective (fderiv ℝ n 0) ∧
      (∃ Vn : Set (Euc 2), IsOpen Vn ∧ 0 ∈ Vn ∧ ContDiffOn ℝ ∞ n Vn) := by
  have hInj : InjOn (fun u : Euc 2 => G.extMap (γ u,0)) (Metric.closedBall 0 R) := by
    intro u hu v hv he
    have h₁ := hCore u (mem_closedBall_zero_iff.mp hu)
    have h₂ := hCore v (mem_closedBall_zero_iff.mp hv)
    have hz := hStrinj h₁.1 h₂.1 (h₁.2.symm.trans (he.trans h₂.2))
    exact congrArg Prod.snd (euc4ProdCLE.symm.injective hz)
  obtain ⟨U,hU,hUsub,hLcd,hLb,hLi,hUL⟩ :=
    cdx25B2_actual_neck_chart G hG hRR' hγcd hγS hγimm hInj
  let L : Euc4 → M := fun z => G.extMap (γ (euc4FstCLM z),euc4SndCLM z)
  let T := cdx25B2_swapArrival x
  let V := T ⁻¹' Ustr
  let F := Fstr ∘ T
  have hT := cdx25B2_swapArrival_regular x
  have hV : IsOpen V := hUstr.preimage hT.1.continuous
  have hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V :=
    hStrcd.comp hT.1.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFb (z : Euc4) (hz : z ∈ V) :
      Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    let c := chartAt Euc4 (Fstr (T z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (Fstr (T z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hd : DifferentiableAt ℝ (c ∘ Fstr) (T z) :=
      ((hc.comp _ (hStrcd.contMDiffAt (hUstr.mem_nhds hz))).contDiffAt).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((c ∘ Fstr) ∘ T) z)
    rw [fderiv_comp z hd (hT.1.differentiable (by simp) z)]
    exact (hStrbij _ hz).comp (hT.2 z)
  have hSwap (u w : Euc 2) : T (euc2ProdToEuc4 (u,w)) = euc2ProdToEuc4 (x+w,u) := by
    change euc2ProdToEuc4 (x+(euc4ToEuc2Prod (euc2ProdToEuc4 (u,w))).2,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u,w))).1) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSame (u : Euc 2) (hu : u ∈ Metric.ball 0 R) :
      euc2ProdToEuc4 (u,0) ∈ U ∧ euc2ProdToEuc4 (u,0) ∈ V ∧
      L (euc2ProdToEuc4 (u,0)) = F (euc2ProdToEuc4 (u,0)) := by
    have h := hCore u (mem_ball_zero_iff.mp hu).le
    refine ⟨hUsub ⟨(u,0),⟨Metric.ball_subset_closedBall hu,by simp⟩,rfl⟩,?_,?_⟩
    · change T (euc2ProdToEuc4 (u,0)) ∈ Ustr
      rw [hSwap,add_zero]
      exact h.1
    · change G.extMap (γ (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2) = Fstr (T (euc2ProdToEuc4 (u,0)))
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,hSwap,add_zero]
      exact h.2
  obtain ⟨χ,hχ,hχ01,hχ1,hχ0⟩ :=
    cdx25B2_radial_frame_cutoff ha (show a < (a+b)/2 by linarith)
  have hsub : Metric.closedBall (0 : Euc 2) b ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hbR
  have hχB (u : Euc 2) (hu : u ∈ Metric.closedBall 0 b) : χ u • u ∈ Metric.ball 0 R := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (hχ01 u).1]
    exact (mul_le_of_le_one_left (norm_nonneg u) (hχ01 u).2).trans_lt (mem_ball_zero_iff.mp (hsub hu))
  obtain ⟨d,J,H,n,hd,hJ,hJsub,hHcd,hHb,hHcore,hH1,hH0,hHrange,hn0,hncd,hnb,hnNear⟩ :=
    cdx25B2_relative_frame_patch hU hV hLcd hFcd hLb hFb hLi Metric.isOpen_ball (Metric.mem_ball_self (by linarith : 0 < R))
      (isCompact_closedBall _ _) hsub hSame χ hχ hχB
  refine ⟨d,J,H,n,hd,hJ,hJsub,hHcd,hHb,?_,?_,?_,?_,hn0,hncd,hnb,hnNear⟩
  · intro u hu
    rw [hHcore u (mem_closedBall_zero_iff.mpr hu)]
    change G.extMap (γ (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro u w hu hw
    rw [hH1 u (mem_closedBall_zero_iff.mpr (hu.trans hab.le)) w hw (hχ1 u hu)]
    change Fstr (T (euc2ProdToEuc4 (u,w))) = _
    rw [hSwap]
  · intro u w hu hu' hw
    rw [hH0 u (mem_closedBall_zero_iff.mpr hu') w hw (hχ0 u hu)]
    change G.extMap (γ (euc4ToEuc2Prod (euc2ProdToEuc4 (u,n w))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (u,n w))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,hq,hqeq⟩ := hHrange z hz
    let p : SphereS2 := ⟨γ (euc4FstCLM q),mem_sphere_zero_iff_norm.mpr (hγS _ (hUL q hq).1)⟩
    let w : ClosedD2 := ⟨euc4SndCLM q,mem_closedBall_zero_iff.mpr (hUL q hq).2.le⟩
    exact ⟨(p,w),(G.extMap_eq p w).symm.trans hqeq⟩

#print axioms cdx25B2_radial_frame_cutoff
#print axioms cdx25B2_neck_exact_frame_patch
end Poincare4DModern.Core
