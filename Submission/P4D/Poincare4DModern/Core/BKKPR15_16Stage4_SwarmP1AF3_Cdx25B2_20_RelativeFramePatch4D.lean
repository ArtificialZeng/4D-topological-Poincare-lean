import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_19_ActualFrameTransition4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Realize the contracted frame transition inside an actual chart.
On any compact base disk in the common core, its entire normal disk
can be chosen uniformly small, the full inner frame is literal,
and the outer frame is a base-independent normal reparametrization. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B2_relative_frame_patch
    {L F : Euc4 → M} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hLc : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U)
    (hFc : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V)
    (hLb : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z))
    (hFb : ∀ z ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hLi : InjOn L U)
    {B C : Set (Euc 2)} (hB : IsOpen B) (h0 : (0 : Euc 2) ∈ B) (hC : IsCompact C) (hCB : C ⊆ B)
    (hSame : ∀ u ∈ B, euc2ProdToEuc4 (u,0) ∈ U ∧
      euc2ProdToEuc4 (u,0) ∈ V ∧
      L (euc2ProdToEuc4 (u,0)) = F (euc2ProdToEuc4 (u,0)))
    (χ : Euc 2 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχB : ∀ u ∈ C, χ u • u ∈ B) :
    ∃ (d : ℝ) (J : Set Euc4) (H : Euc4 → M) (n : Euc 2 → Euc 2),
      0 < d ∧ IsOpen J ∧
      euc2ProdToEuc4 '' (C ×ˢ Metric.closedBall (0 : Euc 2) d) ⊆ J ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H J ∧
      (∀ z ∈ J, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z)) ∧
      (∀ u ∈ C, H (euc2ProdToEuc4 (u,0)) = L (euc2ProdToEuc4 (u,0))) ∧
      (∀ u ∈ C, ∀ w : Euc 2, ‖w‖ ≤ d → χ u = 1 →
        H (euc2ProdToEuc4 (u,w)) = F (euc2ProdToEuc4 (u,w))) ∧
      (∀ u ∈ C, ∀ w : Euc 2, ‖w‖ ≤ d → χ u = 0 →
        H (euc2ProdToEuc4 (u,w)) = L (euc2ProdToEuc4 (u,n w))) ∧
      (∀ z ∈ J, H z ∈ L '' U) ∧
      n 0 = 0 ∧ ContDiffAt ℝ ∞ n 0 ∧ Bijective (fderiv ℝ n 0) ∧
      (∃ Vn : Set (Euc 2), IsOpen Vn ∧ 0 ∈ Vn ∧ ContDiffOn ℝ ∞ n Vn) := by
  obtain ⟨τ,D,hD,hDeq,hτc,hτb,hτmap,hτfix⟩ :=
    cdx25B2_actual_frame_transition hU hV hLc hFc hLb hFb hLi
  let A : Cdx25B2FrameProduct → Cdx25B2FrameProduct := fun p => (χ p.1 • p.1,p.2)
  let Q := cdx25B2_contractFrame τ χ
  let E := euc4ProdCLE
  let J₀ : Set Euc4 := (A ∘ E) ⁻¹' D
  have hAcd : ContDiff ℝ ∞ A := ((hχ.comp contDiff_fst).smul contDiff_fst).prodMk contDiff_snd
  have hJ₀ : IsOpen J₀ := hD.preimage (hAcd.continuous.comp E.continuous)
  have hQcd : ContDiffOn ℝ ∞ Q (A ⁻¹' D) := by
    have ht : ContDiffOn ℝ ∞ (τ ∘ A) (A ⁻¹' D) :=
      hτc.comp hAcd.contDiffOn fun _ hx => hx
    have hf : ContDiffOn ℝ ∞ (fun p : Cdx25B2FrameProduct => χ p.1) (A ⁻¹' D) :=
      (hχ.comp contDiff_fst).contDiffOn
    have hs := hf.smul contDiff_fst.contDiffOn
    have hfst := contDiff_fst.comp_contDiffOn ht
    have hsnd := contDiff_snd.comp_contDiffOn ht
    exact (contDiff_fst.contDiffOn.add (hf.smul (hfst.sub hs))).prodMk hsnd
  let P : Euc4 → Euc4 := E.symm ∘ Q ∘ E
  have hPcd : ContDiffOn ℝ ∞ P J₀ :=
    E.symm.contDiff.comp_contDiffOn (hQcd.comp E.contDiff.contDiffOn fun _ h => h)
  let J₁ := J₀ ∩ P ⁻¹' U
  have hJ₁ : IsOpen J₁ := hPcd.continuousOn.isOpen_inter_preimage hJ₀ hU
  let H := L ∘ P
  have hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H J₁ :=
    hLc.comp (hPcd.mono inter_subset_left).contMDiffOn (fun _ h => h.2)
  have hCore (u : Euc 2) (hu : u ∈ C) :
      let z := euc2ProdToEuc4 (u,0)
      z ∈ J₁ ∧ P z = z ∧ Bijective (fderiv ℝ P z) := by
    intro z
    have hs := hSame (χ u • u) (hχB u hu)
    have hfix := hτfix (χ u • u,0) hs.1 hs.2.1 hs.2.2
    have hE : E z = (u,0) := euc4ToEuc2Prod_euc2ProdToEuc4 _
    have hAz : A (E z) = (χ u • u,0) := by rw [hE]
    have hz₀ : z ∈ J₀ := by change A (E z) ∈ D; rw [hAz]; exact hfix.2
    have hPz : P z = z := by
      change E.symm (Q (E z)) = z
      rw [hE]
      change E.symm (cdx25B2_contractFrame τ χ (u,0)) = z
      rw [cdx25B2_contractFrame_core τ χ u hfix.1]
      rfl
    have h := cdx25B2_contractFrame_regular u (hχ.contDiffAt)
      (hτc.contDiffAt (hD.mem_nhds hfix.2)) (hτb _ hfix.2)
      (by filter_upwards [hB.mem_nhds (hχB u hu)] with x hx
          exact (hτfix (x,0) (hSame x hx).1 (hSame x hx).2.1 (hSame x hx).2.2).1)
    have hfd : HasFDerivAt P
        ((E.symm : Cdx25B2FrameProduct →L[ℝ] Euc4).comp
          ((fderiv ℝ Q (u,0)).comp (E : Euc4 →L[ℝ] Cdx25B2FrameProduct))) z := by
      have hQd : HasFDerivAt Q (fderiv ℝ Q (u,0)) (E z) := by
        rw [hE]
        exact (h.1.differentiableAt (by simp)).hasFDerivAt
      exact E.symm.hasFDerivAt.comp z (hQd.comp z E.hasFDerivAt)
    have hPU : P z ∈ U := by rw [hPz]; exact (hSame u (hCB hu)).1
    refine ⟨⟨hz₀,hPU⟩,hPz,?_⟩
    rw [hfd.fderiv]
    exact E.symm.bijective.comp (h.2.comp E.bijective)
  have hHb (u : Euc 2) (hu : u ∈ C) : let z := euc2ProdToEuc4 (u,0)
      Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z) := by
    intro z
    obtain ⟨hz,hPz,hPb⟩ := hCore u hu
    let c := chartAt Euc4 (L (P z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (L (P z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hd : DifferentiableAt ℝ (c ∘ L) (P z) :=
      ((hc.comp _ (hLc.contMDiffAt (hU.mem_nhds hz.2))).contDiffAt).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((c ∘ L) ∘ P) z)
    rw [fderiv_comp z hd ((hPcd.contDiffAt (hJ₀.mem_nhds hz.1)).differentiableAt (by simp))]
    exact (hLb _ hz.2).comp hPb
  let T := euc2ProdToEuc4 '' (C ×ˢ ({0} : Set (Euc 2)))
  have hT : IsCompact T := (hC.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hTsub : T ⊆ J₁ := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hw0 : w = 0 := hw
    subst w
    exact (hCore u hu).1
  have hTbij : ∀ z ∈ T, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z) := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hw0 : w = 0 := hw
    subst w
    exact hHb u hu
  have hLoc (z : T) : ∃ W : Set Euc4, IsOpen W ∧ z.1 ∈ W ∧ W ⊆ J₁ ∧
      ∀ w ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (H w) ∘ H) w) :=
    exists_open_bij_fderiv_mfld hJ₁ hHcd (hTsub z.2) (hTbij _ z.2)
  choose W hWo hWmem hWsub hWbij using hLoc
  let J := ⋃ z : T, W z
  have hJ : IsOpen J := isOpen_iUnion hWo
  have hJT : T ⊆ J := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hWmem _⟩
  have hJJ : J ⊆ J₁ := iUnion_subset hWsub
  obtain ⟨δ,hδ,hδsub⟩ := hT.exists_thickening_subset_open hJ hJT
  let d := δ/2
  have hd : 0 < d := half_pos hδ
  have hSub : euc2ProdToEuc4 '' (C ×ˢ Metric.closedBall (0 : Euc 2) d) ⊆ J := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    apply hδsub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,0),⟨(u,0),⟨hu,by simp⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hl := norm_euc2ProdToEuc4_sub_le u w u 0
    rw [sub_self,norm_zero,zero_add,sub_zero] at hl
    exact hl.trans_lt ((mem_closedBall_zero_iff.mp hw).trans_lt (half_lt_self hδ))
  refine ⟨d,J,H,fun w => (τ (0,w)).2,hd,hJ,hSub,hHcd.mono hJJ,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨q,hq⟩ := mem_iUnion.mp hz
    exact hWbij q z hq
  · intro u hu
    change L (P (euc2ProdToEuc4 (u,0))) = _
    rw [(hCore u hu).2.1]
  · intro u hu w hw hχ1
    have hzS : euc2ProdToEuc4 (u,w) ∈ euc2ProdToEuc4 '' (C ×ˢ Metric.closedBall (0 : Euc 2) d) :=
      ⟨(u,w),⟨hu,mem_closedBall_zero_iff.mpr hw⟩,rfl⟩
    have hzJ : euc2ProdToEuc4 (u,w) ∈ J := hSub hzS
    have hz : euc2ProdToEuc4 (u,w) ∈ J₁ := hJJ hzJ
    have hAz : (u,w) ∈ D := by
      have h := hz.1
      change A (E (euc2ProdToEuc4 (u,w))) ∈ D at h
      rw [show E (euc2ProdToEuc4 (u,w)) = (u,w) from euc4ToEuc2Prod_euc2ProdToEuc4 _] at h
      simpa [A,hχ1] using h
    change L (E.symm (Q (E (euc2ProdToEuc4 (u,w))))) = F _
    rw [show E (euc2ProdToEuc4 (u,w)) = (u,w) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
    change L (E.symm (cdx25B2_contractFrame τ χ (u,w))) = _
    rw [cdx25B2_contractFrame_one τ χ (u,w) hχ1]
    exact (hτmap _ hAz).2
  · intro u hu w hw hχ0
    change L (E.symm (Q (E (euc2ProdToEuc4 (u,w))))) = _
    rw [show E (euc2ProdToEuc4 (u,w)) = (u,w) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
    change L (E.symm (cdx25B2_contractFrame τ χ (u,w))) = _
    rw [cdx25B2_contractFrame_zero τ χ (u,w) hχ0]
    rfl
  · intro z hz
    exact ⟨P z,(hJJ hz).2,rfl⟩
  · have hzero := hSame 0 h0
    have hτ0 := hτfix (0,0) hzero.1 hzero.2.1 hzero.2.2
    let i : Euc 2 →L[ℝ] Cdx25B2FrameProduct :=
      (0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))
    let g := ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)
    have hτat := hτc.contDiffAt (hD.mem_nhds hτ0.2)
    have hn : ContDiffAt ℝ ∞ (fun w : Euc 2 => (τ (0,w)).2) 0 :=
      g.contDiff.contDiffAt.comp _ (hτat.comp _ i.contDiff.contDiffAt)
    have hf : HasFDerivAt (fun w : Euc 2 => (τ (0,w)).2)
        (g.comp ((fderiv ℝ τ (0,0)).comp i)) 0 :=
      g.hasFDerivAt.comp _ ((hτat.differentiableAt (by simp)).hasFDerivAt.comp _ i.hasFDerivAt)
    have hTang : ∀ a : Euc 2, fderiv ℝ τ (0,0) (a,0) = (a,0) :=
      cdx25B2_transition_tangent (hτat.differentiableAt (by simp)) (by
        filter_upwards [hB.mem_nhds h0] with u hu
        exact (hτfix (u,0) (hSame u hu).1 (hSame u hu).2.1 (hSame u hu).2.2).1)
    have hni : Injective (fderiv ℝ (fun w : Euc 2 => (τ (0,w)).2) 0) := by
      rw [hf.fderiv]
      exact cdx25B2_transition_normal_inj _ (hτb _ hτ0.2).1 hTang
    refine ⟨?_,hn,⟨hni,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hni⟩,?_⟩
    · exact congrArg Prod.snd hτ0.1
    · refine ⟨i ⁻¹' D,hD.preimage i.continuous,hτ0.2,?_⟩
      exact g.contDiff.comp_contDiffOn (hτc.comp i.contDiff.contDiffOn fun _ h => h)

#print axioms cdx25B2_relative_frame_patch
end Poincare4DModern.Core
