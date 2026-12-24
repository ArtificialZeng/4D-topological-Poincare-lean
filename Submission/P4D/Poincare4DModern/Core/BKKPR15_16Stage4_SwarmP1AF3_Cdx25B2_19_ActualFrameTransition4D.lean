import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_18_RelativeFrameContraction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Derive a regular Euclidean frame transition from two actual
manifold charts agreeing on the compact zero section. This is the
transition to which the relative frame contraction applies. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Two regular charts with a common core have a genuine, smooth,
regular change of coordinates on the intersection of their rooms.
The equality is about the full chart, not just its core. -/
theorem cdx25B2_actual_frame_transition
    {L F : Euc4 → M} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hLc : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L U)
    (hFc : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F V)
    (hLb : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (L z) ∘ L) z))
    (hFb : ∀ z ∈ V, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hLi : InjOn L U) :
    ∃ (τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct) (J : Set Cdx25B2FrameProduct),
      IsOpen J ∧
      J = euc4ProdCLE.symm ⁻¹' (V ∩ F ⁻¹' (L '' U)) ∧
      ContDiffOn ℝ ∞ τ J ∧
      (∀ p ∈ J, Bijective (fderiv ℝ τ p)) ∧
      (∀ p ∈ J, euc2ProdToEuc4 (τ p) ∈ U ∧
        L (euc2ProdToEuc4 (τ p)) = F (euc2ProdToEuc4 p)) ∧
      (∀ p : Cdx25B2FrameProduct, euc2ProdToEuc4 p ∈ U →
        euc2ProdToEuc4 p ∈ V → L (euc2ProdToEuc4 p) = F (euc2ProdToEuc4 p) →
        τ p = p ∧ p ∈ J) := by
  obtain ⟨I,hImg,hIc,hLeft,hRight⟩ := s31s_exists_open_localInv hU hLc hLb hLi
  let A := V ∩ F ⁻¹' (L '' U)
  have hA : IsOpen A := hFc.continuousOn.isOpen_inter_preimage hV hImg
  let T := I ∘ F
  have hTc : ContDiffOn ℝ ∞ T A :=
    contMDiffOn_iff_contDiffOn.mp (hIc.comp (hFc.mono inter_subset_left) fun _ hp => hp.2)
  have hTU (z : Euc4) (hz : z ∈ A) : T z ∈ U := by
    obtain ⟨w,hw,he⟩ := hz.2
    change I (F z) ∈ U
    rw [← he,hLeft w hw]
    exact hw
  have hLT (z : Euc4) (hz : z ∈ A) : L (T z) = F z := hRight _ hz.2
  have hTb (z : Euc4) (hz : z ∈ A) : Bijective (fderiv ℝ T z) := by
    let c := chartAt Euc4 (F z)
    have hLval : L (T z) = F z := hLT z hz
    have hLcd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L (T z) :=
      hLc.contMDiffAt (hU.mem_nhds (hTU z hz))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (L (T z)) := by
      rw [hLval]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hd : DifferentiableAt ℝ (c ∘ L) (T z) :=
      ((hc.comp _ hLcd).contDiffAt).differentiableAt (by simp)
    have he : (c ∘ F) =ᶠ[𝓝 z] ((c ∘ L) ∘ T) := by
      filter_upwards [hA.mem_nhds hz] with q hq
      exact congrArg c (hLT q hq).symm
    have hchain : fderiv ℝ (c ∘ F) z = (fderiv ℝ (c ∘ L) (T z)).comp (fderiv ℝ T z) := by
      rw [he.fderiv_eq,fderiv_comp z hd ((hTc.contDiffAt (hA.mem_nhds hz)).differentiableAt (by simp))]
    have hinj : Injective (fderiv ℝ T z) := by
      intro a b hab
      apply (hFb z hz.1).1
      change fderiv ℝ (c ∘ F) z a = fderiv ℝ (c ∘ F) z b
      rw [hchain]
      simp only [ContinuousLinearMap.comp_apply,hab]
    exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let τ : Cdx25B2FrameProduct → Cdx25B2FrameProduct := euc4ProdCLE ∘ T ∘ euc4ProdCLE.symm
  let J : Set Cdx25B2FrameProduct := euc4ProdCLE.symm ⁻¹' A
  have hJ : IsOpen J := hA.preimage euc4ProdCLE.symm.continuous
  have hτ : ContDiffOn ℝ ∞ τ J := euc4ProdCLE.contDiff.comp_contDiffOn
    (hTc.comp euc4ProdCLE.symm.contDiff.contDiffOn fun _ h => h)
  refine ⟨τ,J,hJ,rfl,hτ,?_,?_,?_⟩
  · intro p hp
    have hTd := (hTc.contDiffAt (hA.mem_nhds (show euc4ProdCLE.symm p ∈ A from hp))).differentiableAt (by simp)
    have hfd : HasFDerivAt τ
        ((euc4ProdCLE : Euc4 →L[ℝ] Cdx25B2FrameProduct).comp
          ((fderiv ℝ T (euc4ProdCLE.symm p)).comp
            (euc4ProdCLE.symm : Cdx25B2FrameProduct →L[ℝ] Euc4))) p :=
      euc4ProdCLE.hasFDerivAt.comp p (hTd.hasFDerivAt.comp p euc4ProdCLE.symm.hasFDerivAt)
    rw [hfd.fderiv]
    exact euc4ProdCLE.bijective.comp ((hTb _ hp).comp euc4ProdCLE.symm.bijective)
  · intro p hp
    change euc4ProdCLE.symm (euc4ProdCLE (T (euc4ProdCLE.symm p))) ∈ U ∧
      L (euc4ProdCLE.symm (euc4ProdCLE (T (euc4ProdCLE.symm p)))) = F (euc4ProdCLE.symm p)
    rw [euc4ProdCLE.symm_apply_apply]
    exact ⟨hTU _ hp,hLT _ hp⟩
  · intro p hpU hpV hEq
    have hEq' : T (euc4ProdCLE.symm p) = euc4ProdCLE.symm p := by
      change I (F (euc2ProdToEuc4 p)) = euc2ProdToEuc4 p
      rw [← hEq,hLeft _ hpU]
    refine ⟨?_,⟨hpV,_,hpU,hEq⟩⟩
    change euc4ProdCLE (T (euc4ProdCLE.symm p)) = p
    rw [hEq',euc4ProdCLE.apply_symm_apply]

#print axioms cdx25B2_actual_frame_transition
end Poincare4DModern.Core
