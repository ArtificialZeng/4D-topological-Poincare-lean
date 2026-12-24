import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_16_PunctureSheetTransport4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Construction of the actual vertical attaching boundary and conversion
of a regular local puncture map into a global smooth cap, with exact
germs. The choice of normal width is uniform on the entire arrival disk. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
theorem cdx25B2_exact_puncture_boundary
    {K : Set M} {F : Euc4 → M} {W : Set M} {V : Set Euc4}
    (hV : IsOpen V) (hW : IsOpen W)
    (hF : ContinuousOn F V) (hInj : InjOn F V)
    (hWK : Disjoint W K) (x : Euc 2) {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hCenter : ∀ v : Euc 2, ‖v‖ ≤ R →
      euc2ProdToEuc4 (x,v) ∈ V ∧ F (euc2ProdToEuc4 (x,v)) ∈ W) :
    ∃ (ρ : ℝ) (b : FramedDiskBoundary M K),
      0 < ρ ∧ 2*ρ < a ∧
      (∀ q : attachingRegion, b.map q =
        F (euc2ProdToEuc4 (x+ρ • q.1.2.1,R • q.1.1.1))) ∧
      euc2ProdToEuc4 '' (Metric.closedBall x ρ ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆ V ∧
      F '' (euc2ProdToEuc4 '' (Metric.closedBall x ρ ×ˢ Metric.closedBall (0 : Euc 2) R)) ⊆ W := by
  obtain ⟨ρ,hρ,hρa,hSub,hImg⟩ := cdx25B2_arrival_room hV hW hF x R hCenter ha
  let T : attachingRegion → Euc4 := fun q =>
    euc2ProdToEuc4 (x+ρ • q.1.2.1,R • q.1.1.1)
  have hT : ∀ q : attachingRegion,
      T q ∈ euc2ProdToEuc4 '' (Metric.closedBall x ρ ×ˢ Metric.closedBall (0 : Euc 2) R) := by
    intro q
    refine ⟨_,⟨?_,?_⟩,rfl⟩
    · rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp q.1.2.2)
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hR.le,
        mem_sphere_zero_iff_norm.mp q.2,mul_one]
  have hTc : Continuous T := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_const.add (((continuous_subtype_val.comp continuous_snd).comp
      continuous_subtype_val).const_smul ρ)).prodMk
      (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).const_smul R))
  have hTi : Injective T := by
    intro u v he
    have hp := euc4ProdCLE.symm.injective he
    have hs : x+ρ • u.1.2.1 = x+ρ • v.1.2.1 := congrArg Prod.fst hp
    have ht : R • u.1.1.1 = R • v.1.1.1 := congrArg Prod.snd hp
    exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective _ hR.ne' ht))
      (Subtype.ext (smul_right_injective _ hρ.ne' (add_left_cancel hs))))
  have hFT : Continuous (F ∘ T) :=
    hF.comp_continuous hTc (fun q => hSub (hT q))
  have hFTi : Injective (F ∘ T) :=
    fun u v he => hTi (hInj (hSub (hT u)) (hSub (hT v)) he)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere.preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b : FramedDiskBoundary M K := {
    map := F ∘ T
    isEmbedding := (hFT.isClosedEmbedding hFTi).isEmbedding
    disjoint_obstacle := hWK.mono_left (by
      rintro _ ⟨q,rfl⟩
      exact hImg ⟨_,hT q,rfl⟩) }
  exact ⟨ρ,b,hρ,hρa,fun _ => rfl,hSub,hImg⟩

/-- Globalize a regular local puncture map while retaining its full
framing and derivative germs, without reconstructing the core using
a generic approximation. -/
theorem cdx25B2_cap_of_puncture_map
    {K : Set M} (b : FramedDiskBoundary M K) (F : Euc4 → M) {U : Set Euc4}
    (hU : IsOpen U) (hSub : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U)
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hbij : ∀ p : StandardHandle, Bijective
      (fderiv ℝ (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) (handleToEuc4 p)))
    (hB : ∀ q : attachingRegion, F (handleToEuc4 q.1) = b.map q)
    (hK : Disjoint (Set.range (F ∘ handleToEuc4)) K)
    (hOpen : Disjoint ((F ∘ handleToEuc4) '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Set.range b.map)) :
    ∃ D : SmoothCap4D b,
      (∀ p : StandardHandle, D.disc.extMap =ᶠ[𝓝 (handleToEuc4 p)] F) ∧
      (∀ p : StandardHandle, D.disc.framing p = F (handleToEuc4 p)) := by
  obtain ⟨E,hEcd,hEev,hEeq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hU hSub hcd
  have hEbij (p : StandardHandle) :
      Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    rw [hEeq p]
    have hev := (hEev (handleToEuc4 p) ⟨p,mem_univ _,rfl⟩).fun_comp
      (chartAt Euc4 (F (handleToEuc4 p)))
    rw [hev.fderiv_eq]
    exact hbij p
  have hH : Continuous handleToEuc4 := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  let D : SmoothCap4D b := {
    disc := {
      framing := ⟨E ∘ handleToEuc4,hEcd.continuous.comp hH⟩
      agrees_boundary := fun p => (hEeq p.1).trans (hB p)
      disjoint_K := hK.mono_left (by rintro _ ⟨p,rfl⟩; exact ⟨p,(hEeq p).symm⟩)
      locally_injective := locally_injective_of_bij_fderiv_disc hEcd hEbij
      extMap := E
      contMDiff_extMap := hEcd
      extMap_eq := fun _ => rfl }
    bij_fderiv := hEbij
    open_disj_bdy := hOpen.mono_left (by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨p,hp,(hEeq p).symm⟩) }
  exact ⟨D,fun p => hEev _ ⟨p,mem_univ _,rfl⟩,hEeq⟩

#print axioms cdx25B2_exact_puncture_boundary
#print axioms cdx25B2_cap_of_puncture_map
end Poincare4DModern.Core
