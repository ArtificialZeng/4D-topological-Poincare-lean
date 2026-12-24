import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_03_TwoSheetDoublePoints4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SeamCollarAndGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Two local compactness operations needed by the V2 sphere output:
(1) injective thickening of an embedded outer-half core;
(2) uniform transverse-width choice on a compact arrival cylinder. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B2_exists_thin_half_inj
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hInj : InjOn C.disc.core {u : ClosedD2 | 1/2 ≤ ‖(u : Euc 2)‖}) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧
      InjOn C.disc.extMap
        {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ μ} := by
  let A : Set (Euc 2) := {u | 1/2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  let T := euc2ProdToEuc4 '' (A ×ˢ {(0 : Euc 2)})
  have hA : IsCompact A := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun _ h => mem_closedBall_zero_iff.mpr h.2)
  have hT : IsCompact T := (hA.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨U,hU,hUsub,hBij⟩ := C.exists_open_bij_fderiv
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hv0 : v = 0 := hv
    subst v
    exact hUsub (by simp [euc4ToEuc2Prod_euc2ProdToEuc4,hu.2])
  have hTinj : InjOn C.disc.extMap T := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ _ ⟨⟨u',v'⟩,⟨hu',hv'⟩,rfl⟩ he
    have hv0 : v = 0 := hv
    have hv'0 : v' = 0 := hv'
    subst v; subst v'
    let x : ClosedD2 := ⟨u,mem_closedBall_zero_iff.mpr hu.2⟩
    let y : ClosedD2 := ⟨u',mem_closedBall_zero_iff.mpr hu'.2⟩
    have hxy : C.disc.core x = C.disc.core y := by
      rw [← discCoreMap4D_eq_core C.disc x,← discCoreMap4D_eq_core C.disc y]
      exact he
    have h := hInj (show x ∈ _ from hu.1) (show y ∈ _ from hu'.1) hxy
    exact congrArg (fun z : ClosedD2 => euc2ProdToEuc4 (z.1,0)) h
  obtain ⟨δ,hδ,_,hTi⟩ :=
    r2b_injOn_open_nhds_of_compact hU hT hTU C.disc.contMDiff_extMap.contMDiffOn hBij hTinj
  let μ := min 1 (δ/2)
  have hμ : 0 < μ := lt_min zero_lt_one (half_pos hδ)
  have hμδ : μ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨μ,hμ,min_le_left _ _,hTi.mono ?_⟩
  intro z hz
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,0),
    ⟨(u,0),⟨⟨hz.1,hz.2.1⟩,rfl⟩,rfl⟩,?_⟩
  rw [dist_eq_norm,← euc2ProdToEuc4_euc4ToEuc2Prod z]
  change ‖euc2ProdToEuc4 (u,v)-euc2ProdToEuc4 (u,0)‖ < δ
  have h := norm_euc2ProdToEuc4_sub_le u v u 0
  rw [sub_self,norm_zero,zero_add,sub_zero] at h
  exact h.trans_lt (hz.2.2.trans_lt hμδ)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
/-- A compact center fiber of any continuous chart contained in an open
room has a uniform positive horizontal width, independently of angle
and of the radial coordinate in the full closed normal disk. -/
theorem cdx25B2_arrival_room
    {F : Euc4 → M} {U : Set Euc4} {W : Set M} (hU : IsOpen U) (hW : IsOpen W)
    (hF : ContinuousOn F U) (x : Euc 2) (R : ℝ)
    (hCenter : ∀ v : Euc 2, ‖v‖ ≤ R →
      euc2ProdToEuc4 (x,v) ∈ U ∧ F (euc2ProdToEuc4 (x,v)) ∈ W)
    {a : ℝ} (ha : 0 < a) :
    ∃ ρ : ℝ, 0 < ρ ∧ 2*ρ < a ∧
      euc2ProdToEuc4 '' (Metric.closedBall x ρ ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆ U ∧
      F '' (euc2ProdToEuc4 '' (Metric.closedBall x ρ ×ˢ Metric.closedBall (0 : Euc 2) R)) ⊆ W := by
  let C := euc2ProdToEuc4 '' ({x} ×ˢ Metric.closedBall (0 : Euc 2) R)
  have hC : IsCompact C := (isCompact_singleton.prod (isCompact_closedBall _ _)).image
    euc2ProdToEuc4CLM.continuous
  let V := U ∩ F ⁻¹' W
  have hV : IsOpen V := hF.isOpen_inter_preimage hU hW
  have hCV : C ⊆ V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have he : u = x := hu
    subst u
    exact hCenter v (mem_closedBall_zero_iff.mp hv)
  obtain ⟨δ,hδ,hδsub⟩ := hC.exists_thickening_subset_open hV hCV
  let ρ := min (a/4) (δ/2)
  have hρ : 0 < ρ := lt_min (by positivity) (half_pos hδ)
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hρa : 2*ρ < a := by have h := min_le_left (a/4) (δ/2); dsimp [ρ]; linarith
  have hSub : euc2ProdToEuc4 '' (Metric.closedBall x ρ ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆ V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    apply hδsub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (x,v),⟨(x,v),⟨rfl,hv⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hd := norm_euc2ProdToEuc4_sub_le u v x v
    rw [sub_self,norm_zero,add_zero] at hd
    exact hd.trans_lt ((by simpa only [Metric.mem_closedBall,dist_eq_norm] using hu : ‖u-x‖ ≤ ρ).trans_lt hρδ)
  exact ⟨ρ,hρ,hρa,hSub.trans inter_subset_left,by rintro _ ⟨z,hz,rfl⟩; exact (hSub hz).2⟩

#print axioms cdx25B2_exists_thin_half_inj
#print axioms cdx25B2_arrival_room
end Poincare4DModern.Core
