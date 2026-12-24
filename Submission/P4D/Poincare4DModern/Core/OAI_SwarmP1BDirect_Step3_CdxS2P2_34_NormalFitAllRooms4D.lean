import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1000000 in
/-- One simultaneous normal shrinking makes a compact fitted cap obey
all room-fitting conditions in a locally finite system. The cap's
core is unchanged and the exact normal rescaling is exported, including
the pointwise outer-annulus equation needed at the cut seam. -/
theorem cdxS2P2_normal_fit_all_rooms
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hInj : Injective C.disc.framing)
    {H : Type} (U R : H → Set M) (hRo : ∀ h, IsOpen (R h))
    (hRlf : LocallyFinite R) (hUR : ∀ h, closure (U h) ⊆ R h)
    {η : ℝ} (hη : 0 < η) :
    ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ η ∧
      (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,ρ • (euc4ToEuc2Prod z).2))) ∧
      (∀ p : StandardHandle, C'.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1,ρ • p.2.1))) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      Injective C'.disc.framing ∧
      (∀ h (u : ClosedD2), C'.disc.core u ∈ U h → ∀ v : ClosedD2, C'.disc.framing (u,v) ∈ R h) := by
  classical
  let J := {h : H | (R h ∩ range C.disc.core).Nonempty}
  have hJfin : J.Finite := hRlf.finite_nonempty_inter_compact (isCompact_range C.disc.core.continuous)
  let A := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  let V (h : H) := ((discCoreMap4D C.disc ∘ fun z : Euc4 => (euc4ToEuc2Prod z).1) ⁻¹' closure (U h))ᶜ ∪
    C.disc.extMap ⁻¹' R h
  have hCoreCont : Continuous (discCoreMap4D C.disc) :=
    (C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
  have hVo (h : H) : IsOpen (V h) :=
    ((isClosed_closure.preimage (hCoreCont.comp euc4FstCLM.continuous)).isOpen_compl).union
      ((hRo h).preimage C.disc.contMDiff_extMap.continuous)
  let W := ⋂ h ∈ J, V h
  have hWo : IsOpen W := hJfin.isOpen_biInter fun h _ => hVo h
  have hAW : A ⊆ W := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hv0 : v = 0 := hv
    subst v
    apply mem_iInter₂.mpr
    intro h _
    by_cases hx : discCoreMap4D C.disc u ∈ closure (U h)
    · exact Or.inr (hUR h hx)
    · apply Or.inl
      change discCoreMap4D C.disc (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1 ∉ closure (U h)
      simpa only [euc4ToEuc2Prod_euc2ProdToEuc4] using hx
  have hAc : IsCompact A := ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  obtain ⟨δ,hδ0,hδ⟩ := hAc.exists_thickening_subset_open hWo hAW
  let ρ := min (min 1 η) (δ / 2)
  have hρ0 : 0 < ρ := lt_min (lt_min zero_lt_one hη) (half_pos hδ0)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ η := (min_le_left _ _).trans (min_le_right _ _)
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ0)
  obtain ⟨b',C',hExt,hFr,hCore,hSub⟩ := sub1BC05A_shrink_normal_smoothCap C hρ0 hρ1
  let sc (p : StandardHandle) : StandardHandle := (p.1,⟨ρ • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hρ0.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le).trans (by rw [mul_one]; exact hρ1))⟩)
  have hsc (p : StandardHandle) : C'.disc.framing p = C.disc.framing (sc p) := by
    rw [hFr,← C.disc.extMap_eq]; rfl
  refine ⟨ρ,b',C',hρ0,hρ1,hρη,hExt,hFr,hCore,hSub,?_,?_⟩
  · intro p q he
    rw [hsc,hsc] at he
    have he' := hInj he
    have hp : (sc p).1 = (sc q).1 := congrArg Prod.fst he'
    exact Prod.ext hp (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun w : StandardHandle => w.2.1) he')))
  · intro h u hu v
    have huc : C.disc.core u ∈ closure (U h) := subset_closure (hCore u ▸ hu)
    have hh : h ∈ J := ⟨_,hUR h huc,mem_range_self u⟩
    let z := euc2ProdToEuc4 (u.1,ρ • v.1)
    have hz : z ∈ Metric.thickening δ A := by
      refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1,0),⟨(u.1,0),⟨u.2,rfl⟩,rfl⟩,?_⟩
      rw [dist_eq_norm]
      have hn := norm_euc2ProdToEuc4_sub_le u.1 (ρ • v.1) u.1 0
      rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_of_nonneg hρ0.le] at hn
      exact (hn.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hρ0.le)).trans_lt hρδ
    have hzV : z ∈ V h := mem_iInter₂.mp (hδ hz) h hh
    rw [hFr]
    rcases hzV with hbad | hgood
    · have he : discCoreMap4D C.disc (euc4ToEuc2Prod z).1 ∈ closure (U h) := by
        dsimp [z]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,discCoreMap4D_eq_core]; exact huc
      exact (hbad he).elim
    · exact hgood

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_normal_fit_all_rooms
