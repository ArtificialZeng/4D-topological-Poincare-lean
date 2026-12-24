import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves

set_option maxSynthPendingDepth 3

noncomputable section


/-! A cap with compact core and entire attaching region in an open
neighborhood admits an arbitrarily thin regular framed representative
in that neighborhood, with unchanged global core map and exact collar.
This supplies the thickening step after genuine core separation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem SmoothCap4D.exists_thinning_into_open
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V)
    (hV : range C.disc.core ∪ range b.map ⊆ V) :
    ∃ C' : SmoothCap4D b, range C'.disc.framing ⊆ V ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      ∃ r : ℝ, r < 1 ∧ ∀ p : StandardHandle, r ≤ ‖(p.1 : Euc2)‖ →
        C'.disc.framing p = C.disc.framing p := by
  let A : Set Euc4 := euc2ProdToEuc4 ''
    ((ClosedD2 ×ˢ {(0 : Euc2)}) ∪ (sphere (0 : Euc2) 1 ×ˢ ClosedD2))
  have hAc : IsCompact A := (((isCompact_closedBall _ _).prod isCompact_singleton).union
    ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  have hAV : A ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u,v⟩,h,rfl⟩
    rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have he : v = 0 := hv
      subst v
      exact hV (Or.inl ⟨⟨u,hu⟩,(C.disc.extMap_eq
        (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩)).symm⟩)
    · let p : attachingRegion := ⟨(⟨u,sphere_subset_closedBall hu⟩,⟨v,hv⟩),hu⟩
      exact hV (Or.inr ⟨p,((C.disc.extMap_eq p.1).trans (C.disc.agrees_boundary p)).symm⟩)
  obtain ⟨η,hη,hηA⟩ := hAc.exists_thickening_subset_open
    (hVo.preimage C.disc.contMDiff_extMap.continuous) hAV
  let r : ℝ := max (1/2) (1-η/2)
  let ρ : ℝ := min 1 (η/2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let C' := C.thinNormal hρ0 hρ1 hr0 hr1
  have hnear (p : StandardHandle) : thinNormalMap4D ρ r (handleToEuc4 p) ∈ thickening η A := by
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ r
    · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by
        simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1,0),
        ⟨(p.1.1,0),Or.inl ⟨p.1.2,rfl⟩,rfl⟩,?_⟩
      rw [dist_eq_norm]
      unfold scaleV4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hρ0] at h
      have hρle : ρ ≤ η/2 := min_le_right _ _
      nlinarith only [h,hρle,hρ0,mem_closedBall_zero_iff.mp p.2.2,hη]
    · push Not at hp
      have hp0 : 0 < ‖(p.1 : Euc2)‖ := hr0.trans hp
      let u : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • p.1.1
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_eq_abs,abs_inv,abs_of_pos hp0,inv_mul_cancel₀ hp0.ne']
      have hdist : ‖(p.1 : Euc2) - u‖ = 1 - ‖(p.1 : Euc2)‖ := by
        have he : p.1.1 - u = (‖(p.1 : Euc2)‖ - 1) • u := by
          dsimp only [u]
          rw [sub_smul,one_smul,smul_smul,mul_inv_cancel₀ hp0.ne',one_smul]
        rw [he,norm_smul,Real.norm_eq_abs,hu,mul_one,
          abs_of_nonpos (by linarith only [mem_closedBall_zero_iff.mp p.1.2])]
        ring
      let s := thinNormalScale ρ r ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsv : ‖s • p.2.1‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0]
        nlinarith only [hs0,hs1,mem_closedBall_zero_iff.mp p.2.2]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,s • p.2.1),
        ⟨(u,s • p.2.1),Or.inr ⟨mem_sphere_zero_iff_norm.mpr hu,
          mem_closedBall_zero_iff.mpr hsv⟩,rfl⟩,?_⟩
      rw [dist_eq_norm]
      unfold thinNormalMap4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change ‖euc2ProdToEuc4 (p.1.1,s • p.2.1) - euc2ProdToEuc4 (u,s • p.2.1)‖ < η
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (s • p.2.1) u (s • p.2.1)
      rw [sub_self,norm_zero,add_zero,hdist] at h
      have hrle : 1-η/2 ≤ r := le_max_right _ _
      linarith
  refine ⟨C',?_,C.thinNormal_range_subset hρ0 hρ1 hr0 hr1,
    C.thinNormal_open_subset hρ0 hρ1 hr0 hr1,?_, C.thinNormal_core_eq hρ0 hρ1 hr0 hr1,
    (1+r)/2,by linarith,?_⟩
  · rintro _ ⟨p,rfl⟩
    rw [← C'.disc.extMap_eq p]
    exact hηA (hnear p)
  · funext u
    change C.disc.extMap (thinNormalMap4D ρ r (euc2ProdToEuc4 (u,0))) =
      C.disc.extMap (euc2ProdToEuc4 (u,0))
    rw [thinNormalMap4D_core]
  · intro p hp
    rw [← C'.disc.extMap_eq p,← C.disc.extMap_eq p]
    change C.disc.extMap (thinNormalMap4D ρ r (handleToEuc4 p)) = _
    rw [thinNormalMap4D_eq_id_of_ge hr1 (by simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]

/-- Whole-family normal thinning after pairwise disjointness of the
core plus its entire attaching region. No finiteness assumption on
the index type: local finiteness of the old framings suffices. -/
theorem exists_separated_caps_of_coreBoundary_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {I : Type} (b : I → FramedDiskBoundary M K)
    (C : ∀ i, SmoothCap4D (b i))
    (hLF : LocallyFinite fun i => range (C i).disc.framing)
    (hDisj : Pairwise fun i j => Disjoint
      (range (C i).disc.core ∪ range (b i).map)
      (range (C j).disc.core ∪ range (b j).map)) :
    ∃ E : ∀ i, SmoothCap4D (b i),
      Pairwise (fun i j => Disjoint (range (E i).disc.framing) (range (E j).disc.framing)) ∧
      LocallyFinite (fun i => range (E i).disc.framing) ∧
      (∀ i, range (E i).disc.framing ⊆ range (C i).disc.framing) ∧
      (∀ i, (E i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ i, discCoreMap4D (E i).disc = discCoreMap4D (C i).disc) ∧
      (∀ i u, (E i).disc.core u = (C i).disc.core u) := by
  let A (i : I) := range (C i).disc.core ∪ range (b i).map
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hAc (i : I) : IsCompact (A i) := (isCompact_range (C i).disc.core.continuous).union
    (isCompact_range (b i).isEmbedding.continuous)
  have hAold (i : I) : A i ⊆ range (C i).disc.framing := by
    rintro _ (⟨u,rfl⟩ | ⟨p,rfl⟩)
    · exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩
    · exact ⟨p.1,(C i).disc.agrees_boundary p⟩
  obtain ⟨V,hVo,hVA,hclPair,_,_,_,_⟩ :=
    exists_locallyFinite_disjoint_controlled_thickenings
      (r := fun _ : M => (0 : HalfLine)) continuous_const
      (K := ∅) isClosed_empty A hAc (fun _ => disjoint_empty _) hDisj
      (hLF.subset hAold) (fun _ => 1) (fun _ => zero_lt_one)
  choose E hEV hEold hEopen hEglobal hEcore _ using
    fun i => (C i).exists_thinning_into_open (hVo i) (hVA i)
  exact ⟨E,fun i j hij => (hclPair hij).mono
    ((hEV i).trans subset_closure) ((hEV j).trans subset_closure),
    hLF.subset hEold,hEold,hEopen,hEglobal,hEcore⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.exists_thinning_into_open
#print axioms Poincare4DModern.Core.exists_separated_caps_of_coreBoundary_disjoint
