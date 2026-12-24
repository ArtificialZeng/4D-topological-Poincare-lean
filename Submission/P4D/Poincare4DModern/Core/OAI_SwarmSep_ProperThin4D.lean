import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Proper normal thinning relative to a closed-body boundary.
The clean working open set need not contain the attachment: only the
interior core and a full open-base outer collar must lie there. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- If a smooth cap has its interior core in an open set and its full
outer open-base collar already lies in that open set, a normal thinning
puts the entire open-base frame there, without changing any core map,
normal attaching parameter, or self-intersection sign. Unlike the
whole-cap thinning theorem, this does not require the boundary itself
to lie in the given open set. -/
theorem SmoothCap4D.sep_thinProperIntoOpen
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V)
    (hCore : ∀ u : ClosedD2, (u : Euc2) ∈ OpenD2 → C.disc.core u ∈ V)
    (r_col : ℝ) (hrcol : r_col < 1)
    (hCollar : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → C.disc.framing p ∈ V) :
    ∃ D : SmoothCap4D b,
      range D.disc.framing ⊆ range C.disc.framing ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      discCoreMap4D D.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
      ∃ R : ℝ, R < 1 ∧ ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = C.disc.framing p := by
  let R : ℝ := max (1/2) r_col
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) hrcol
  let L : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R ×ˢ {(0 : Euc2)})
  have hLc : IsCompact L :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLV : L ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hv0 : v = 0 := hv
    subst v
    have hnorm : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp hu
    let a : ClosedD2 := ⟨u,mem_closedBall_zero_iff.mpr (hnorm.trans hR1.le)⟩
    change C.disc.extMap (handleToEuc4 (a,⟨0,mem_closedBall_self zero_le_one⟩)) ∈ V
    rw [C.disc.extMap_eq]
    exact hCore a (mem_ball_zero_iff.mpr (hnorm.trans_lt hR1))
  obtain ⟨η,hη,hηL⟩ := hLc.exists_thickening_subset_open
    (hVo.preimage C.disc.contMDiff_extMap.continuous) hLV
  let ρ := min 1 (η/2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let D := C.thinNormal hρ0 hρ1 hR0 hR1
  refine ⟨D,C.thinNormal_range_subset hρ0 hρ1 hR0 hR1,?_ ,?_,
    C.thinNormal_core_eq hρ0 hρ1 hR0 hR1,(1+R)/2,by linarith,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R
    · change (C.thinNormal hρ0 hρ1 hR0 hR1).disc.framing p ∈ V
      rw [C.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hpr]
      apply hηL
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1,0),
        ⟨(p.1.1,0),⟨mem_closedBall_zero_iff.mpr hpr,rfl⟩,rfl⟩,?_⟩
      rw [dist_eq_norm]
      unfold scaleV4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hρ0] at h
      have hρle : ρ ≤ η/2 := min_le_right _ _
      nlinarith only [h,hρle,hρ0,mem_closedBall_zero_iff.mp p.2.2,hη]
    · let s : ℝ := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1,⟨s • p.2.1,by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      change C.disc.framing q ∈ V
      exact hCollar q ((le_max_right _ _).trans (le_of_not_ge hpr)) hp
  · funext u
    change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u,0))) = _
    rw [thinNormalMap4D_core]
    rfl
  · intro p hp
    rw [← D.disc.extMap_eq p,← C.disc.extMap_eq p]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) = _
    rw [thinNormalMap4D_eq_id_of_ge hR1 (by
      simpa [handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] using hp)]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothCap4D.sep_thinProperIntoOpen
