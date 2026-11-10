import ComplementExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance
noncomputable section
set_option autoImplicit false
namespace Poincare4D.HandleMajorantRestriction
open Set Topology Metric
open Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel

theorem relativeRepair_holds : RelativeRepairStatement := by
  intro X Y mX mY q hp hq A hA hi hcomp η hη hηpos
  classical
  have hsat := singleton_locus_saturated q A hi
  obtain ⟨himg,_⟩ := complement_saturated q hq.surjective A hsat
  have hclosed : IsClosed (q '' A) := hp.isClosedMap A hA
  have hgauge : ∃ δ : ↥Aᶜ → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
      (∀ x, δ x ≤ η x) ∧ ∀ x : ↥Aᶜ, ∀ a ∈ A, δ x ≤ dist (q x) (q a) / 2 := by
    by_cases hn : (q '' A).Nonempty
    · let δ : ↥Aᶜ → ℝ := fun x => min (η x) (infDist (q x) (q '' A) / 2)
      refine ⟨δ, (hη.comp continuous_subtype_val).min
        (((continuous_infDist_pt _).comp (hp.continuous.comp continuous_subtype_val)).div_const 2),?_,?_,?_⟩
      · intro x
        apply lt_min (hηpos x)
        have hnot : q x ∉ q '' A := by
          intro hh
          exact x.2 ((Set.ext_iff.1 hsat _).1 hh)
        exact div_pos ((hclosed.notMem_iff_infDist_pos hn).1 hnot) (by norm_num)
      · exact fun _ => min_le_left _ _
      · intro x a ha
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right
          (infDist_le_dist_of_mem ⟨a,ha,rfl⟩) (by norm_num))
    · refine ⟨fun x => η x,hη.comp continuous_subtype_val,fun x => hηpos x,fun _ => le_rfl,?_⟩
      intro x a ha
      exact False.elim (hn ⟨q a,a,ha,rfl⟩)
  obtain ⟨δ,hδ,hδpos,hδη,hδdist⟩ := hgauge
  obtain ⟨h,he,_⟩ := hcomp δ hδ hδpos
  obtain ⟨H,hH,hHA⟩ := complementExtension_holds q hp.continuous hp.isClosedMap hq.surjective A hA hi h
    (fun x a ha => (he x).le.trans (hδdist x a ha))
  refine ⟨H,?_,hHA⟩
  intro x
  by_cases hx : x ∈ A
  · rw [hHA x hx,dist_self]
    exact hηpos x
  · rw [hH ⟨x,hx⟩]
    exact (he ⟨x,hx⟩).trans_le (hδη ⟨x,hx⟩)
end Poincare4D.HandleMajorantRestriction
