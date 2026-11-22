import R10FClosedDesignR42
import IdealStepThree

noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace Poincare4D.R10F.R42

open IdealDesign IdealHandleModel ActualAlphaDesign

theorem closedRim_nonempty (S : CantorTreeCode) : (closedRim S).Nonempty := by
  let A : Set (ℂ × ℂ) := ({(4 : ℂ)} : Set ℂ) ×ˢ ball (0 : ℂ) 4
  have hA : A ⊆ Subtype.val '' designCarrier S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 4 at hx
    subst x
    let z : Handle := ⟨(4,y), by norm_num, mem_ball_zero_iff.mp hy⟩
    have hz : z ∈ protectedCollar := by
      change (7/2 : ℝ) ≤ ‖(4 : ℂ)‖
      norm_num
    exact ⟨z,protected_mem_carrier S hz,rfl⟩
  have hz : ((4,4) : ℂ × ℂ) ∈ closure A := by
    dsimp [A]
    rw [closure_prod_eq, closure_singleton, closure_ball _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact ⟨rfl, mem_closedBall_zero_iff.mpr (by norm_num)⟩
  exact ⟨⟨(4,4),closure_mono hA hz⟩, by change ‖(4 : ℂ)‖ = 4; norm_num⟩

theorem openRepresentative_dense (S : CantorTreeCode) :
    DenseRange (openRepresentative (S := S)) := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z,⟨b,hb,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp a.property ε hε
  let q : designCarrier S := ⟨b,hb⟩
  exact ⟨openRepresentative q, mem_range_self q, hd⟩

theorem includeDesign_dense (S : CantorTreeCode) : DenseRange (includeDesign S) := by
  intro z
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
  change closedProjection S a ∈ closure (range (includeDesign S))
  apply closure_mono
      (show closedProjection S '' range (openRepresentative (S := S)) ⊆ range (includeDesign S) by
        rintro _ ⟨_,⟨b,rfl⟩,rfl⟩
        exact ⟨designProjection S b, includeDesign_reads S b⟩)
  exact (image_closure_subset_closure_image (closedProjection S).continuous)
    ⟨a,openRepresentative_dense S a,rfl⟩

theorem closedProjection_rim_saturated (S : CantorTreeCode) (hP : IsPathDesign (pathDesignOf S))
    {a b : ClosedCarrier S} (h : closedProjection S a = closedProjection S b) :
    a ∈ closedRim S ↔ b ∈ closedRim S := by
  have hh : Relation.EqvGen (closedDesignWhGen S) a b := Quotient.exact h
  clear h
  induction hh with
  | rel a b hab =>
    obtain ⟨X,Y,hxy,hx,hy⟩ := hab
    change ‖a.val.2‖ = 4 ↔ ‖b.val.2‖ = 4
    rw [hx,hy,closedDesignChart_rim_iff,closedDesignChart_rim_iff,same_height hP hxy]
  | refl _ => rfl
  | symm _ _ _ hh => exact hh.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

end Poincare4D.R10F.R42
