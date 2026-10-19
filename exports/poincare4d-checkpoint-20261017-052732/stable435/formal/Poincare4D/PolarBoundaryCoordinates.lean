import Poincare4D.CollarBoundaryCoordinates

/-! Whole polar edge coordinates retain exactly the unglued physical faces. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAttachmentBoundary
open Set Metric Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualAttachmentEdge PlumbingCorner
open LocalPlumbingInwardCollar (zeroTime)

theorem outerCorner_mem_boundary_iff (c : Bool) (u v : ℝ) (q : OuterCornerSource) :
    outerCornerMap c u v q ∈ boundarySet c ↔ (q.1.1:ℝ)=0 ∨ (q.2.1:ℝ)=0 := by
  rw [outerCornerMap,Function.comp_apply,outsideInclusion_mem_iff]
  change ¬(‖((outerCornerOutside u v q).1:Plane)‖<3 ∧
    ‖((outerCornerOutside u v q).2:Plane)‖<normalRadius) ↔ _
  rw [outerCornerOutside_norm_base,outerCornerOutside_norm_normal]
  have hy := q.1.1.2.1
  have hx := q.2.1.2.1
  constructor
  · intro h
    by_cases hz : (q.1.1:ℝ)=0
    · exact Or.inl hz
    · have hp : 0<(q.1.1:ℝ) := lt_of_le_of_ne hy (Ne.symm hz)
      exact Or.inr (le_antisymm (le_of_not_gt (fun hlt => h ⟨by linarith,by linarith⟩)) hx)
  · rintro (hy|hx)
    · rw [hy]; simp
    · rw [hx]; simp

theorem outerCorner_mem_removed_iff (c : Bool) (u v : ℝ) (q : OuterCornerSource) :
    outerCornerMap c u v q ∈ removedChild c ↔ (q.1.1:ℝ)=0 ∧ 0<(q.2.1:ℝ) := by
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨a₀,hq,ha₀⟩ := lift_child_trace c u v a q he
    rw [←hq]
    have hh : ‖((polarMark u v a₀).2:Plane)‖<normalRadius := ha₀.symm ▸ ha
    have hd := normal_deficit_polarMark u v a₀
    exact ⟨rfl,by change 0<(a₀.2.1:ℝ); rw [←hd]; exact sub_pos.mpr hh⟩
  · rintro ⟨hy,hx⟩
    let a : PolarTrace := (q.1.2,q.2)
    have hq : cornerTrace a=q := by
      apply Prod.ext
      · exact Prod.ext (Subtype.ext hy.symm) rfl
      · rfl
    refine ⟨polarMark u v a,?_,?_⟩
    · change ‖((polarMark u v a).2:Plane)‖<normalRadius
      have hd := normal_deficit_polarMark u v a
      exact sub_pos.mp (by rw [hd]; exact hx)
    · exact (outerCorner_trace c u v a).symm.trans (congrArg (outerCornerMap c u v) hq)

theorem outerCorner_mem_kept_iff (c : Bool) (u v : ℝ) (q : OuterCornerSource) :
    outerCornerMap c u v q ∈ keptChild c ↔ (q.2.1:ℝ)=0 := by
  rw [keptChild,mem_sdiff,outerCorner_mem_boundary_iff,outerCorner_mem_removed_iff]
  have hx := q.2.1.2.1
  constructor
  · rintro ⟨hy|hz,h⟩
    · exact le_antisymm (le_of_not_gt (fun hlt => h ⟨hy,hlt⟩)) hx
    · exact hz
  · intro hz
    exact ⟨Or.inr hz,fun h => by simpa [hz] using h.2⟩

theorem smallParent_mem_boundary_iff (p : Bool) (u v : ℝ) (q : SmallParentSource p u v) :
    smallParentCoordinates p u v q ∈ boundarySet p ↔ (q.1.2:ℝ)=0 :=
  parentCoordinates_mem_boundary_iff p _

theorem smallParent_mem_removed_iff (p : Bool) (u v : ℝ) (q : SmallParentSource p u v) :
    smallParentCoordinates p u v q ∈ removedParent p ↔
      (q.1.2:ℝ)=0 ∧ 0<parentDeficit p u v q.1 := by
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨a₀,hq,ha₀⟩ := lift_parent_trace p u v a q he
    rw [←hq]
    have hh : ‖((polarMark u v a₀).2:Plane)‖<normalRadius := ha₀.symm ▸ ha
    have hd := normal_deficit_polarMark u v a₀
    exact ⟨rfl,by change 0<(a₀.2.1:ℝ); rw [←hd]; exact sub_pos.mpr hh⟩
  · rintro ⟨ht,hx⟩
    let a₀ : PolarTrace := ((parentRaw p u v q.1).1,
      (⟨parentDeficit p u v q.1,hx.le,q.2⟩,(parentRaw p u v q.1).2.2))
    have hq : smallParentTrace p u v a₀ = q := by
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        rfl
      · exact Subtype.ext ht.symm
    refine ⟨polarMark u v a₀,?_,?_⟩
    · change ‖((polarMark u v a₀).2:Plane)‖<normalRadius
      have hd := normal_deficit_polarMark u v a₀
      exact sub_pos.mp (by rw [hd]; exact hx)
    · exact (smallParentCoordinates_trace p u v a₀).symm.trans
        (congrArg (smallParentCoordinates p u v) hq)

theorem smallParent_mem_kept_iff (p : Bool) (u v : ℝ) (q : SmallParentSource p u v) :
    smallParentCoordinates p u v q ∈ keptParent p ↔
      parentDeficit p u v q.1 ≤ 0 ∧ (q.1.2:ℝ)=0 := by
  rw [keptParent,mem_sdiff,smallParent_mem_boundary_iff,smallParent_mem_removed_iff]
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨le_of_not_gt (fun hx => h ⟨ht,hx⟩),ht⟩
  · rintro ⟨hx,ht⟩
    exact ⟨ht,fun h => (not_lt_of_ge hx) h.2⟩
end Poincare4D.ActualAttachmentBoundary
