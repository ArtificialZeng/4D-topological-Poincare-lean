import Poincare4D.CutGeneratorFold

/-! The whole closed generator tube cut along the actual co-core disk.
Its parameter cylinder is genuinely closed embedded in the cut-open parent. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Poincare4D.CutGeneratorLift
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open ActualParentKirbyBridge BoundaryPeriodicFamily

abbrev NormalDisk (negative : Bool) := closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)

def cutTube (negative : Bool) : C(I × NormalDisk negative,CutSpace negative) :=
  (cutFamily negative).comp
    ⟨fun p => (p.1,ExplicitPeriodicTube.transverseCoordinates
      (ExplicitPeriodicTube.radius_lt_width negative) p.2),
      continuous_fst.prodMk ((ExplicitPeriodicTube.continuous_transverseCoordinates
        (ExplicitPeriodicTube.radius_lt_width negative)).comp continuous_snd)⟩

theorem fold_cutTube (negative : Bool) (t : I) (w : NormalDisk negative) :
    fold negative (cutTube negative (t,w)) =
      (ExplicitPeriodicTube.tube negative ((((3/4+(t:ℝ)):ℝ):loopCircle),w) : Space negative) := by
  rw [ExplicitPeriodicTube.tube_apply]
  exact fold_cutFamily negative t _

theorem cutTube_zero (negative : Bool) (w : NormalDisk negative) :
    cutTube negative (0,w) = cutCocore negative false (tubeCutDisk negative w) :=
  cutFamily_zero negative _

theorem cutTube_one (negative : Bool) (w : NormalDisk negative) :
    cutTube negative (1,w) = cutCocore negative true (tubeCutDisk negative w) :=
  cutFamily_one negative _

private theorem interval_coe_eq (t s : I) (h : ((t:ℝ):loopCircle) = ((s:ℝ):loopCircle)) :
    t=s ∨ (t=0 ∧ s=1) ∨ (t=1 ∧ s=0) := by
  by_cases ht : t=1
  · subst t
    by_cases hs : s=1
    · exact Or.inl hs.symm
    · have h0 : ((s:ℝ):loopCircle) = ((0:ℝ):loopCircle) := by
        simpa only [Icc.coe_one,AddCircle.coe_period,AddCircle.coe_zero] using h.symm
      have hs0 : (s:ℝ)=0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=(0:ℝ))
        ⟨s.2.1,by simpa using lt_of_le_of_ne s.2.2 (fun he => hs (Subtype.ext he))⟩
        (by norm_num)).mp h0
      exact Or.inr (Or.inr ⟨rfl,Subtype.ext hs0⟩)
  · by_cases hs : s=1
    · subst s
      have h0 : ((t:ℝ):loopCircle) = ((0:ℝ):loopCircle) := by
        simpa only [Icc.coe_one,AddCircle.coe_period,AddCircle.coe_zero] using h
      have ht0 : (t:ℝ)=0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=(0:ℝ))
        ⟨t.2.1,by simpa using lt_of_le_of_ne t.2.2 (fun he => ht (Subtype.ext he))⟩
        (by norm_num)).mp h0
      exact Or.inr (Or.inl ⟨Subtype.ext ht0,rfl⟩)
    · exact Or.inl (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=(0:ℝ))
        ⟨t.2.1,by simpa using lt_of_le_of_ne t.2.2 (fun he => ht (Subtype.ext he))⟩
        ⟨s.2.1,by simpa using lt_of_le_of_ne s.2.2 (fun he => hs (Subtype.ext he))⟩).mp h))

theorem injective_cutTube (negative : Bool) : Function.Injective (cutTube negative) := by
  rintro ⟨t,w⟩ ⟨s,v⟩ h
  have he : ExplicitPeriodicTube.tube negative ((((3/4+(t:ℝ)):ℝ):loopCircle),w) =
      ExplicitPeriodicTube.tube negative ((((3/4+(s:ℝ)):ℝ):loopCircle),v) := by
    apply Subtype.ext
    rw [←fold_cutTube,←fold_cutTube]
    exact congrArg (fold negative) h
  have hp := (ExplicitPeriodicTube.isClosedEmbedding_tube negative).injective he
  have hw : w=v := congrArg Prod.snd hp
  subst v
  have hts : ((t:ℝ):loopCircle) = ((s:ℝ):loopCircle) := by
    have hh := congrArg Prod.fst hp
    simp only [AddCircle.coe_add] at hh
    exact add_left_cancel hh
  rcases interval_coe_eq t s hts with ht | ⟨ht,hs⟩ | ⟨ht,hs⟩
  · exact Prod.ext ht rfl
  · subst t; subst s
    rw [cutTube_zero,cutTube_one] at h
    exact False.elim ((Set.disjoint_left.mp (disjoint_cutCocore negative))
      ⟨tubeCutDisk negative w,rfl⟩ ⟨tubeCutDisk negative w,h.symm⟩)
  · subst t; subst s
    rw [cutTube_zero,cutTube_one] at h
    exact False.elim ((Set.disjoint_left.mp (disjoint_cutCocore negative))
      ⟨tubeCutDisk negative w,rfl⟩ ⟨tubeCutDisk negative w,h⟩)

theorem isClosedEmbedding_cutTube (negative : Bool) : IsClosedEmbedding (cutTube negative) :=
  (cutTube negative).continuous.isClosedEmbedding (injective_cutTube negative)


theorem fold_cutTube_mem_cutSet_iff (negative : Bool) (t : I) (w : NormalDisk negative) :
    fold negative (cutTube negative (t,w)) ∈ cutSet negative ↔ t=0 ∨ t=1 := by
  rw [fold_cutTube,tube_mem_cutSet_iff]
  constructor
  · intro h
    have ht : ((t:ℝ):loopCircle) = ((0:ℝ):loopCircle) := by
      apply add_left_cancel (a:=((3/4:ℝ):loopCircle))
      simpa only [AddCircle.coe_add,AddCircle.coe_zero,add_zero] using h
    rcases interval_coe_eq t 0 ht with he | ⟨he,_⟩ | ⟨he,_⟩
    · exact Or.inl he
    · exact Or.inl he
    · exact Or.inr he
  · rintro (rfl|rfl)
    · norm_num [crossingTime]
    · change ((3/4+1:ℝ):loopCircle)=((3/4:ℝ):loopCircle)
      exact AddCircle.coe_add_period _ _

/-- Only the two whole endpoint disks meet either co-core copy. -/
theorem cutTube_mem_cutCocore_iff (negative b : Bool) (t : I) (w : NormalDisk negative) :
    cutTube negative (t,w) ∈ range (cutCocore negative b) ↔ t=(if b then 1 else 0) := by
  constructor
  · rintro ⟨p,hp⟩
    have hm : fold negative (cutTube negative (t,w)) ∈ cutSet negative := by
      rw [←hp,fold_cutCocore]
      exact ⟨p,rfl⟩
    rcases (fold_cutTube_mem_cutSet_iff negative t w).mp hm with ht | ht
    · subst t
      cases b
      · rfl
      · exfalso
        rw [cutTube_zero] at hp
        exact (Set.disjoint_left.mp (disjoint_cutCocore negative))
          ⟨tubeCutDisk negative w,rfl⟩ ⟨p,hp⟩
    · subst t
      cases b
      · exfalso
        rw [cutTube_one] at hp
        exact (Set.disjoint_left.mp (disjoint_cutCocore negative))
          ⟨p,hp⟩ ⟨tubeCutDisk negative w,rfl⟩
      · rfl
  · intro ht
    subst t
    cases b
    · exact ⟨tubeCutDisk negative w,(cutTube_zero negative w).symm⟩
    · exact ⟨tubeCutDisk negative w,(cutTube_one negative w).symm⟩

theorem cutTube_intersection_cutCocore (negative b : Bool) :
    range (cutTube negative) ∩ range (cutCocore negative b) =
      range (fun w : NormalDisk negative => cutCocore negative b (tubeCutDisk negative w)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t,w⟩,rfl⟩,hm⟩
    have ht := (cutTube_mem_cutCocore_iff negative b t w).mp hm
    subst t
    refine ⟨w,?_⟩
    cases b
    · exact (cutTube_zero negative w).symm
    · exact (cutTube_one negative w).symm
  · rintro ⟨w,rfl⟩
    refine ⟨?_,⟨tubeCutDisk negative w,rfl⟩⟩
    cases b
    · exact ⟨(0,w),cutTube_zero negative w⟩
    · exact ⟨(1,w),cutTube_one negative w⟩

end Poincare4D.CutGeneratorLift
