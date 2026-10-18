import Poincare4D.HalfRoofBoundary

/-! Whole-boundary recognition for the same cut-ball homeomorphism and
original fold, proved on all actual quotient representatives. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutFoldBoundaryHomeomorph
open Set Metric Topology unitInterval
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs GlobalPlumbingInterior
open ActualParentKirbyBridge ParentHalfOutsideCollar

theorem cutBall_mem_sphere_iff_gauge (negative : Bool) (p : CutSpace negative) :
    (CutParentBall.homeomorph negative p : CutParentBall.E4) ∈ sphere 0 1 ↔
      ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.cutCrossHomeomorph negative p) = 1 := by
  rw [mem_sphere_zero_iff_norm,CutParentBall.homeomorph_apply,
    ClosedCrossBall.norm_radialMap (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ (1:ℝ))]

theorem cutLocal_boundary_iff (negative : Bool) (p : LocalPatch negative) :
    (CutParentBall.homeomorph negative (cutLocal negative p) : CutParentBall.E4) ∈ sphere 0 1 ↔
      fold negative (cutLocal negative p) ∈ boundarySet negative := by
  let v := KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius) p
  have hp : v ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius :=
    (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius) p).property
  have ha : ‖v.1‖ ≤ portRadius := by
    rcases hp with h | h
    · exact h.1
    · exact h.1.trans (by norm_num : normalRadius ≤ portRadius)
  have hb : ‖v.2‖ ≤ portRadius := by
    rcases hp with h | h
    · exact h.2.trans (by norm_num : normalRadius ≤ portRadius)
    · exact h.2
  have hg : ClosedCrossBall.crossGauge normalRadius 1 v < 1 ↔
      ‖v.1‖ < normalRadius ∨ ‖v.2‖ < normalRadius := by
    have ha1 := ha.trans_lt (by norm_num : portRadius < (1:ℝ))
    have hb1 := hb.trans_lt (by norm_num : portRadius < (1:ℝ))
    simp only [ClosedCrossBall.crossGauge,div_one,min_lt_iff,max_lt_iff,
      div_lt_iff₀ (by norm_num : 0 < normalRadius),one_mul]
    simp only [ha1,hb1,true_and,and_true,or_comm]
  have hle : ClosedCrossBall.crossGauge normalRadius 1 v ≤ 1 :=
    (ClosedCrossBall.mem_closedCrossSet_iff (by norm_num : 0 < normalRadius)
      (by norm_num : normalRadius ≤ (1:ℝ)) v).mp
      (CutParentCross.localMap negative p).property
  rw [cutBall_mem_sphere_iff_gauge,CutParentCross.cutCrossHomeomorph_local,
    fold_local,GlobalPlumbingBoundaryDefs.localInclusion_mem_iff]
  change ClosedCrossBall.crossGauge normalRadius 1 v = 1 ↔
    ¬ (‖v.1‖ < normalRadius ∨ ‖v.2‖ < normalRadius)
  rw [eq_iff_le_not_lt,and_iff_right hle,hg]

theorem gauge_straightArm (p : CutParentCross.Arm) :
    ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.straightArm p) =
      max ((1+3*(p.2:ℝ))/4) (‖(p.1.2:Plane)‖/normalRadius) := by
  have hA : ‖(CutParentCross.straightArm p).1‖ ≤ 1 := CutParentCross.straightArm_first_upper p
  have hB : ‖(CutParentCross.straightArm p).2‖/normalRadius ≤ 1 :=
    (div_le_one (by norm_num : 0 < normalRadius)).mpr (CutParentCross.norm_straightArm_second p)
  have hC : 1 ≤ ‖(CutParentCross.straightArm p).1‖/normalRadius :=
    (le_div_iff₀ (by norm_num : 0 < normalRadius)).mpr (by
      simpa only [one_mul] using
        ((by norm_num : normalRadius ≤ portRadius).trans (CutParentCross.straightArm_first_lower p)))
  rw [ClosedCrossBall.crossGauge,div_one,div_one,
    min_eq_left ((max_le hA hB).trans (hC.trans (le_max_left _ _))),
    CutParentCross.norm_straightArm_first]
  rfl

theorem gauge_arm_eq_one_iff (negative b : Bool) (p : CutParentCross.Arm) :
    ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.armMap negative ⟨b,p⟩) = 1 ↔
      p.2 = 1 ∨ ‖(p.1.2:Plane)‖ = normalRadius := by
  have he : ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.armMap negative ⟨b,p⟩) =
      max ((1+3*(p.2:ℝ))/4) (‖(p.1.2:Plane)‖/normalRadius) := by
    cases b
    · exact gauge_straightArm p
    · exact (ClosedCrossBall.crossGauge_signedSwap _ _ _ _).trans (gauge_straightArm p)
  rw [he]
  have hA : (1+3*(p.2:ℝ))/4 ≤ 1 := by linarith [p.2.property.2]
  have hB : ‖(p.1.2:Plane)‖/normalRadius ≤ 1 :=
    (div_le_one (by norm_num : 0 < normalRadius)).mpr (mem_closedBall_zero_iff.mp p.1.2.property)
  constructor
  · intro h
    rcases le_total ((1+3*(p.2:ℝ))/4) (‖(p.1.2:Plane)‖/normalRadius) with hc | hc
    · rw [max_eq_right hc] at h
      exact Or.inr ((div_eq_one_iff_eq (by norm_num : normalRadius ≠ 0)).mp h)
    · rw [max_eq_left hc] at h
      left
      apply Subtype.ext
      change (p.2:ℝ) = 1
      linarith
  · rintro (h|h)
    · rw [h]
      norm_num
      exact hB
    · rw [h,div_self (by norm_num : normalRadius ≠ 0),max_eq_right hA]

theorem outside_boundary_iff (p : Outside) :
    p ∈ outsideBoundary ↔ ‖(p.1:Plane)‖ = 3 ∨ ‖(p.2:Plane)‖ = normalRadius := by
  have hA := mem_closedBall_zero_iff.mp p.1.property.1
  have hB := mem_closedBall_zero_iff.mp p.2.property
  change ¬ (‖(p.1:Plane)‖ < 3 ∧ ‖(p.2:Plane)‖ < normalRadius) ↔ _
  constructor
  · intro h
    by_cases hA' : ‖(p.1:Plane)‖ = 3
    · exact Or.inl hA'
    · right
      have hB' := le_of_not_gt (fun hB' => h ⟨lt_of_le_of_ne hA hA',hB'⟩)
      exact le_antisymm hB hB'
  · rintro (h|h) ⟨hA',hB'⟩
    · exact (ne_of_lt hA') h
    · exact (ne_of_lt hB') h

theorem cutCollar_boundary_iff (negative b : Bool) (p : CutParentCross.Arm)
    (hoff : fold negative (cutLower negative ⟨b,halfCollarHomeomorph b p⟩) ∉ cutSet negative) :
    (CutParentBall.homeomorph negative (cutLower negative ⟨b,halfCollarHomeomorph b p⟩) :
      CutParentBall.E4) ∈ sphere 0 1 ↔
      fold negative (cutLower negative ⟨b,halfCollarHomeomorph b p⟩) ∈ boundarySet negative := by
  have hre : (((halfCollarHomeomorph b p).val.1:Plane)).re ≠ 0 := by
    intro h
    exact hoff ((outsideInclusion_mem_cutSet_iff negative _).mpr h)
  rw [cutBall_mem_sphere_iff_gauge,CutParentCross.cutCrossHomeomorph_collar]
  change ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.armMap negative ⟨b,p⟩) = 1 ↔ _
  rw [gauge_arm_eq_one_iff,fold_lower,GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff,
    outside_boundary_iff]
  rw [halfCollar_time_one_iff_outer b p.1.1 p.1.2 p.2 hre]
  rfl

/-- The complete original quotient is checked by local or half-outside
representatives; no restriction to the generator family is made. -/
theorem cutBall_boundary_iff (negative : Bool) (p : CutSpace negative)
    (hoff : fold negative p ∉ cutSet negative) :
    (CutParentBall.homeomorph negative p : CutParentBall.E4) ∈ sphere 0 1 ↔
      fold negative p ∈ boundarySet negative := by
  induction p using Quot.ind with
  | mk q =>
    cases q with
    | inl q => exact cutLocal_boundary_iff negative q
    | inr q =>
      rcases q with ⟨b,q⟩
      have he : q = halfCollarHomeomorph b ((halfCollarHomeomorph b).symm q) :=
        ((halfCollarHomeomorph b).apply_symm_apply q).symm
      change (CutParentBall.homeomorph negative (cutLower negative ⟨b,q⟩) : CutParentBall.E4) ∈
        sphere 0 1 ↔ fold negative (cutLower negative ⟨b,q⟩) ∈ boundarySet negative
      rw [he] at hoff ⊢
      exact cutCollar_boundary_iff negative b _ hoff

end Poincare4D.CutFoldBoundaryHomeomorph
