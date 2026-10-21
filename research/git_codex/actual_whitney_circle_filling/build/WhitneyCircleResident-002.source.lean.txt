import WhitneyCircleFilling

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.ActualWhitneyCircle

/-- Actual upper and lower semicircles in the first plane of real four-space. -/
def fourSpaceArcPair : CleanArcPair (ℂ × ℂ) where
  left := ⟨fun t => (⟨2*(t : ℝ)-1,Real.sqrt (1-(2*(t : ℝ)-1)^2)⟩,0),by
    apply Continuous.prodMk _ continuous_const
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((show Continuous (fun t : unitInterval => 2*(t : ℝ)-1) by fun_prop).prodMk
        (show Continuous (fun t : unitInterval => Real.sqrt (1-(2*(t : ℝ)-1)^2)) by fun_prop))⟩
  right := ⟨fun t => (⟨2*(t : ℝ)-1,-Real.sqrt (1-(2*(t : ℝ)-1)^2)⟩,0),by
    apply Continuous.prodMk _ continuous_const
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((show Continuous (fun t : unitInterval => 2*(t : ℝ)-1) by fun_prop).prodMk
        (show Continuous (fun t : unitInterval => -Real.sqrt (1-(2*(t : ℝ)-1)^2)) by fun_prop))⟩
  left_injective := by
    intro s t h
    have he := congrArg (fun z : ℂ × ℂ => z.1.re) h
    apply Subtype.ext
    change 2*(s : ℝ)-1 = 2*(t : ℝ)-1 at he
    linarith
  right_injective := by
    intro s t h
    have he := congrArg (fun z : ℂ × ℂ => z.1.re) h
    apply Subtype.ext
    change 2*(s : ℝ)-1 = 2*(t : ℝ)-1 at he
    linarith
  start := by norm_num
  finish := by norm_num
  cross := by
    intro s t h
    have hre := congrArg (fun z : ℂ × ℂ => z.1.re) h
    have heq : s = t := by
      apply Subtype.ext
      change 2*(s : ℝ)-1 = 2*(t : ℝ)-1 at hre
      linarith
    subst t
    have him := congrArg (fun z : ℂ × ℂ => z.1.im) h
    change Real.sqrt (1-(2*(s : ℝ)-1)^2) = -Real.sqrt (1-(2*(s : ℝ)-1)^2) at him
    have hn : 0 ≤ 1-(2*(s : ℝ)-1)^2 := by nlinarith [s.property.1,s.property.2]
    have hz : Real.sqrt (1-(2*(s : ℝ)-1)^2) = 0 := by linarith
    have hr : 1-(2*(s : ℝ)-1)^2 = 0 := by
      have hs := Real.sq_sqrt hn
      rw [hz] at hs
      nlinarith
    have hf : (s : ℝ)*((s : ℝ)-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hf with hs|hs
    · have hzero : s = 0 := Subtype.ext hs
      exact Or.inl ⟨hzero,hzero⟩
    · have hone : s = 1 := Subtype.ext (by change (s : ℝ) = 1; linarith)
      exact Or.inr ⟨hone,hone⟩

/-- The circle-and-filling target has a genuine four-dimensional instance,
without any assumed disk, embedding or framing-success certificate. -/
theorem actual_fourSpace_circle_filling :
    IsClosedEmbedding (circleMap fourSpaceArcPair) ∧
    ∃ D : C(ClosedDisk,ℂ × ℂ),
      ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩ =
        circleMap fourSpaceArcPair z :=
  ⟨circleMap_isClosedEmbedding fourSpaceArcPair,circleMap_exists_disk fourSpaceArcPair⟩

/-- A zero-turning normalized boundary section does extend. -/
theorem constant_boundary_frame_extends (z : Circle) :
    BoundaryFrameExtends (ContinuousMap.const Circle z) :=
  ⟨ContinuousMap.const ClosedDisk z,fun _ => rfl⟩

end Poincare4D.ActualWhitneyCircle
