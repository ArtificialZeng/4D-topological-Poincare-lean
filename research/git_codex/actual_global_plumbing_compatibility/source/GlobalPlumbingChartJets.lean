import GlobalPlumbingMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingCompatibility
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- The computed triangular jet is exactly the actual global native jet
expressed in this actual branch chart. No prescribed matrix is an input. -/
theorem branch_chart_jet (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    (hs : d x∈c.source) (haxis : c (d x)=(0,0)) :
    (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from mfderiv JFour ICoord c (d x)).comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (x,0)) = B.change.Lambda.toContinuousLinearMap := by
  let D := (chartMDifferentiable c).mfderiv hs
  have htarget : (0:Ambient)∈c.target := by
    change (0,0)∈c.target
    rw [←haxis]
    exact c.map_source hs
  have hT0 : B.change.Lambda (0,0)=(0,0) := triangular_axis B.change 0
  have hc : MDifferentiableAt ICoord JFour c.symm (B.change.Lambda (0,0)) := by
    rw [hT0]
    exact c.symm.mdifferentiableAt (by simp) htarget
  have hinv : (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour c.symm (c (d x)))=D.symm.toContinuousLinearMap := rfl
  rw [haxis] at hinv
  have hchain := mfderiv_comp (0,0) hc B.change.Lambda.mdifferentiableAt
  have hpoint := mfderiv_congr_point (I:=ICoord) (I':=JFour) (f:=c.symm) hT0
  have hlin : (show Ambient →L[ℝ] Ambient from
      mfderiv ICoord ICoord B.change.Lambda (0,0))=B.change.Lambda.toContinuousLinearMap :=
    B.change.Lambda.mfderiv_eq
  have hcomp : (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv ICoord JFour (c.symm ∘ B.change.Lambda) (0,0))=
      D.symm.toContinuousLinearMap.comp B.change.Lambda.toContinuousLinearMap :=
    hchain.trans (congrArg₂
      (fun (A : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4)) (B : Ambient →L[ℝ] Ambient) => A.comp B)
      (hpoint.trans hinv) hlin)
  apply ContinuousLinearMap.ext
  intro p
  have hnative := congrArg
    (fun A : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => A p) B.native_full_jet
  change (mfderiv ICoord JFour (c.symm ∘ B.change.Lambda) (0,0)) p=
    (mfderiv (IPlane.prod IPlane) JFour F.H (x,0)) p at hnative
  have hlocal := congrArg (fun A : Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) => A p) hcomp
  change D ((mfderiv (IPlane.prod IPlane) JFour F.H (x,0)) p)=B.change.Lambda p
  have hvec : (mfderiv (IPlane.prod IPlane) JFour F.H (x,0)) p=
      D.symm (B.change.Lambda p) := hnative.symm.trans hlocal
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => D v) hvec).trans
    (D.apply_symm_apply _)

/-- The vertical coordinate block really IS the computed shear plus invertible
normal block; it is not a freely prescribed GL matrix. -/
theorem branch_vertical_blocks (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    (hs : d x∈c.source) (haxis : c (d x)=(0,0)) (w : ℂ) :
    (mfderiv JFour ICoord c (d x))
      ((mfderiv (IPlane.prod IPlane) JFour F.H (x,0)) (0,w))=
      (B.change.A w,B.change.B w) := by
  have h := congrArg (fun A : Ambient →L[ℝ] Ambient => A (0,w))
    (branch_chart_jet F x c B hs haxis)
  change _=B.change.Lambda (0,w) at h
  exact h.trans ((B.change.formula 0 w).trans (by congr 1 <;> simp only [zero_add]))

/-- Both SAME P charts, with the right chart explicitly swapped to put the
right original source axis FIRST. No swap of the original d is performed. -/
theorem both_actual_chart_jets (P : IsolatedDoublePointPacket d S)
    (J : PlumbingJetData d S P) (i : P.representatives) :
    ((show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (P.normal_form i).chart (d i.val.val.1)).comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour J.free.H (i.val.val.1,0))=
      (J.left i).change.Lambda.toContinuousLinearMap) ∧
    ((show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord (swappedChart (P.normal_form i).chart) (d i.val.val.2)).comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour J.free.H (i.val.val.2,0))=
      (J.right i).change.Lambda.toContinuousLinearMap) := by
  let C := P.normal_form i
  have hz : (0:ℂ)∈ball 0 C.radius := mem_ball_self C.radius_pos
  have hsL : d i.val.val.1∈C.chart.source := by simpa only [add_zero] using C.left_mem 0 hz
  have haL : C.chart (d i.val.val.1)=(0,0) := by simpa only [add_zero] using C.left_axis 0 hz
  have hsR : d i.val.val.2∈(swappedChart C.chart).source :=
    mem_swappedChart_source C.chart (by simpa only [add_zero] using C.right_mem 0 hz)
  have haR : swappedChart C.chart (d i.val.val.2)=(0,0) := by
    change (C.chart (d i.val.val.2)).swap=(0,0)
    have hh : C.chart (d i.val.val.2)=(0,0) := by simpa only [add_zero] using C.right_axis 0 hz
    rw [hh]
    rfl
  exact ⟨branch_chart_jet J.free _ C.chart (J.left i) hsL haL,
    branch_chart_jet J.free _ (swappedChart C.chart) (J.right i) hsR haR⟩

end Poincare4D.ActualGlobalPlumbingCompatibility
