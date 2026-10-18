import Poincare4D.Freedman.Casson.FiniteCancellation.ParentPhaseAction

/-! Exact covariance of the WHOLE literal periodic family, including
both full port faces and the circle-pasting seam. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPeriodicLocal
open GlobalPlumbingBoundaryDefs

theorem radialDifference_polarMap (q : Coordinates) (hq : q.1∈Icc (-gap) gap) :
    radialDifference (polarMap q)=q.1 := by
  have hb := closed_radii hq
  have hr : (0:ℝ)<normalRadius := by norm_num
  have h1 : ‖(polarMap q).1‖=LocalPlumbingBoundary.firstRadius normalRadius q.1 := by
    rw [polarMap,norm_smul,Real.norm_of_nonneg (hr.le.trans hb.1),Circle.norm_coe,mul_one]
  have h2 : ‖(polarMap q).2‖=LocalPlumbingBoundary.secondRadius normalRadius q.1 := by
    rw [polarMap,norm_smul,Real.norm_of_nonneg (hr.le.trans hb.2.1),Circle.norm_coe,mul_one]
  exact (congrArg₂ Sub.sub h1 h2).trans (LocalPlumbingBoundary.radius_difference _ _)

theorem physicalAction_localCoordinates (negative : Bool) (s a u v : ℝ)
    (hq : (localCoordinates negative (a,u,v)).1∈Icc (-gap) gap) :
    physicalAction negative s (polarMap (localCoordinates negative (a,u,v))) =
      polarMap (localCoordinates negative (a,u,v+s)) := by
  rw [physicalAction,radialDifference_polarMap _ hq]
  let σ := (baseHomeomorph negative (a,u)).1
  let θ := (baseHomeomorph negative (a,u)).2
  change ((Circle.exp (epsilon negative*weight σ*s) : Plane)*
        (polarMap (angleMap negative (σ,θ,v))).1,
      (Circle.exp ((1-weight σ)*s) : Plane)*(polarMap (angleMap negative (σ,θ,v))).2)=
    polarMap (angleMap negative (σ,θ,v+s))
  have he1 : θ+epsilon negative*weight σ*(v+s)=
      epsilon negative*weight σ*s+(θ+epsilon negative*weight σ*v) := by ring
  have he2 : -epsilon negative*θ+phaseConstant negative+(1-weight σ)*(v+s)=
      (1-weight σ)*s+(-epsilon negative*θ+phaseConstant negative+(1-weight σ)*v) := by ring
  simp only [polarMap,angleMap]
  rw [he1,he2]
  apply Prod.ext <;> simp only [Circle.exp_add,Circle.coe_mul,Complex.real_smul] <;> ring

theorem boundaryAction_closedArc (negative : Bool) (s : ℝ) (t : unitInterval)
    (q : BoundaryPeriodicLocal.Transverse) :
    boundaryAction negative (s,closedArcPoint negative t q)=
      closedArcPoint negative t (q.1,q.2+s) := by
  apply Subtype.ext
  change localInclusion negative
      (localAction negative s
        (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
          (physicalPoint (localCoordinates negative (longitudinal negative t,(q.1:ℝ),q.2)) _)).val)=
    localInclusion negative
      (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
        (physicalPoint (localCoordinates negative (longitudinal negative t,(q.1:ℝ),q.2+s)) _)).val
  apply congrArg (localInclusion negative)
  apply (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num)).injective
  apply Subtype.ext
  change KinkyPlumbing.closedRealization negative _ (localAction negative s _) =
    KinkyPlumbing.closedRealization negative _ _
  rw [localAction_realization]
  have hr (c : Coordinates) (hc : (localCoordinates negative c).1∈Icc (-gap) gap) :
      KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
        (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
          (physicalPoint (localCoordinates negative c) hc)).val=polarMap (localCoordinates negative c) :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)
  rw [hr,hr]
  exact physicalAction_localCoordinates negative s _ _ _
    (sigma_mem_of_between negative _ _ _ (longitudinal_mem negative t) (abs_lt.mpr q.1.property))

def shiftedTransverse (s : ℝ) (q : BoundaryPeriodicFamily.Transverse) : BoundaryPeriodicFamily.Transverse :=
  (q.1,q.2+s)

theorem boundaryAction_localFamily (negative : Bool) (s : ℝ) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) :
    boundaryAction negative (s,BoundaryPeriodicFamily.localFamily negative (t,q))=
      BoundaryPeriodicFamily.localFamily negative (t,shiftedTransverse s q) :=
  boundaryAction_closedArc negative s t (BoundaryPeriodicFamily.localTransverse q)

theorem boundaryAction_outsideFamily (negative : Bool) (s : ℝ) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) :
    boundaryAction negative (s,BoundaryPeriodicFamily.outsideFamily negative (t,q))=
      BoundaryPeriodicFamily.outsideFamily negative (t,shiftedTransverse s q) := by
  apply Subtype.ext
  change outsideInclusion negative (outsideAction s (BoundaryPeriodicFamily.outsidePoint negative t q))=
    outsideInclusion negative (BoundaryPeriodicFamily.outsidePoint negative t (shiftedTransverse s q))
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (Circle.exp s : Plane)*(normalRadius • (Circle.exp
        (BoundaryPeriodicFamily.normalAngle negative t q.1 q.2) : Plane))=
      normalRadius • (Circle.exp
        (BoundaryPeriodicFamily.normalAngle negative t q.1 (q.2+s)) : Plane)
    have he : BoundaryPeriodicFamily.normalAngle negative t q.1 (q.2+s)=
        s+BoundaryPeriodicFamily.normalAngle negative t q.1 q.2 := by
      unfold BoundaryPeriodicFamily.normalAngle
      ring
    rw [he,Circle.exp_add]
    simp only [Circle.coe_mul,Complex.real_smul]
    ring

theorem boundaryAction_periodicFamily (negative : Bool) (s : ℝ) (z : loopCircle)
    (q : BoundaryPeriodicFamily.Transverse) :
    boundaryAction negative (s,BoundaryPeriodicFamily.periodicFamily negative (z,q))=
      BoundaryPeriodicFamily.periodicFamily negative (z,shiftedTransverse s q) := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  rw [BoundaryPeriodicFamily.periodicFamily_interval,BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply]
  split_ifs
  · exact boundaryAction_localFamily negative s _ q
  · exact boundaryAction_outsideFamily negative s _ q

end Poincare4D.CassonNormalProduct
