import Poincare4D.CutParentBall

/-! The complete cut generator tube lies on the Euclidean boundary sphere
under the same actual cut-parent ball homeomorphism.  Both outside arcs
and both local arcs retain the entire transverse parameter. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutTubeBoundary
open Set Metric Topology ContinuousMap unitInterval
open GlobalSelfPlumbing KinkyPlumbing ActualParentKirbyBridge
open CutGeneratorLift BoundaryPeriodicFamily

/-- In the actual extended crossing, two coordinates of norm at least the
short radius force a boundary point. -/
theorem crossGauge_eq_one_of_lower_bounds (p : CutParentCross.ExtendedCross)
    (hfirst : normalRadius ≤ ‖(p : KinkyPlumbing.Ambient).1‖)
    (hsecond : normalRadius ≤ ‖(p : KinkyPlumbing.Ambient).2‖) :
    ClosedCrossBall.crossGauge normalRadius 1 p = 1 := by
  apply le_antisymm
  · exact (ClosedCrossBall.mem_closedCrossSet_iff
      (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1) _).mp p.property
  · apply le_min
    · exact le_max_of_le_right ((le_div_iff₀ (by norm_num : 0 < normalRadius)).mpr
        (by simpa using hsecond))
    · exact le_max_of_le_left ((le_div_iff₀ (by norm_num : 0 < normalRadius)).mpr
        (by simpa using hfirst))

theorem crossGauge_localBoundary (negative : Bool)
    (p : GlobalPlumbingBoundaryDefs.localBoundary negative) :
    ClosedCrossBall.crossGauge normalRadius 1
      (CutParentCross.cutCrossHomeomorph negative (cutLocal negative p)) = 1 := by
  rw [CutParentCross.cutCrossHomeomorph_local]
  have hp := p.property
  change ¬ (‖(closedRealization negative (by norm_num : normalRadius ≤ portRadius) p.val).1‖ < normalRadius ∨
    ‖(closedRealization negative (by norm_num : normalRadius ≤ portRadius) p.val).2‖ < normalRadius) at hp
  exact crossGauge_eq_one_of_lower_bounds _
    (le_of_not_gt (fun h => hp (Or.inl h)))
    (le_of_not_gt (fun h => hp (Or.inr h)))

theorem crossGauge_arm (negative b : Bool) (p : CutParentCross.Arm)
    (hp : ‖(p.1.2 : KinkyPlumbing.Plane)‖ = normalRadius) :
    ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.armChart negative ⟨b,p⟩) = 1 := by
  have hg : ClosedCrossBall.crossGauge normalRadius 1 (CutParentCross.straightArm p) = 1 := by
    apply crossGauge_eq_one_of_lower_bounds
      (CutParentCross.armChart negative ⟨false,p⟩)
    · exact (by norm_num : normalRadius ≤ portRadius).trans
        (CutParentCross.straightArm_first_lower p)
    · exact hp.ge
  cases b
  · exact hg
  · exact (ClosedCrossBall.crossGauge_signedSwap normalRadius 1 negative _).trans hg

theorem crossGauge_halfOutside (negative b : Bool) (p : halfOutside b)
    (hp : ‖(p.val.2 : KinkyPlumbing.Plane)‖ = normalRadius) :
    ClosedCrossBall.crossGauge normalRadius 1
      (CutParentCross.cutCrossHomeomorph negative (cutLower negative ⟨b,p⟩)) = 1 := by
  let a := (ParentHalfOutsideCollar.halfCollarHomeomorph b).symm p
  have he : p = ParentHalfOutsideCollar.halfCollarHomeomorph b a :=
    (ParentHalfOutsideCollar.halfCollarHomeomorph b).apply_symm_apply p |>.symm
  rw [he,CutParentCross.cutCrossHomeomorph_collar]
  apply crossGauge_arm negative b a
  exact hp

theorem crossGauge_localLift (negative : Bool) (t : I) (q : Transverse) :
    ClosedCrossBall.crossGauge normalRadius 1
      (CutParentCross.cutCrossHomeomorph negative (localLift negative (t,q))) = 1 := by
  exact crossGauge_localBoundary negative
    (GlobalPlumbingBoundaryLoop.localBoundaryPoint negative
      (BoundaryPeriodicLocal.physicalPoint
        (BoundaryPeriodicLocal.localCoordinates negative
          (BoundaryPeriodicLocal.longitudinal negative t,(q.1:ℝ),q.2))
        (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
          (BoundaryPeriodicLocal.longitudinal_mem negative t)
          (abs_lt.mpr (localTransverse q).1.property))))

theorem crossGauge_firstLift (negative : Bool) (t : I) (q : Transverse) :
    ClosedCrossBall.crossGauge normalRadius 1
      (CutParentCross.cutCrossHomeomorph negative (firstLift negative (t,q))) = 1 := by
  exact crossGauge_halfOutside negative false _
    (outsidePoint_normal_norm negative (firstTime t) q)

theorem crossGauge_lastLift (negative : Bool) (t : I) (q : Transverse) :
    ClosedCrossBall.crossGauge normalRadius 1
      (CutParentCross.cutCrossHomeomorph negative (lastLift negative (t,q))) = 1 := by
  exact crossGauge_halfOutside negative true _
    (outsidePoint_normal_norm negative (lastTime t) q)

/-- All four actual quarter arcs are on the same extended-cross frontier. -/
theorem crossGauge_cutFamily (negative : Bool) (t : I) (q : Transverse) :
    ClosedCrossBall.crossGauge normalRadius 1
      (CutParentCross.cutCrossHomeomorph negative (cutFamily negative (t,q))) = 1 := by
  have hr : cutFamily negative (t,q) ∈ range (cutPath negative q) := ⟨t,rfl⟩
  rw [cutPath,Path.trans_range,Path.trans_range,Path.trans_range] at hr
  rcases hr with (⟨s,hs⟩|⟨s,hs⟩)|(⟨s,hs⟩|⟨s,hs⟩)
  · rw [←hs]
    exact crossGauge_firstLift negative s q
  · rw [←hs]
    exact crossGauge_localLift negative (firstLocalTime s) q
  · rw [←hs]
    exact crossGauge_localLift negative (lastLocalTime s) q
  · rw [←hs]
    exact crossGauge_lastLift negative s q

theorem cutTube_cross_frontier (negative : Bool) (p : I × NormalDisk negative) :
    (CutParentCross.cutCrossHomeomorph negative (cutTube negative p) : KinkyPlumbing.Ambient) ∈
      frontier (closedCrossSet normalRadius 1) := by
  rw [ClosedCrossBall.mem_frontier_closedCrossSet_iff
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)]
  exact crossGauge_cutFamily negative p.1 _

/-- The whole closed transverse disk, including its edge, lies in S³. -/
theorem ballTube_mem_sphere (negative : Bool) (p : I × NormalDisk negative) :
    (CutParentBall.ballTube negative p : ClosedCrossBall.E4) ∈
      sphere (0 : ClosedCrossBall.E4) 1 := by
  exact (ClosedCrossBall.homeomorph_mem_sphere_iff
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)
    (CutParentCross.cutCrossHomeomorph negative (cutTube negative p))).mpr
      (cutTube_cross_frontier negative p)

/-- The literal sphere coordinates of the entire cut tube. -/
theorem ballTube_boundary_formula (negative : Bool) (p : I × NormalDisk negative) :
    (CutParentBall.ballTube negative p : ClosedCrossBall.E4) =
      ‖ClosedCrossBall.coordinates (CutParentCross.cutCrossHomeomorph negative
        (cutTube negative p))‖⁻¹ •
      ClosedCrossBall.coordinates (CutParentCross.cutCrossHomeomorph negative
        (cutTube negative p)) :=
  ClosedCrossBall.homeomorph_boundary_formula
    (by norm_num : 0 < normalRadius) (by norm_num : normalRadius ≤ 1)
    (CutParentCross.cutCrossHomeomorph negative (cutTube negative p))
    (cutTube_cross_frontier negative p)

end Poincare4D.CutTubeBoundary
