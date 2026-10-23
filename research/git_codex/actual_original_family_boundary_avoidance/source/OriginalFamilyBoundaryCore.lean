import OriginalFamilyBoundaryGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval BigOperators
namespace Poincare4D.ActualOriginalFamilyBoundaryAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ActualCollarImmersionBridge SameRichCollarGenericDisk CollarFillingInsertion
open NormalTubeParallelTransversality ActualWhitneyCircle ActualProtectedDiskReplacement
open CleanSphereArcs WhiskeredWhitney SignedWhitneyFillings SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries DifferentialGeometry.Topology
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualTargetCurveFamilyPreparation

/-- Apply the proved genuine target-curve producer to the two original smooth
branches of each OTHER disk, keeping every original collar and filling fixed. -/
theorem originalFamilyBoundaryAvoidanceTarget_holds : originalFamilyBoundaryAvoidanceTarget := by
  classical
  intro X _ _ _ _ ι _ r s O T Q S₂ a b A C F N B hdisj
  have hstep : ∀ i, ∃ (V : Set ℂ) (Bnew : ProtectedGenericDisk (C i) (F i) (N i)),
      (IsOpen V ∧ (planeCoordinates⁻¹'frontier lens)⊆V ∧
        V⊆planeCoordinates⁻¹'interior (B i).K ∧
        V⊆planeCoordinates⁻¹'interior Bnew.K ∧ EqOn Bnew.beta (B i).beta V ∧
        RelativeReplacement (B i).beta Bnew.beta
          ((planeCoordinates⁻¹'interior lens)\closure V)) ∧
      ∀ j, i≠j → Disjoint (Bnew.beta '' (planeCoordinates⁻¹'lens))
        (range (circleMap (A j).arcs.pair)) := by
    intro i
    let κ := {j : ι // j≠i} × Bool
    let γ : κ → ℝ → X := fun k =>
      if k.2 then (A k.1.val).arcs.leftExtension else (A k.1.val).arcs.rightExtension
    have hγ : ∀ k, ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (γ k) := by
      rintro ⟨j, side⟩
      cases side
      · exact (A j.val).arcs.right_smooth
      · exact (A j.val).arcs.left_smooth
    have hfront : ∀ k z, z∈planeCoordinates⁻¹'frontier lens →
        ∀ t∈Icc (0:ℝ) 1, (B i).beta z≠γ k t := by
      rintro ⟨j, side⟩ z hz t ht he
      have hi : (B i).beta z∈range (circleMap (A i).arcs.pair) := by
        rw [←protected_disk_frontier_image (B i)]
        exact ⟨z, hz, rfl⟩
      have hj : γ (j,side) t∈range (circleMap (A j.val).arcs.pair) := by
        rw [circle_range_eq_extension_images]
        cases side
        · exact Or.inr ⟨t, ht, rfl⟩
        · exact Or.inl ⟨t, ht, rfl⟩
      exact (disjoint_left.mp (hdisj j.property.symm)) hi (he.symm ▸ hj)
    obtain ⟨V, Bnew, hVo, hVf, hVold, hVnew, hEq, hrep, havoid⟩ :=
      originalProtectedTargetCurveAvoidanceTarget_holds X r s O T Q S₂ a b
        (A i) (C i) (F i) (N i) (B i) κ γ hγ hfront
    refine ⟨V, Bnew, ⟨hVo,hVf,hVold,hVnew,hEq,hrep⟩, ?_⟩
    intro j hij
    rw [circle_range_eq_extension_images]
    apply disjoint_left.mpr
    rintro y ⟨z,hz,hzy⟩ (⟨t,ht,hty⟩ | ⟨t,ht,hty⟩)
    · exact havoid (⟨j,hij.symm⟩,true) z hz t ht (hzy.trans hty.symm)
    · exact havoid (⟨j,hij.symm⟩,false) z hz t ht (hzy.trans hty.symm)
  choose V Bnew hcore htrace using hstep
  refine ⟨V, Bnew, hcore, htrace, ?_, ?_⟩
  · intro i j hij
    rw [protected_disk_frontier_image (Bnew j)]
    exact htrace i j hij
  · intro i z hz j hji hbad
    have hzi : (Bnew i).beta z∈range (circleMap (A i).arcs.pair) := by
      rw [←protected_disk_frontier_image (Bnew i)]
      exact ⟨z,hz,rfl⟩
    exact (disjoint_left.mp (htrace j i hji)) hbad hzi

end Poincare4D.ActualOriginalFamilyBoundaryAvoidance
