import SupportedUnionGluingCore
import SupportedSourceCoreMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSupportedOpenUnionHomotopy
open Set Function Filter Metric Topology unitInterval
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
open ActualOriginalFiniteCollars ActualOriginalTubeWindows ActualOriginalAttachingCollar
open ActualOriginalOpenWindows ActualFootProductIsotopy ActualOriginalFiniteSupportedKAggregate
open ActualResidualFamilyPhysicalRoom ActualOriginalSupportedEndpointCollars
open ActualSupportedEndpointMatchingWindows ActualOriginalSupportedOverlap
open ActualSupportedCrossOverlapScaling ActualNativeCellCollapse ActualOriginalOpenNeighborhood
open ActualSupportedSourceCoreControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}


theorem supportedOpenUnionHomotopyTarget_holds : supportedOpenUnionHomotopyTarget := by
  intro X _ _ _ _ cap g S C J D B H Lold Cx Q P RC RO E Cs Oc Og rho
    hWhole hOc hOg hResC hResO hC hO hRho hRhoLe
  obtain ⟨A⟩ := jointCellInteriorTarget_holds X cap g S C J hWhole
  obtain ⟨SC⟩ := supportedSourceCoreControlTarget_holds X cap g S C J D B H Lold Cx Q P RC RO E Cs hWhole
  obtain ⟨F⟩ := produce_supported_union_flow D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hRhoLe A
  have hExt : extendedCore cap g S C Oc Og J ⊆ supportedOpenUnion D B H Q P Oc Og rho := by
    intro x hx
    rcases hx with (hc | ho) | hc
    · rcases hc with ⟨z,hz,rfl⟩
      exact Or.inl (Or.inl ⟨(z,0),⟨hz,mem_ball_self hRho⟩,
        caller_zero_value D B H Lold Cx Q P RC RO E Cs Oc Og hC hO true z hz⟩)
    · rcases ho with ⟨z,hz,rfl⟩
      exact Or.inl (Or.inr ⟨(z,0),⟨hz,mem_ball_self hRho⟩,
        caller_zero_value D B H Lold Cx Q P RC RO E Cs Oc Og hC hO false z hz⟩)
    · exact Or.inr hc.2
  have hCoreExt : originalCore cap g S C ⊆ extendedCore cap g S C Oc Og J := by
    intro x hx
    rcases SC.core_cover hx with (hc | ho) | hi
    · rcases hc with ⟨z,hz,rfl⟩
      exact Or.inl (Or.inl ⟨z,hResC hz,rfl⟩)
    · rcases ho with ⟨z,hz,rfl⟩
      exact Or.inl (Or.inr ⟨z,hResO hz,rfl⟩)
    · exact Or.inr ⟨hx,hi⟩
  have hStart : ∀ x,F.homotopy (0,x) = x := by
    rintro ⟨x,hx⟩
    apply Subtype.ext
    rcases hx with (hc | ho) | hj
    · rcases hc with ⟨p,hp,rfl⟩
      rw [F.tube_formula true p hp _ 0,Cs.start]
    · rcases ho with ⟨p,hp,rfl⟩
      rw [F.tube_formula false p hp _ 0,Cs.start]
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      rw [F.cell_formula j x hj _ 0,Cx.cells.zero]
  have hFixed : ∀ x,x.val ∈ extendedCore cap g S C Oc Og J →∀ t : I,F.homotopy (t,x) = x := by
    rintro ⟨x,hx⟩ hK t
    apply Subtype.ext
    rcases hK with (hc | ho) | hi
    · rcases hc with ⟨z,hz,rfl⟩
      have hzv := caller_zero_value D B H Lold Cx Q P RC RO E Cs Oc Og hC hO true z hz
      have hf := F.tube_formula true (z,0) ⟨hz,mem_ball_self hRho⟩ (by rw [hzv]; exact hx) t
      simpa [Cs.zero_fixed,hzv,familyMap] using hf
    · rcases ho with ⟨z,hz,rfl⟩
      have hzv := caller_zero_value D B H Lold Cx Q P RC RO E Cs Oc Og hC hO false z hz
      have hf := F.tube_formula false (z,0) ⟨hz,mem_ball_self hRho⟩ (by rw [hzv]; exact hx) t
      simpa [Cs.zero_fixed,hzv,familyMap] using hf
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hi.2
      exact (F.cell_formula j x hj hx t).trans
        (congrArg Subtype.val (Cx.cells.fixed j t ⟨x,interior_subset hj⟩ hi.1))
  have hEnd : ∀ x,(F.homotopy (1,x)).val ∈ extendedCore cap g S C Oc Og J := by
    rintro ⟨x,hx⟩
    rcases hx with (hc | ho) | hj
    · rcases hc with ⟨p,hp,rfl⟩
      rw [F.tube_formula true p hp _ 1,Cs.finish,
        caller_zero_value D B H Lold Cx Q P RC RO E Cs Oc Og hC hO true p.1 hp.1]
      exact Or.inl (Or.inl ⟨p.1,hp.1,rfl⟩)
    · rcases ho with ⟨p,hp,rfl⟩
      rw [F.tube_formula false p hp _ 1,Cs.finish,
        caller_zero_value D B H Lold Cx Q P RC RO E Cs Oc Og hC hO false p.1 hp.1]
      exact Or.inl (Or.inr ⟨p.1,hp.1,rfl⟩)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      rw [F.cell_formula j x hj _ 1]
      exact Or.inr ⟨Cx.cells.endpoint_original j ⟨x,interior_subset hj⟩,
        mem_iUnion.mpr ⟨j,stored_cell_interior_maps Cx.cells A j 1 x hj⟩⟩
  exact ⟨{
    caller_in_new_domain := caller_domain_subset D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hRhoLe
    caller_scale := caller_domain_scale Oc Og rho
    tube_open := caller_tube_open D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hRhoLe
    union_open := ((caller_tube_open D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hRhoLe true).union
      (caller_tube_open D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hRhoLe false)).union
        (isOpen_iUnion (fun _ => isOpen_interior))
    extended_subset := hExt
    core_subset_extended := hCoreExt
    core_subset := hCoreExt.trans hExt
    homotopy := F.homotopy
    joint_continuous := F.joint_continuous
    start := hStart
    tube_formula := F.tube_formula
    cell_formula := F.cell_formula
    fixed_extended := hFixed
    endpoint := hEnd
    fixed_core := fun x hx t => hFixed x (hCoreExt hx) t
  }⟩

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.supportedOpenUnionHomotopyTarget_holds
