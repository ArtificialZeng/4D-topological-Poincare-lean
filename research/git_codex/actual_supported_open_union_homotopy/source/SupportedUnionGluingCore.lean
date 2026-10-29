import SupportedLocalFlowCore

noncomputable section
set_option autoImplicit false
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

variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
  (H : SeparatedOriginalCollars D B) (Lold : WindowLocalizedResidualTubes D B H)
  (Cx : AllOriginalCrossCollapses D B H Lold)
  (Q : ∀ i,OriginalKFootBranch (branchBundle D i (B i)))
  (P : OriginalFiniteSupportedKAggregate D B H Q)
  (RC : ResidualFamilyPhysicalRoom D.capTube (taggedKAggregate D B H Q P.rooms P.single true) P.radius)
  (RO : ResidualFamilyPhysicalRoom D.opposingTube (taggedKAggregate D B H Q P.rooms P.single false) P.radius)
  (E : ∀ i,OriginalSupportedEndpointCollar D B H Q P RC RO i)
  (Cs : SupportedCrossOverlapScaling D B H Lold Cx Q P RC RO E)


variable (Oc Og : Set ℂ) (rho : ℝ)

structure SupportedUnionFlow where
  homotopy : I × supportedOpenUnion D B H Q P Oc Og rho → supportedOpenUnion D B H Q P Oc Og rho
  joint_continuous : Continuous homotopy
  tube_formula : ∀ tag p,p ∈ callerSourceDomain Oc Og rho tag →
    ∀ hx : supportedFamilyEndpoint D B H Q P tag p ∈ supportedOpenUnion D B H Q P Oc Og rho,
    ∀ t : I,(homotopy (t,⟨supportedFamilyEndpoint D B H Q P tag p,hx⟩)).val =
      supportedFamilyEndpoint D B H Q P tag (tubeNormalScale t p)
  cell_formula : ∀ j x,∀ hxi : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j),
    ∀ hx : x ∈ supportedOpenUnion D B H Q P Oc Og rho,∀ t : I,
      (homotopy (t,⟨x,hx⟩)).val =
        (Cx.cells.homotopy j (t,⟨x,interior_subset hxi⟩)).val

variable (hOc : IsOpen Oc) (hOg : IsOpen Og)
  (hC : Oc ⊆ Cs.localization.refinements.cap.room.coordinate.base)
  (hO : Og ⊆ Cs.localization.refinements.opposing.room.coordinate.base)
  (hr : rho ≤ overlapCommonRadius D B H Q P RC RO E (crossEpsBound D B H Lold Cx)
    (crossEtaBound D B H Lold Cx) Cs.matching Cs.localization.refinements)

lemma caller_cell_flow_agreement (A : JointCellInteriors J) (tag : Bool)
    (j : JointIndex cap g S C) (t : I) (x : X)
    (hx : x ∈ callerTubeImage D B H Q P Oc Og rho tag)
    (hj : x ∈ interior (jointCells J.mixed J.capSelf J.opposingSelf j)) :
    (callerTubeFlow D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag (t,⟨x,hx⟩)).val =
      (storedInteriorHomotopy Cx.cells A j (t,⟨x,hj⟩)).val := by
  rcases hx with ⟨p,hp,rfl⟩
  exact (caller_tube_flow_formula D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr
    tag p hp ⟨p,hp,rfl⟩ t).trans
      (Cs.cell_agreement tag j p
        (caller_domain_subset D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hr tag hp)
        (interior_subset hj) t).symm

include hOc hOg hC hO hr in
/-- Construct the joint continuous ambient-union flow from actual inverse tube
charts and the SAME cell homotopy; all overlap equalities are proved here. -/
theorem produce_supported_union_flow (A : JointCellInteriors J) :
    Nonempty (SupportedUnionFlow D B H Lold Cx Q P Oc Og rho) := by
  let U := supportedOpenUnion D B H Q P Oc Og rho
  let patch : Bool ⊕ JointIndex cap g S C → Set X :=
    Sum.elim (callerTubeImage D B H Q P Oc Og rho)
      (fun j => interior (jointCells J.mixed J.capSelf J.opposingSelf j))
  let flow : ∀ i,I × patch i → patch i := fun i => match i with
    | Sum.inl tag => callerTubeFlow D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag
    | Sum.inr j => storedInteriorHomotopy Cx.cells A j
  have hOpen : ∀ i,IsOpen (patch i) := by
    rintro (tag | j)
    · exact caller_tube_open D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag
    · exact isOpen_interior
  have hSub : ∀ i,patch i ⊆ U := by
    rintro (tag | j) x hx
    · cases tag
      · exact Or.inl (Or.inr hx)
      · exact Or.inl (Or.inl hx)
    · exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
  have hCover : ∀ x ∈ U,∃ i,x ∈ patch i := by
    intro x hx
    rcases hx with (hc | ho) | hj
    · exact ⟨Sum.inl true,hc⟩
    · exact ⟨Sum.inl false,ho⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hj
      exact ⟨Sum.inr j,hj⟩
  have hCont : ∀ i,Continuous (flow i) := by
    rintro (tag | j)
    · exact caller_tube_flow_continuous D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag
    · exact stored_interior_joint_continuous Cx.cells A j
  have hAgree : ∀ i j t x (hi : x ∈ patch i) (hj : x ∈ patch j),
      (flow i (t,⟨x,hi⟩)).val = (flow j (t,⟨x,hj⟩)).val := by
    rintro (a | a) (b | b) t x hi hj
    · cases a <;> cases b
      · rfl
      · exact False.elim (Set.disjoint_left.mp
          (caller_tubes_disjoint D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hr) hj hi)
      · exact False.elim (Set.disjoint_left.mp
          (caller_tubes_disjoint D B H Lold Cx Q P RC RO E Cs Oc Og rho hC hO hr) hi hj)
      · rfl
    · exact caller_cell_flow_agreement D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr A a b t x hi hj
    · exact (caller_cell_flow_agreement D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr A b a t x hj hi).symm
    · by_cases hab : a = b
      · subst b
        rfl
      · exact False.elim (Set.disjoint_left.mp (J.cells_disjoint hab)
          (interior_subset hi) (interior_subset hj))
  obtain ⟨G⟩ := glue_open_patch_flows U patch flow hOpen hSub hCover hCont hAgree
  exact ⟨{
    homotopy := G.homotopy
    joint_continuous := G.joint_continuous
    tube_formula := by
      intro tag p hp hx t
      exact (G.formula (Sum.inl tag) t _ ⟨p,hp,rfl⟩ hx).trans
        (caller_tube_flow_formula D B H Lold Cx Q P RC RO E Cs Oc Og rho hOc hOg hC hO hr tag p hp ⟨p,hp,rfl⟩ t)
    cell_formula := by
      intro j x hxi hx t
      exact G.formula (Sum.inr j) t x hxi hx
  }⟩

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.produce_supported_union_flow
