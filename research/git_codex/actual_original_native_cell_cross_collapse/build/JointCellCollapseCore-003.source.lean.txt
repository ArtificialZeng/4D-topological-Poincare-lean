import JointCellModelsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalTubeWindows
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]


variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_conjugate_zero (M : JointCellModels J) (j : JointIndex cap g S C)
    (z : jointCells J.mixed J.capSelf J.opposingSelf j) : cellConjugate M j (0,z)=z := by
  apply (M.toModel j).injective
  apply Subtype.ext
  simp only [cellConjugate,Homeomorph.apply_symm_apply]
  simp [crossHomotopy]

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_conjugate_fixed (M : JointCellModels J) (hWhole : WholeSourceRecognition J)
    (j : JointIndex cap g S C) (t : I)
    (z : jointCells J.mixed J.capSelf J.opposingSelf j)
    (ho : z.val∈(cap '' S)∪(g '' C)) : cellConjugate M j (t,z)=z := by
  apply (M.toModel j).injective
  apply Subtype.ext
  simp only [cellConjugate,Homeomorph.apply_symm_apply]
  change crossHomotopy ((t:ℝ),(M.toModel j z).val)=(M.toModel j z).val
  rw [M.value]
  exact cross_homotopy_fixed t ((original_iff_axis M hWhole j z).mp ho)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_conjugate_endpoint (M : JointCellModels J) (hWhole : WholeSourceRecognition J)
    (j : JointIndex cap g S C) (z : jointCells J.mixed J.capSelf J.opposingSelf j) :
    (cellConjugate M j (1,z)).val∈(cap '' S)∪(g '' C) := by
  apply (original_iff_axis M hWhole j _).mpr
  rw [cell_conjugate_model]
  simpa [crossHomotopy] using cross_maps_axes (cellChart J j z.val)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_conjugate_range (M : JointCellModels J) (hWhole : WholeSourceRecognition J)
    (j : JointIndex cap g S C) :
    range (fun z => (cellConjugate M j (1,z)).val)=
      (((cap '' S)∪(g '' C))∩jointCells J.mixed J.capSelf J.opposingSelf j) := by
  ext x;constructor
  · rintro ⟨z,rfl⟩
    exact ⟨cell_conjugate_endpoint M hWhole j z,(cellConjugate M j (1,z)).property⟩
  · rintro ⟨ho,hc⟩
    exact ⟨⟨x,hc⟩,congrArg Subtype.val (cell_conjugate_fixed M hWhole j 1 ⟨x,hc⟩ ho)⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem produce_joint_cell_collapse (J : JointFinitePlumbing cap g S C)
    (hWhole : WholeSourceRecognition J) : Nonempty (JointCellCollapse J) := by
  let M := actualJointModels J
  exact ⟨{
    models := M
    homotopy := cellConjugate M
    continuous := cell_conjugate_continuous M
    chart_formula := cell_conjugate_model M
    zero := cell_conjugate_zero M
    fixed := cell_conjugate_fixed M hWhole
    endpoint_original := cell_conjugate_endpoint M hWhole
    endpoint_range := cell_conjugate_range M hWhole }⟩

theorem jointCellCollapseTarget_holds : jointCellCollapseTarget := by
  intro X _ _ _ _ cap g S C J hWhole
  exact produce_joint_cell_collapse J hWhole

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.jointCellCollapseTarget_holds
