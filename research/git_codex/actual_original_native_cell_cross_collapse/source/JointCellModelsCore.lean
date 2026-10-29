import JointCellCollapseTarget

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


/-- Actual self branches use their disjoint localData sources, never the false
whole-source unique-preimage assertion obtained by setting f=g. -/
def actualJointModels {cap g : ℂ → X} {S C : Set ℂ}
    (J : JointFinitePlumbing cap g S C) : JointCellModels J where
  toModel := by
    intro j
    rcases j with p | (q | q)
    · exact (Classical.choice (J.mixed_recognized p)).toModel
    · exact closedMixedCellHomeomorph (J.capSelf.localData q).localData
    · exact closedMixedCellHomeomorph (J.opposingSelf.localData q).localData
  value := by
    intro j z
    rcases j with p | (q | q)
    · exact (Classical.choice (J.mixed_recognized p)).toModel_apply z
    · exact closedMixedCellHomeomorph_apply (J.capSelf.localData q).localData z
    · exact closedMixedCellHomeomorph_apply (J.opposingSelf.localData q).localData z

variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

def cellConjugate (M : JointCellModels J) (j : JointIndex cap g S C)
    (q : I × jointCells J.mixed J.capSelf J.opposingSelf j) :
    jointCells J.mixed J.capSelf J.opposingSelf j :=
  (M.toModel j).symm ⟨crossHomotopy ((q.1:ℝ),(M.toModel j q.2).val),
    cross_homotopy_closed (cellRadius J j) ⟨q.1.property,(M.toModel j q.2).property⟩⟩

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_conjugate_continuous (M : JointCellModels J) (j : JointIndex cap g S C) :
    Continuous (cellConjugate M j) := by
  apply (M.toModel j).symm.continuous.comp
  apply Continuous.subtype_mk
  exact cross_homotopy_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((M.toModel j).continuous.subtype_val.comp continuous_snd))

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma cell_conjugate_model (M : JointCellModels J) (j : JointIndex cap g S C)
    (t : I) (z : jointCells J.mixed J.capSelf J.opposingSelf j) :
    cellChart J j (cellConjugate M j (t,z)).val=
      crossHomotopy ((t:ℝ),cellChart J j z.val) := by
  rw [← M.value j (cellConjugate M j (t,z)),←M.value j z]
  exact congrArg Subtype.val ((M.toModel j).apply_symm_apply _)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma original_iff_axis (M : JointCellModels J) (hWhole : WholeSourceRecognition J)
    (j : JointIndex cap g S C) (z : jointCells J.mixed J.capSelf J.opposingSelf j) :
    z.val∈(cap '' S)∪(g '' C) ↔ cellChart J j z.val∈coreAxes := by
  have hz : cellChart J j z.val∈closedPolydisk (cellRadius J j) := by
    rw [←M.value j z];exact (M.toModel j z).property
  constructor
  · intro ho
    have hi : cellChart J j z.val∈leftCore (cellRadius J j)∪rightCore (cellRadius J j) := by
      rw [←(hWhole j).1];exact ⟨z.val,⟨ho,z.property⟩,rfl⟩
    exact hi.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  · intro ha
    have hi : cellChart J j z.val∈leftCore (cellRadius J j)∪rightCore (cellRadius J j) :=
      ha.elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)
    rw [←(hWhole j).1] at hi
    obtain ⟨x,⟨hx,hcell⟩,heq⟩ := hi
    have hm : M.toModel j ⟨x,hcell⟩=M.toModel j z := by
      apply Subtype.ext
      exact (M.value j ⟨x,hcell⟩).trans (heq.trans (M.value j z).symm)
    have he := congrArg Subtype.val ((M.toModel j).injective hm)
    exact he ▸ hx

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.actualJointModels
