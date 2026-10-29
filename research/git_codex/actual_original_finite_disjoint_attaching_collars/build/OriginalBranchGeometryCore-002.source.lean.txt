import FiniteOriginalCollarTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- ORIGINAL pointwise zero parameter, including closed normal zero. -/
def bundleZeroParameter (B : CollarBundle X) (u : Circle) :
    CollarParameters B.selected.collar.room.eps B.selected.collar.room.eta :=
  (u,⟨0,⟨neg_nonpos.mpr B.selected.collar.room.eps_pos.le,B.selected.collar.room.eps_pos.le⟩⟩,
    ⟨0,mem_closedBall_self B.selected.collar.room.eta_pos.le⟩)

lemma bundle_core_zero (B : CollarBundle X) (u : Circle) :
    bundleMap B B.selected.collar.room.eps B.selected.collar.room.eta (bundleZeroParameter B u)=
      bundleCore B u := by
  simpa [bundleMap,bundleCore,bundleZeroParameter] using
    B.selected.collar.zero_core u (bundleZeroParameter B u).2.1

lemma bundle_core_chart (B : CollarBundle X) (u : Circle) :
    B.P.plumbing.normalForm.chart (bundleCore B u)=axisValue B.side (B.P.plumbing.radius*(u:ℂ)) := by
  have hc := B.selected.collar.chart_identity (bundleZeroParameter B u)
  change B.P.plumbing.normalForm.chart
    (bundleMap B B.selected.collar.room.eps B.selected.collar.room.eta (bundleZeroParameter B u))=_ at hc
  rw [bundle_core_zero] at hc
  cases hb : B.side <;> simpa [bundleZeroParameter,axisValue,outputNormalization,hb] using hc

lemma bundle_core_cell (B : CollarBundle X) : range (bundleCore B)⊆mixedCell B.P := by
  rintro z ⟨u,rfl⟩
  rw [←bundle_core_zero B u]
  exact (B.selected.collar.cell_iff (bundleZeroParameter B u)).mpr le_rfl

lemma bundle_core_compact (B : CollarBundle X) : IsCompact (range (bundleCore B)) := by
  have hParam : Continuous (bundleZeroParameter B) := by unfold bundleZeroParameter;fun_prop
  have hCont := B.selected.collar.embedding.continuous.comp hParam
  have hEq : (actualCollarMap B.selected.product B.selected.collar.room.eps B.selected.collar.room.eta ∘
      bundleZeroParameter B)=bundleCore B := funext (bundle_core_zero B)
  rw [hEq] at hCont
  exact isCompact_range hCont

variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  (D : ResidualTubePair cap g S C J)

lemma branch_radius_eq (i : BranchIndex cap g S C) (B : BranchPacket D i) :
    (branchBundle D i B).P.plumbing.radius=cellRadius J i.1 := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

lemma branch_chart_eq (i : BranchIndex cap g S C) (B : BranchPacket D i) :
    (fun z => (branchBundle D i B).P.plumbing.normalForm.chart z)=cellChart J i.1 := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

lemma branch_cell_eq (i : BranchIndex cap g S C) (B : BranchPacket D i) :
    mixedCell (branchBundle D i B).P=jointCells J.mixed J.capSelf J.opposingSelf i.1 := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

lemma branch_side_eq (i : BranchIndex cap g S C) (B : BranchPacket D i) :
    (branchBundle D i B).side=i.2 := by
  rcases i with ⟨(p|q|q),b⟩ <;> cases b <;> rfl

lemma original_branch_chart (i : BranchIndex cap g S C) (B : BranchPacket D i) (u : Circle) :
    cellChart J i.1 (bundleCore (branchBundle D i B) u)=axisValue i.2 (cellRadius J i.1*(u:ℂ)) := by
  have hc := bundle_core_chart (branchBundle D i B) u
  rw [branch_radius_eq D i B,branch_side_eq D i B] at hc
  exact (congrFun (branch_chart_eq D i B) (bundleCore (branchBundle D i B) u)).symm.trans hc

lemma original_branch_cell (i : BranchIndex cap g S C) (B : BranchPacket D i) :
    range (bundleCore (branchBundle D i B))⊆jointCells J.mixed J.capSelf J.opposingSelf i.1 := by
  rw [←branch_cell_eq D i B]
  exact bundle_core_cell _

end Poincare4D.ActualOriginalFiniteCollars
