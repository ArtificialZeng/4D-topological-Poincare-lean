import OriginalCrossCollarTarget
import JointCellCollapseCore
import ThinCollarCollapseCore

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
variable (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)

lemma current_bundle_chart (i : BranchIndex cap g S C) (x : X) :
    (currentCollarBundle D B H L i).P.plumbing.normalForm.chart x=cellChart J i.1 x := by
  rcases i with ⟨i,side⟩
  rcases i with p | (q | q) <;> cases side <;> rfl

lemma current_bundle_cell (i : BranchIndex cap g S C) :
    mixedCell (currentCollarBundle D B H L i).P=jointCells J.mixed J.capSelf J.opposingSelf i.1 := by
  rcases i with ⟨i,side⟩
  rcases i with p | (q | q) <;> cases side <;> rfl

lemma current_bundle_core (i : BranchIndex cap g S C) :
    bundleCore (currentCollarBundle D B H L i)=bundleCore (branchBundle D i (B i)) := rfl

lemma original_collar_cell_agreement (E : JointCellCollapse J)
    (i : BranchIndex cap g S C)
    (c : ThinCollarCollapse (currentCollarBundle D B H L i) (H.V i))
    (t : I) (p : CollarParameters c.shrink.collar.room.eps c.shrink.collar.room.eta)
    (hc : bundleMap (currentCollarBundle D B H L i) c.shrink.collar.room.eps
      c.shrink.collar.room.eta p∈jointCells J.mixed J.capSelf J.opposingSelf i.1) :
    (E.homotopy i.1 (t,⟨bundleMap (currentCollarBundle D B H L i)
      c.shrink.collar.room.eps c.shrink.collar.room.eta p,hc⟩)).val=
      bundleMap (currentCollarBundle D B H L i) c.shrink.collar.room.eps c.shrink.collar.room.eta (normalScale t p) := by
  let b := currentCollarBundle D B H L i
  have hcut : (p.2.1:ℝ)≤0 := c.cell_iff p |>.mp (by rw [current_bundle_cell];exact hc)
  have hs : bundleMap b c.shrink.collar.room.eps c.shrink.collar.room.eta (normalScale t p)∈
      jointCells J.mixed J.capSelf J.opposingSelf i.1 := by
    rw [←current_bundle_cell D B H L i]
    exact (c.cell_iff (normalScale t p)).mpr hcut
  have he : E.homotopy i.1 (t,⟨bundleMap b c.shrink.collar.room.eps c.shrink.collar.room.eta p,hc⟩)=
      ⟨bundleMap b c.shrink.collar.room.eps c.shrink.collar.room.eta (normalScale t p),hs⟩ := by
    apply (E.models.toModel i.1).injective
    apply Subtype.ext
    rw [E.models.value,E.models.value,E.chart_formula]
    rw [←current_bundle_chart D B H L i,←current_bundle_chart D B H L i]
    exact c.native_formula t p
  exact congrArg Subtype.val he

lemma original_thin_support_old (i : BranchIndex cap g S C)
    (c : ThinCollarCollapse (currentCollarBundle D B H L i) (H.V i)) :
    range (bundleMap (currentCollarBundle D B H L i) c.shrink.collar.room.eps c.shrink.collar.room.eta)⊆
      range (bundleMap (branchBundle D i (B i)) (H.shrink i).collar.room.eps (H.shrink i).collar.room.eta) := by
  rintro x ⟨p,rfl⟩
  let p1 := parameterInclusion c.shrink.eps_lt.le c.shrink.eta_lt.le p
  let p2 := parameterInclusion (L.inner i).eps_lt.le (L.inner i).eta_lt.le p1
  exact ⟨p2,((c.shrink.agreement p).trans ((L.inner i).agreement p1)).symm⟩

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.original_collar_cell_agreement
