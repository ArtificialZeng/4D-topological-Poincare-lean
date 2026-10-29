import OriginalCrossGeometryCore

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

theorem produce_all_original_cross_collapses (hWhole : WholeSourceRecognition J)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H) :
    Nonempty (AllOriginalCrossCollapses D B H L) := by
  let := H.index_finite
  let E := Classical.choice (produce_joint_cell_collapse J hWhole)
  let cs := fun i => Classical.choice (produce_thin_collar_collapse
    (currentCollarBundle D B H L i) (H.V i) (H.V_open i) (by
      rw [current_bundle_core];exact H.core_in i))
  have hImages : ∀ i,range (bundleMap (currentCollarBundle D B H L i)
      (cs i).shrink.collar.room.eps (cs i).shrink.collar.room.eta)⊆H.V i := by
    rintro i z ⟨p,rfl⟩
    exact (cs i).shrink.image_in (mem_univ p)
  exact ⟨{
    cells := E,collars := cs,chart_match := current_bundle_chart D B H L
    collar_cell_member := fun i p ht => by
      rw [←current_bundle_cell D B H L i];exact ((cs i).cell_iff p).mpr ht
    cell_agreement := fun i t p hc => original_collar_cell_agreement D B H L E i (cs i) t p hc
    images_disjoint := fun i j hij => (H.V_disjoint hij).mono (hImages i) (hImages j)
    compact_support := isCompact_iUnion (fun i => (cs i).shrink.collar.compact)
    support_in_old := fun i => original_thin_support_old D B H L i (cs i) }⟩

theorem allOriginalCrossCollapsesTarget_holds : allOriginalCrossCollapsesTarget := by
  intro X _ _ _ _ cap g S C J hWhole D B H L
  exact produce_all_original_cross_collapses hWhole D B H L

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.allOriginalCrossCollapsesTarget_holds
