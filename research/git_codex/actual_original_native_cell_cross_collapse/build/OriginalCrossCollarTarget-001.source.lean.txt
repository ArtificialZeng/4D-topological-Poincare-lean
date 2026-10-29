import ThinCollarCollapseTarget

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

def currentCollarBundle (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (i : BranchIndex cap g S C) : CollarBundle X :=
  bundleWithCollar (innerBundle D H i) (L.inner i).collar

/-- New truly thin collars INSIDE the retained common collars, SAME original
charts/source marks, actual finite compact support and physical cell agreement. -/
structure AllOriginalCrossCollapses (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H) where
  cells : JointCellCollapse J
  collars : ∀ i,ThinCollarCollapse (currentCollarBundle D B H L i) (H.V i)
  chart_match : ∀ i x,(currentCollarBundle D B H L i).P.plumbing.normalForm.chart x=cellChart J i.1 x
  collar_cell_member : ∀ i p,(p.2.1:ℝ)≤0 →
    bundleMap (currentCollarBundle D B H L i) (collars i).shrink.collar.room.eps
      (collars i).shrink.collar.room.eta p∈jointCells J.mixed J.capSelf J.opposingSelf i.1
  cell_agreement : ∀ i t p (hc :
    bundleMap (currentCollarBundle D B H L i) (collars i).shrink.collar.room.eps
      (collars i).shrink.collar.room.eta p∈jointCells J.mixed J.capSelf J.opposingSelf i.1),
    (cells.homotopy i.1 (t,⟨bundleMap (currentCollarBundle D B H L i)
      (collars i).shrink.collar.room.eps (collars i).shrink.collar.room.eta p,hc⟩)).val=
      bundleMap (currentCollarBundle D B H L i) (collars i).shrink.collar.room.eps
        (collars i).shrink.collar.room.eta (normalScale t p)
  images_disjoint : Pairwise (fun i j => Disjoint
    (range (bundleMap (currentCollarBundle D B H L i) (collars i).shrink.collar.room.eps
      (collars i).shrink.collar.room.eta))
    (range (bundleMap (currentCollarBundle D B H L j) (collars j).shrink.collar.room.eps
      (collars j).shrink.collar.room.eta)))
  compact_support : IsCompact (⋃ i,range (bundleMap (currentCollarBundle D B H L i)
    (collars i).shrink.collar.room.eps (collars i).shrink.collar.room.eta))
  support_in_old : ∀ i,range (bundleMap (currentCollarBundle D B H L i)
    (collars i).shrink.collar.room.eps (collars i).shrink.collar.room.eta)⊆
      range (bundleMap (branchBundle D i (B i)) (H.shrink i).collar.room.eps (H.shrink i).collar.room.eta)

def allOriginalCrossCollapsesTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C),WholeSourceRecognition J →
    ∀ (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
      (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H),
      Nonempty (AllOriginalCrossCollapses D B H L)

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.allOriginalCrossCollapsesTarget
