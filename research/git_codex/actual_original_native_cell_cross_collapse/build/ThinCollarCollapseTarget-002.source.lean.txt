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

/-- Strict OPEN dominant wedge; side true selects the second coordinate. -/
def dominantWedge (side : Bool) : Set (ℂ × ℂ) :=
  if side then {p | 2*‖p.1‖<‖p.2‖} else {p | 2*‖p.2‖<‖p.1‖}

def normalScale {eps eta : ℝ} (t : I) (p : CollarParameters eps eta) :
    CollarParameters eps eta :=
  (p.1,p.2.1,⟨(1-(t:ℝ)) • p.2.2.val,by
    rw [mem_closedBall,dist_zero_right,real_smul_norm _ (sub_nonneg.mpr t.property.2)]
    have hw : ‖p.2.2.val‖≤eta := by simpa only [mem_closedBall,dist_zero_right] using p.2.2.property
    nlinarith [norm_nonneg p.2.2.val,t.property.1]⟩)

/-- Open-chart extension, also meaningful on positive radial cuts OUTSIDE
old closed cell. Domain claims are separately certified below. -/
def extendedCrossCollapse (B : CollarBundle X) (t : I) (x : X) : X :=
  B.P.plumbing.normalForm.chart.symm
    (crossHomotopy ((t:ℝ),B.P.plumbing.normalForm.chart x))

structure ThinCollarCollapse (B : CollarBundle X) (V : Set X) where
  shrink : ControlledCollarShrink B V
  wedge : ∀ p, B.P.plumbing.normalForm.chart
    (bundleMap B shrink.collar.room.eps shrink.collar.room.eta p)∈dominantWedge B.side
  source : ∀ p,bundleMap B shrink.collar.room.eps shrink.collar.room.eta p∈
    B.P.plumbing.normalForm.chart.source
  target_all_time : ∀ (t : I) p,crossHomotopy ((t:ℝ),B.P.plumbing.normalForm.chart
    (bundleMap B shrink.collar.room.eps shrink.collar.room.eta p))∈
      B.P.plumbing.normalForm.chart.target
  native_formula : ∀ (t : I) p,crossHomotopy ((t:ℝ),B.P.plumbing.normalForm.chart
    (bundleMap B shrink.collar.room.eps shrink.collar.room.eta p))=
      B.P.plumbing.normalForm.chart
        (bundleMap B shrink.collar.room.eps shrink.collar.room.eta (normalScale t p))
  physical_formula : ∀ (t : I) p,extendedCrossCollapse B t
    (bundleMap B shrink.collar.room.eps shrink.collar.room.eta p)=
      bundleMap B shrink.collar.room.eps shrink.collar.room.eta (normalScale t p)
  joint_continuous : Continuous (fun q : I × CollarParameters shrink.collar.room.eps shrink.collar.room.eta =>
    extendedCrossCollapse B q.1 (bundleMap B shrink.collar.room.eps shrink.collar.room.eta q.2))
  cell_iff : ∀ p,bundleMap B shrink.collar.room.eps shrink.collar.room.eta p∈mixedCell B.P ↔
    (p.2.1:ℝ)≤0
  interior_iff : ∀ p,bundleMap B shrink.collar.room.eps shrink.collar.room.eta p∈interior (mixedCell B.P) ↔
    (p.2.1:ℝ)<0
  frontier_iff : ∀ p,bundleMap B shrink.collar.room.eps shrink.collar.room.eta p∈frontier (mixedCell B.P) ↔
    (p.2.1:ℝ)=0
  positive_outside : ∀ p,0<(p.2.1:ℝ) → bundleMap B shrink.collar.room.eps shrink.collar.room.eta p∉mixedCell B.P

def thinCollarCollapseTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (B : CollarBundle X) (V : Set X),IsOpen V → range (bundleCore B)⊆V →
    Nonempty (ThinCollarCollapse B V)

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.thinCollarCollapseTarget
