import OriginalAttachingCollarForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- ALL previously selected data, including the actual transition and local loop.
Original branch types below fix P/F/T/center/side literally, not just existentially. -/
structure SelectedBranchPacket {f g d : ℂ → X} {A B S R : Set ℂ} {U : Set X}
    {x y : ℂ} {q : X} (P : IsolatedMixedPlumbing f g A B x y q)
    (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U) (center : ℂ) (side : Bool) where
  annular : AnnularOverlap F T P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius side
  normal : AnnularNormalTransition center annular
  native : NativeNormalComparison annular normal
  foot : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood center
    P.plumbing.radius P.plumbing.normalForm.radius side
  loop : FootLoopCertificate annular normal foot
  product : FootProductReparam foot
  cell : FootCellAttachment P foot product
  overlap : FootResidualOverlap annular foot product
  collar : TwoSidedAttachingCollar P annular foot product cell overlap

/-- A typed carrier for generic open-control proofs. Concrete original packets
supply this carrier without changing any map or local choice. -/
structure CollarBundle (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] where
  f : ℂ → X
  g : ℂ → X
  d : ℂ → X
  A : Set ℂ
  B : Set ℂ
  S : Set ℂ
  R : Set ℂ
  U : Set X
  x : ℂ
  y : ℂ
  center : ℂ
  q : X
  P : IsolatedMixedPlumbing f g A B x y q
  F : FullDiskNormalFamily d S
  T : SubcoreTube F R U
  side : Bool
  selected : SelectedBranchPacket P F T center side

def bundleCore (B : CollarBundle X) : Circle → X :=
  fun u => B.d (B.center+B.P.plumbing.radius*(u:ℂ))

def bundleMap (B : CollarBundle X) (eps eta : ℝ) : CollarParameters eps eta → X :=
  actualCollarMap B.selected.product eps eta

def parameterInclusion {eps eta eps' eta' : ℝ} (he : eps'≤eps) (hn : eta'≤eta)
    (p : CollarParameters eps' eta') : CollarParameters eps eta :=
  (p.1,⟨p.2.1.val,⟨by linarith [p.2.1.property.1],p.2.1.property.2.trans he⟩⟩,
    ⟨p.2.2.val,closedBall_subset_closedBall hn p.2.2.property⟩)

/-- SAME actual map and old packet, a smaller certified collar and literal
parameter inclusion into the old collar, with ENTIRE physical image in caller V. -/
structure ControlledCollarShrink (B : CollarBundle X) (V : Set X) where
  collar : TwoSidedAttachingCollar B.P B.selected.annular B.selected.foot
    B.selected.product B.selected.cell B.selected.overlap
  eps_lt : collar.room.eps<B.selected.collar.room.eps
  eta_lt : collar.room.eta<B.selected.collar.room.eta
  agreement : ∀ p : CollarParameters collar.room.eps collar.room.eta,
    bundleMap B collar.room.eps collar.room.eta p=
      bundleMap B B.selected.collar.room.eps B.selected.collar.room.eta
        (parameterInclusion eps_lt.le eta_lt.le p)
  image_in : MapsTo (bundleMap B collar.room.eps collar.room.eta) univ V

def controlledCollarShrinkTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (B : CollarBundle X) (V : Set X),IsOpen V → range (bundleCore B)⊆V →
    Nonempty (ControlledCollarShrink B V)

end Poincare4D.ActualOriginalFiniteCollars
#print axioms Poincare4D.ActualOriginalFiniteCollars.controlledCollarShrinkTarget
