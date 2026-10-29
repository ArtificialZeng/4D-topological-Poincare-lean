import ControlledCollarShrinkTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteCollars
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalJointPlumbing ActualOriginalJointWholeSource ActualOriginalJointResidual
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualOriginalFootCell ActualOriginalAttachingCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}

abbrev BranchIndex (cap g : ℂ → X) (S C : Set ℂ) := JointIndex cap g S C × Bool

/-- The ORIGINAL branch types, splitting BOTH circles at each self image. -/
def BranchPacket (D : ResidualTubePair cap g S C J) : BranchIndex cap g S C → Type
  | (Sum.inl p,false) => SelectedBranchPacket (J.mixed.localData p) D.capFamily D.capTube (p.val.1) false
  | (Sum.inl p,true) => SelectedBranchPacket (J.mixed.localData p) D.opposingFamily D.opposingTube (p.val.2) true
  | (Sum.inr (Sum.inl q),false) => SelectedBranchPacket ((J.capSelf.localData q).localData) D.capFamily D.capTube (J.capSelf.leftPoint q) false
  | (Sum.inr (Sum.inl q),true) => SelectedBranchPacket ((J.capSelf.localData q).localData) D.capFamily D.capTube (J.capSelf.rightPoint q) true
  | (Sum.inr (Sum.inr q),false) => SelectedBranchPacket ((J.opposingSelf.localData q).localData) D.opposingFamily D.opposingTube (J.opposingSelf.leftPoint q) false
  | (Sum.inr (Sum.inr q),true) => SelectedBranchPacket ((J.opposingSelf.localData q).localData) D.opposingFamily D.opposingTube (J.opposingSelf.rightPoint q) true

/-- A generic carrier built from those LITERAL original dependent packets. -/
def branchBundle (D : ResidualTubePair cap g S C J) (i : BranchIndex cap g S C)
    (packet : BranchPacket D i) : CollarBundle X :=
  match i,packet with
  | (Sum.inl p,false),pkt => {
      f := cap,g := g,d := cap,A := S,B := C,S := S,
      R := capResidual J,U := D.capAmbient,x := p.val.1,y := p.val.2,
      center := p.val.1,q := cap p.val.1,P := J.mixed.localData p,F := D.capFamily,
      T := D.capTube,side := false,selected := pkt }
  | (Sum.inl p,true),pkt => {
      f := cap,g := g,d := g,A := S,B := C,S := C,
      R := opposingResidual J,U := D.opposingAmbient,x := p.val.1,y := p.val.2,
      center := p.val.2,q := cap p.val.1,P := J.mixed.localData p,F := D.opposingFamily,
      T := D.opposingTube,side := true,selected := pkt }
  | (Sum.inr (Sum.inl q),false),pkt => {
      f := cap,g := cap,d := cap,A := (J.capSelf.localData q).leftSource,B := (J.capSelf.localData q).rightSource,S := S,
      R := capResidual J,U := D.capAmbient,x := J.capSelf.leftPoint q,y := J.capSelf.rightPoint q,
      center := J.capSelf.leftPoint q,q := q.val,P := (J.capSelf.localData q).localData,F := D.capFamily,
      T := D.capTube,side := false,selected := pkt }
  | (Sum.inr (Sum.inl q),true),pkt => {
      f := cap,g := cap,d := cap,A := (J.capSelf.localData q).leftSource,B := (J.capSelf.localData q).rightSource,S := S,
      R := capResidual J,U := D.capAmbient,x := J.capSelf.leftPoint q,y := J.capSelf.rightPoint q,
      center := J.capSelf.rightPoint q,q := q.val,P := (J.capSelf.localData q).localData,F := D.capFamily,
      T := D.capTube,side := true,selected := pkt }
  | (Sum.inr (Sum.inr q),false),pkt => {
      f := g,g := g,d := g,A := (J.opposingSelf.localData q).leftSource,B := (J.opposingSelf.localData q).rightSource,S := C,
      R := opposingResidual J,U := D.opposingAmbient,x := J.opposingSelf.leftPoint q,y := J.opposingSelf.rightPoint q,
      center := J.opposingSelf.leftPoint q,q := q.val,P := (J.opposingSelf.localData q).localData,F := D.opposingFamily,
      T := D.opposingTube,side := false,selected := pkt }
  | (Sum.inr (Sum.inr q),true),pkt => {
      f := g,g := g,d := g,A := (J.opposingSelf.localData q).leftSource,B := (J.opposingSelf.localData q).rightSource,S := C,
      R := opposingResidual J,U := D.opposingAmbient,x := J.opposingSelf.leftPoint q,y := J.opposingSelf.rightPoint q,
      center := J.opposingSelf.rightPoint q,q := q.val,P := (J.opposingSelf.localData q).localData,F := D.opposingFamily,
      T := D.opposingTube,side := true,selected := pkt }

/-- Genuine disjoint physical OPEN neighborhoods and ENTIRE CLOSED collar
images. ALL old typed packets/choices remain parameters. Empty case included. -/
structure SeparatedOriginalCollars (D : ResidualTubePair cap g S C J)
    (B : ∀ i : BranchIndex cap g S C,BranchPacket D i) where
  index_finite : Finite (BranchIndex cap g S C)
  core_compact : ∀ i,IsCompact (range (bundleCore (branchBundle D i (B i))))
  core_disjoint : Pairwise (fun i j =>
    Disjoint (range (bundleCore (branchBundle D i (B i))))
      (range (bundleCore (branchBundle D j (B j)))))
  V : BranchIndex cap g S C → Set X
  V_open : ∀ i,IsOpen (V i)
  core_in : ∀ i,range (bundleCore (branchBundle D i (B i)))⊆V i
  V_disjoint : Pairwise (fun i j => Disjoint (V i) (V j))
  shrink : ∀ i,ControlledCollarShrink (branchBundle D i (B i)) (V i)
  images_disjoint : Pairwise (fun i j => Disjoint
    (range (bundleMap (branchBundle D i (B i)) (shrink i).collar.room.eps (shrink i).collar.room.eta))
    (range (bundleMap (branchBundle D j (B j)) (shrink j).collar.room.eps (shrink j).collar.room.eta)))
  compact_support : IsCompact (⋃ i,range (bundleMap (branchBundle D i (B i))
    (shrink i).collar.room.eps (shrink i).collar.room.eta))

def finiteOriginalCollarsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i),
      Nonempty (SeparatedOriginalCollars D B)

end Poincare4D.ActualOriginalFiniteCollars
#print axioms Poincare4D.ActualOriginalFiniteCollars.finiteOriginalCollarsTarget
