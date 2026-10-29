import OriginalPatchGeometryTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars
open ActualOriginalAttachingCollar ActualOriginalOpenWindows ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}

/-- ONLY native tube-to-cell transition graph edges. Physical-image equality
is not the definition of this relation or its generated equivalence. -/
def GlueEdge (L : WindowLocalizedResidualTubes D B H) : PatchPoint L → PatchPoint L → Prop
  | ⟨Sum.inl t,u⟩,⟨Sum.inr j,v⟩ =>
      tubeMap D t u.val∈interior (jointCells J.mixed J.capSelf J.opposingSelf j) ∧
      v.val=cellChart J j (tubeMap D t u.val)
  | _,_ => False

def glueSetoid (L : WindowLocalizedResidualTubes D B H) : Setoid (PatchPoint L) :=
  Relation.EqvGen.setoid (GlueEdge L)

abbrev PatchQuotient (L : WindowLocalizedResidualTubes D B H) := Quotient (glueSetoid L)

def capZeroPoint (L : WindowLocalizedResidualTubes D B H) (z : capResidual J) : PatchPoint L :=
  ⟨Sum.inl true,⟨(z.val,0),⟨L.capRef.tube.source_contains z.property,mem_ball_self L.capRef.tube.radius_pos⟩⟩⟩

def opposingZeroPoint (L : WindowLocalizedResidualTubes D B H) (z : opposingResidual J) : PatchPoint L :=
  ⟨Sum.inl false,⟨(z.val,0),⟨L.opposingRef.tube.source_contains z.property,mem_ball_self L.opposingRef.tube.radius_pos⟩⟩⟩

abbrev InnerParameters (L : WindowLocalizedResidualTubes D B H) (i : BranchIndex cap g S C) :=
  CollarParameters (L.inner i).collar.room.eps (L.inner i).collar.room.eta

def innerMap (L : WindowLocalizedResidualTubes D B H) (i : BranchIndex cap g S C) : InnerParameters L i → X :=
  bundleMap (innerBundle D H i) (L.inner i).collar.room.eps (L.inner i).collar.room.eta

/-- Actual graph quotient topology and original POINTWISE zero/source/collar
marks. This is not canonical kinky-handle recognition or prescribed framing. -/
structure MarkedPatchGluing (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (N : PhysicalOpenNeighborhood D B H L) where
  geometry : PatchGeometry D B H L N
  relation_iff : ∀ p q,glueSetoid L p q ↔ physical L p=physical L q
  toPhysical : PatchQuotient L ≃ₜ openPlumbingUnion L
  toPhysical_mk : ∀ p,(toPhysical (Quotient.mk (glueSetoid L) p)).val=physical L p
  patch_openEmbedding : ∀ i,IsOpenEmbedding
    (fun u : patchDomain L i => Quotient.mk (glueSetoid L) (⟨i,u⟩ : PatchPoint L))
  cap_zero_mark : ∀ z : capResidual J,(toPhysical (Quotient.mk (glueSetoid L) (capZeroPoint L z))).val=cap z.val
  opposing_zero_mark : ∀ z : opposingResidual J,(toPhysical (Quotient.mk (glueSetoid L) (opposingZeroPoint L z))).val=g z.val
  foot_axis_mark : ∀ i (z : ℂ),z∈ball (branchBundle D i (B i)).center
      (branchBundle D i (B i)).P.plumbing.radius →
    ∃ v : openPolydisk (cellRadius J i.1),
      v.val=(if i.2 then (0,z-(branchBundle D i (B i)).center) else (z-(branchBundle D i (B i)).center,0)) ∧
      (toPhysical (Quotient.mk (glueSetoid L) (⟨Sum.inr i.1,v⟩ : PatchPoint L))).val=
        (branchBundle D i (B i)).d z
  inner_interior : ∀ i (p : InnerParameters L i),
    innerMap L i p∈interior (jointCells J.mixed J.capSelf J.opposingSelf i.1) ↔ (p.2.1:ℝ)<0
  inner_frontier : ∀ i (p : InnerParameters L i),
    innerMap L i p∈frontier (jointCells J.mixed J.capSelf J.opposingSelf i.1) ↔ (p.2.1:ℝ)=0
  inner_tube_mark : ∀ i (p : InnerParameters L i),∃ u : tubeSource L (branchIsCap i),
    tubeMap D (branchIsCap i) u.val=innerMap L i p ∧
    (toPhysical (Quotient.mk (glueSetoid L) (⟨Sum.inl (branchIsCap i),u⟩ : PatchPoint L))).val=innerMap L i p
  inner_graph : ∀ i (p : InnerParameters L i),(p.2.1:ℝ)<0 →
    ∃ (u : tubeSource L (branchIsCap i)) (v : openPolydisk (cellRadius J i.1)),
      tubeMap D (branchIsCap i) u.val=innerMap L i p ∧
      cellInverse J i.1 v.val=innerMap L i p ∧
      glueSetoid L (⟨Sum.inl (branchIsCap i),u⟩ : PatchPoint L) ⟨Sum.inr i.1,v⟩

def markedPatchGluingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (D : ResidualTubePair cap g S C J) (B : ∀ i,BranchPacket D i)
    (H : SeparatedOriginalCollars D B) (L : WindowLocalizedResidualTubes D B H)
    (N : PhysicalOpenNeighborhood D B H L),Nonempty (MarkedPatchGluing D B H L N)

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.markedPatchGluingTarget
