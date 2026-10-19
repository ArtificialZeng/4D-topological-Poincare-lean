import Poincare4D.BasedTubeGenerators
import Poincare4D.FiniteMarkedAttachment
import Poincare4D.SolidTorusCoordinates

/-! Two actual one-kink child blocks attached to the two genuinely different
parent-generator tubes. The quotient, embeddings and disk fillings are
constructed, not assumed. No zero-framing or manifold conclusion is input. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.TwoKinkActualChildren
open Set Metric Topology ContinuousMap Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkFundamentalGroup

abbrev Parent (parentSign : Bool→Bool) := TwoKinkPlumbing.Space parentSign

def attachMap (parentSign : Bool→Bool) (k : Bool) : C(OuterTorus,Parent parentSign) :=
  (TwoKinkGeneratorTubes.tube parentSign k).comp
    (BoundaryTubeMarking.torusCoordinates (TwoKinkGeneratorTubes.radius parentSign k)
      (TwoKinkGeneratorTubes.radius_pos parentSign k))

theorem isClosedEmbedding_attachMap (parentSign : Bool→Bool) (k : Bool) :
    IsClosedEmbedding (attachMap parentSign k) :=
  (TwoKinkGeneratorTubes.isClosedEmbedding_tube parentSign k).comp
    (BoundaryTubeMarking.torusCoordinates (TwoKinkGeneratorTubes.radius parentSign k)
      (TwoKinkGeneratorTubes.radius_pos parentSign k)).isClosedEmbedding

theorem disjoint_attachMaps (parentSign : Bool→Bool) :
    Pairwise (fun k j=>Disjoint (range (attachMap parentSign k)) (range (attachMap parentSign j))) := by
  intro k j hkj
  apply (TwoKinkGeneratorTubes.disjoint_tubes parentSign hkj).mono
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

theorem attachMap_core (parentSign : Bool→Bool) (k : Bool) (z : sphere (0:Plane) 3) :
    attachMap parentSign k (z,GlobalPlumbingCore.normalZero)=
      TwoKinkGeneratorTubes.coreCircle parentSign k (BoundaryTubeMarking.circleCoordinate z) := by
  change TwoKinkGeneratorTubes.tube parentSign k
    (BoundaryTubeMarking.torusCoordinates (TwoKinkGeneratorTubes.radius parentSign k)
      (TwoKinkGeneratorTubes.radius_pos parentSign k) (z,GlobalPlumbingCore.normalZero))=_
  rw [BoundaryTubeMarking.torusCoordinates_core]
  rfl

abbrev Next (parentSign childSign : Bool→Bool) :=
  FiniteMarkedAttachment.Space childSign (attachMap parentSign)

@[instance_reducible]
def nextTopology (parentSign childSign : Bool→Bool) : TopologicalSpace (Next parentSign childSign) :=
  inferInstance

attribute [instance] nextTopology

instance nextT2 (parentSign childSign : Bool→Bool) : T2Space (Next parentSign childSign) :=
  FiniteMarkedAttachment.t2Space childSign (attachMap parentSign)
    (fun k=>(isClosedEmbedding_attachMap parentSign k).injective) (disjoint_attachMaps parentSign)

instance nextCompact (parentSign childSign : Bool→Bool) : CompactSpace (Next parentSign childSign) :=
  FiniteMarkedAttachment.instCompactSpace childSign (attachMap parentSign)

def parentInclusion (parentSign childSign : Bool→Bool) : C(Parent parentSign,Next parentSign childSign) :=
  FiniteMarkedAttachment.parentInclusion childSign (attachMap parentSign)

def childInclusion (parentSign childSign : Bool→Bool) (k : Bool) :
    C(Space (childSign k),Next parentSign childSign) :=
  FiniteMarkedAttachment.childInclusion childSign (attachMap parentSign) k

theorem isClosedEmbedding_parentInclusion (parentSign childSign : Bool→Bool) :
    IsClosedEmbedding (parentInclusion parentSign childSign) :=
  FiniteMarkedAttachment.isClosedEmbedding_parentInclusion childSign (attachMap parentSign)
    (fun k=>(isClosedEmbedding_attachMap parentSign k).injective) (disjoint_attachMaps parentSign)

theorem isClosedEmbedding_childInclusion (parentSign childSign : Bool→Bool) (k : Bool) :
    IsClosedEmbedding (childInclusion parentSign childSign k) :=
  FiniteMarkedAttachment.isClosedEmbedding_childInclusion childSign (attachMap parentSign)
    (fun k=>(isClosedEmbedding_attachMap parentSign k).injective) (disjoint_attachMaps parentSign) k

theorem disjoint_child_images (parentSign childSign : Bool→Bool) :
    Pairwise (fun k j=>Disjoint (range (childInclusion parentSign childSign k))
      (range (childInclusion parentSign childSign j))) :=
  FiniteMarkedAttachment.disjoint_child_images childSign (attachMap parentSign)
    (fun k=>(isClosedEmbedding_attachMap parentSign k).injective) (disjoint_attachMaps parentSign)

def markedParent (parentSign : Bool→Bool) : C(FiniteMarkedAttachment.Trace Bool,Parent parentSign) :=
  ⟨FiniteMarkedAttachment.parentMark (attachMap parentSign),
    FiniteMarkedAttachment.continuous_parentMark (attachMap parentSign)⟩

def traceCore (k : Bool) : C(CellBoundary 2,FiniteMarkedAttachment.Trace Bool) :=
  ⟨fun s=>⟨k,GlobalPlumbingFilling.attachingCoreParameter s⟩,
    continuous_sigmaMk.comp GlobalPlumbingFilling.attachingCoreParameter.continuous⟩

def childCore (childSign : Bool→Bool) (k : Bool) :
    C(ClosedCell 2,FiniteMarkedAttachment.Children childSign) :=
  ⟨fun x=>⟨k,GlobalPlumbingFilling.coreDisk (childSign k) x⟩,
    continuous_sigmaMk.comp (GlobalPlumbingFilling.coreDisk (childSign k)).continuous⟩

theorem childCore_boundary (childSign : Bool→Bool) (k : Bool) (s : CellBoundary 2) :
    childCore childSign k (cellBoundaryInclusion 2 s)=
      FiniteMarkedAttachment.childMark childSign (traceCore k s) := by
  change (⟨k,GlobalPlumbingFilling.coreDisk (childSign k) (cellBoundaryInclusion 2 s)⟩ :
    FiniteMarkedAttachment.Children childSign)=_
  rw [GlobalPlumbingFilling.coreDisk_boundary]
  rfl

def coreFilling (parentSign childSign : Bool→Bool) (k : Bool) : C(ClosedCell 2,Next parentSign childSign) :=
  KinkyGeneratorFilling.adjunctionCoreFilling (FiniteMarkedAttachment.childMark childSign)
    (markedParent parentSign) (childCore childSign k)

set_option backward.isDefEq.respectTransparency false in
theorem coreFilling_boundary (parentSign childSign : Bool→Bool) (k : Bool) (s : CellBoundary 2) :
    coreFilling parentSign childSign k (cellBoundaryInclusion 2 s)=
      parentInclusion parentSign childSign
        (TwoKinkGeneratorTubes.coreCircle parentSign k (BoundaryTubeMarking.boundaryCircleHomeomorph s)) := by
  calc
    coreFilling parentSign childSign k (cellBoundaryInclusion 2 s)=
        KinkyGeneratorFilling.attachedBoundary (FiniteMarkedAttachment.childMark childSign)
          (markedParent parentSign) (traceCore k) s :=
      KinkyGeneratorFilling.adjunctionCoreFilling_boundary (FiniteMarkedAttachment.childMark childSign)
        (markedParent parentSign) (childCore childSign k) (traceCore k) (childCore_boundary childSign k) s
    _=_ := by
      change parentInclusion parentSign childSign (attachMap parentSign k
        (GlobalPlumbingFilling.boundaryParameter s,GlobalPlumbingCore.normalZero))=
        parentInclusion parentSign childSign (TwoKinkGeneratorTubes.coreCircle parentSign k
          (BoundaryTubeMarking.boundaryCircleHomeomorph s))
      rw [attachMap_core,BoundaryTubeMarking.boundaryCircleHomeomorph_apply]

set_option backward.isDefEq.respectTransparency false in
theorem attached_centerCircle_nullhomotopic (parentSign childSign : Bool→Bool) (k : Bool) :
    ((parentInclusion parentSign childSign).comp (TwoKinkGeneratorTubes.coreCircle parentSign k)).Nullhomotopic := by
  have hn:=KinkyGeneratorFilling.attachedBoundary_nullhomotopic
    (FiniteMarkedAttachment.childMark childSign) (markedParent parentSign) (childCore childSign k)
    (traceCore k) (childCore_boundary childSign k)
  have he : KinkyGeneratorFilling.attachedBoundary (FiniteMarkedAttachment.childMark childSign)
      (markedParent parentSign) (traceCore k)=
      ((parentInclusion parentSign childSign).comp (TwoKinkGeneratorTubes.coreCircle parentSign k)).comp
        BoundaryTubeMarking.boundaryCircleHomeomorph := by
    ext s
    change parentInclusion parentSign childSign (attachMap parentSign k
      (GlobalPlumbingFilling.boundaryParameter s,GlobalPlumbingCore.normalZero))=
      parentInclusion parentSign childSign (TwoKinkGeneratorTubes.coreCircle parentSign k
        (BoundaryTubeMarking.boundaryCircleHomeomorph s))
    rw [attachMap_core,BoundaryTubeMarking.boundaryCircleHomeomorph_apply]
  rw [he] at hn
  have h:=hn.comp_left (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle,CellBoundary 2))
  have heq : (((parentInclusion parentSign childSign).comp (TwoKinkGeneratorTubes.coreCircle parentSign k)).comp
      BoundaryTubeMarking.boundaryCircleHomeomorph).comp
        (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle,CellBoundary 2))=
      (parentInclusion parentSign childSign).comp (TwoKinkGeneratorTubes.coreCircle parentSign k) := by
    ext z
    exact congrArg ((parentInclusion parentSign childSign).comp (TwoKinkGeneratorTubes.coreCircle parentSign k))
      (BoundaryTubeMarking.boundaryCircleHomeomorph.apply_symm_apply z)
  rw [heq] at h
  exact h
end Poincare4D.TwoKinkActualChildren
