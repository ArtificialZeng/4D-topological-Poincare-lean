import Poincare4D.FiniteKinkMarkedAttachment
import Poincare4D.FiniteTubeGeneratorHomotopy

/-! An actual finite-kink parent with one independently sized finite-kink child
attached along each actual disjoint generator tube. The full quotient topology,
closed embeddings and child-core fillings are proved from concrete coordinates.
No preferred framing, manifold atlas, or standardness is assumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.FiniteKinkActualChildren
open Set Metric Topology ContinuousMap Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n : ℕ}

abbrev Parent (parentSign : Fin n→Bool) := FiniteKinkPlumbing.Space parentSign

def attachMap (parentSign : Fin n→Bool) (count : Fin n→ℕ) (k : Fin n) : C(FiniteKinkPorts.OuterTorus (count k),Parent parentSign) :=
  (FiniteKinkGeneratorTubes.tube parentSign k).comp
    (FiniteOuterCoordinates.torusCoordinates (count k) (FiniteKinkGeneratorTubes.radius parentSign k)
      (FiniteKinkGeneratorTubes.radius_pos parentSign k))

theorem isClosedEmbedding_attachMap (parentSign : Fin n→Bool) (count : Fin n→ℕ) (k : Fin n) :
    IsClosedEmbedding (attachMap parentSign count k) :=
  (FiniteKinkGeneratorTubes.isClosedEmbedding_tube parentSign k).comp
    (FiniteOuterCoordinates.torusCoordinates (count k) (FiniteKinkGeneratorTubes.radius parentSign k)
      (FiniteKinkGeneratorTubes.radius_pos parentSign k)).isClosedEmbedding

theorem disjoint_attachMaps (parentSign : Fin n→Bool) (count : Fin n→ℕ) :
    Pairwise (fun k j=>Disjoint (range (attachMap parentSign count k)) (range (attachMap parentSign count j))) := by
  intro k j hkj
  apply (FiniteKinkGeneratorTubes.disjoint_tubes parentSign hkj).mono
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,rfl⟩

theorem attachMap_core (parentSign : Fin n→Bool) (count : Fin n→ℕ) (k : Fin n) (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius (count k))) :
    attachMap parentSign count k (z,GlobalPlumbingCore.normalZero)=
      FiniteKinkGeneratorTubes.coreCircle parentSign k (FiniteOuterCoordinates.circleCoordinate (count k) z) := by
  change FiniteKinkGeneratorTubes.tube parentSign k
    (FiniteOuterCoordinates.torusCoordinates (count k) (FiniteKinkGeneratorTubes.radius parentSign k)
      (FiniteKinkGeneratorTubes.radius_pos parentSign k) (z,GlobalPlumbingCore.normalZero))=_
  rw [FiniteOuterCoordinates.torusCoordinates_core]
  rfl

abbrev Next (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) :=
  FiniteKinkMarkedAttachment.Space childSign (attachMap parentSign count)

@[instance_reducible]
def nextTopology (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) : TopologicalSpace (Next parentSign count childSign) :=
  inferInstance

attribute [instance] nextTopology

instance nextT2 (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) : T2Space (Next parentSign count childSign) :=
  FiniteKinkMarkedAttachment.t2Space childSign (attachMap parentSign count)
    (fun k=>(isClosedEmbedding_attachMap parentSign count k).injective) (disjoint_attachMaps parentSign count)

instance nextCompact (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) : CompactSpace (Next parentSign count childSign) :=
  FiniteKinkMarkedAttachment.instCompactSpace childSign (attachMap parentSign count)

def parentInclusion (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) : C(Parent parentSign,Next parentSign count childSign) :=
  FiniteKinkMarkedAttachment.parentInclusion childSign (attachMap parentSign count)

def childInclusion (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    C(FiniteKinkPlumbing.Space (childSign k),Next parentSign count childSign) :=
  FiniteKinkMarkedAttachment.childInclusion childSign (attachMap parentSign count) k

theorem isClosedEmbedding_parentInclusion (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) :
    IsClosedEmbedding (parentInclusion parentSign count childSign) :=
  FiniteKinkMarkedAttachment.isClosedEmbedding_parentInclusion childSign (attachMap parentSign count)
    (fun k=>(isClosedEmbedding_attachMap parentSign count k).injective) (disjoint_attachMaps parentSign count)

theorem isClosedEmbedding_childInclusion (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    IsClosedEmbedding (childInclusion parentSign count childSign k) :=
  FiniteKinkMarkedAttachment.isClosedEmbedding_childInclusion childSign (attachMap parentSign count)
    (fun k=>(isClosedEmbedding_attachMap parentSign count k).injective) (disjoint_attachMaps parentSign count) k

theorem disjoint_child_images (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) :
    Pairwise (fun k j=>Disjoint (range (childInclusion parentSign count childSign k))
      (range (childInclusion parentSign count childSign j))) :=
  FiniteKinkMarkedAttachment.disjoint_child_images childSign (attachMap parentSign count)
    (fun k=>(isClosedEmbedding_attachMap parentSign count k).injective) (disjoint_attachMaps parentSign count)

def markedParent (parentSign : Fin n→Bool) (count : Fin n→ℕ) : C(FiniteKinkMarkedAttachment.Trace count,Parent parentSign) :=
  ⟨FiniteKinkMarkedAttachment.parentMark (attachMap parentSign count),
    FiniteKinkMarkedAttachment.continuous_parentMark (attachMap parentSign count)⟩

def traceCore (count : Fin n→ℕ) (k : Fin n) : C(CellBoundary 2,FiniteKinkMarkedAttachment.Trace count) :=
  ⟨fun s=>⟨k,FiniteOuterCoordinates.attachingCoreParameter (count k) s⟩,
    continuous_sigmaMk.comp (FiniteOuterCoordinates.attachingCoreParameter (count k)).continuous⟩

def childCore (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    C(ClosedCell 2,FiniteKinkMarkedAttachment.Children childSign) :=
  ⟨fun x=>⟨k,FiniteOuterCoordinates.coreDisk (childSign k) x⟩,
    continuous_sigmaMk.comp (FiniteOuterCoordinates.coreDisk (childSign k)).continuous⟩

theorem childCore_boundary (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) (s : CellBoundary 2) :
    childCore count childSign k (cellBoundaryInclusion 2 s)=
      FiniteKinkMarkedAttachment.childMark childSign (traceCore count k s) := by
  change (⟨k,FiniteOuterCoordinates.coreDisk (childSign k) (cellBoundaryInclusion 2 s)⟩ :
    FiniteKinkMarkedAttachment.Children childSign)=_
  rw [FiniteOuterCoordinates.coreDisk_boundary]
  rfl

def coreFilling (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) : C(ClosedCell 2,Next parentSign count childSign) :=
  KinkyGeneratorFilling.adjunctionCoreFilling (FiniteKinkMarkedAttachment.childMark childSign)
    (markedParent parentSign count) (childCore count childSign k)

set_option backward.isDefEq.respectTransparency false in
theorem coreFilling_boundary (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) (s : CellBoundary 2) :
    coreFilling parentSign count childSign k (cellBoundaryInclusion 2 s)=
      parentInclusion parentSign count childSign
        (FiniteKinkGeneratorTubes.coreCircle parentSign k (BoundaryTubeMarking.boundaryCircleHomeomorph s)) := by
  calc
    coreFilling parentSign count childSign k (cellBoundaryInclusion 2 s)=
        KinkyGeneratorFilling.attachedBoundary (FiniteKinkMarkedAttachment.childMark childSign)
          (markedParent parentSign count) (traceCore count k) s :=
      KinkyGeneratorFilling.adjunctionCoreFilling_boundary (FiniteKinkMarkedAttachment.childMark childSign)
        (markedParent parentSign count) (childCore count childSign k) (traceCore count k) (childCore_boundary count childSign k) s
    _=_ := by
      change parentInclusion parentSign count childSign (attachMap parentSign count k
        (FiniteOuterCoordinates.boundaryParameter (count k) s,GlobalPlumbingCore.normalZero))=
        parentInclusion parentSign count childSign (FiniteKinkGeneratorTubes.coreCircle parentSign k
          (BoundaryTubeMarking.boundaryCircleHomeomorph s))
      rw [attachMap_core,FiniteOuterCoordinates.boundaryCircleHomeomorph_apply]

set_option backward.isDefEq.respectTransparency false in
theorem attached_centerCircle_nullhomotopic (parentSign : Fin n→Bool) (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    ((parentInclusion parentSign count childSign).comp (FiniteKinkGeneratorTubes.coreCircle parentSign k)).Nullhomotopic := by
  have hn:=KinkyGeneratorFilling.attachedBoundary_nullhomotopic
    (FiniteKinkMarkedAttachment.childMark childSign) (markedParent parentSign count) (childCore count childSign k)
    (traceCore count k) (childCore_boundary count childSign k)
  have he : KinkyGeneratorFilling.attachedBoundary (FiniteKinkMarkedAttachment.childMark childSign)
      (markedParent parentSign count) (traceCore count k)=
      ((parentInclusion parentSign count childSign).comp (FiniteKinkGeneratorTubes.coreCircle parentSign k)).comp
        BoundaryTubeMarking.boundaryCircleHomeomorph := by
    ext s
    change parentInclusion parentSign count childSign (attachMap parentSign count k
      (FiniteOuterCoordinates.boundaryParameter (count k) s,GlobalPlumbingCore.normalZero))=
      parentInclusion parentSign count childSign (FiniteKinkGeneratorTubes.coreCircle parentSign k
        (BoundaryTubeMarking.boundaryCircleHomeomorph s))
    rw [attachMap_core,FiniteOuterCoordinates.boundaryCircleHomeomorph_apply]
  rw [he] at hn
  have h:=hn.comp_left (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle,CellBoundary 2))
  have heq : (((parentInclusion parentSign count childSign).comp (FiniteKinkGeneratorTubes.coreCircle parentSign k)).comp
      BoundaryTubeMarking.boundaryCircleHomeomorph).comp
        (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle,CellBoundary 2))=
      (parentInclusion parentSign count childSign).comp (FiniteKinkGeneratorTubes.coreCircle parentSign k) := by
    ext z
    exact congrArg ((parentInclusion parentSign count childSign).comp (FiniteKinkGeneratorTubes.coreCircle parentSign k))
      (BoundaryTubeMarking.boundaryCircleHomeomorph.apply_symm_apply z)
  rw [heq] at h
  exact h

theorem attached_canonicalCircle_nullhomotopic (parentSign : Fin n→Bool)
    (count : Fin n→ℕ) (childSign : ∀k,Fin (count k)→Bool) (k : Fin n) :
    ((parentInclusion parentSign count childSign).comp
      (FiniteKinkCoreCircles.circleMap parentSign k)).Nullhomotopic := by
  obtain ⟨y,hy⟩ := attached_centerCircle_nullhomotopic parentSign count childSign k
  have h := (Homotopic.refl (parentInclusion parentSign count childSign)).comp
    (FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle parentSign k)
  exact ⟨y,h.symm.trans hy⟩
end Poincare4D.FiniteKinkActualChildren
