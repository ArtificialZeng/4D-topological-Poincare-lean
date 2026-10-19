import Poincare4D.BoundaryTubeMarking
import Poincare4D.GlobalPlumbingFilling
import Poincare4D.BoundaryPeriodicGenerator

/-!
An actual marked child plumbing is attached to the actual protected tubular
mark of the parent's generating circle.  The actual child core disk fills
that circle in the quotient; the proved generator equivalence then makes
the whole parent inclusion nullhomotopic.  No stage simple connectivity,
local injectivity, core filling, or generator hypothesis is an input.
-/

noncomputable section

namespace Poincare4D.ActualPlumbingAttachment

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing

def attachingMap (parentNegative : Bool) : C(OuterTorus, Space parentNegative) :=
  ⟨BoundaryTubeMarking.attachMap parentNegative,
    (BoundaryTubeMarking.isClosedEmbedding_attachMap parentNegative).continuous⟩

theorem isClosedEmbedding_attachingMap (parentNegative : Bool) :
    IsClosedEmbedding (attachingMap parentNegative) :=
  BoundaryTubeMarking.isClosedEmbedding_attachMap parentNegative

/-- The child and the parent are both the actual compact plumbing spaces. -/
abbrev Next (parentNegative childNegative : Bool) :=
  AdjunctionSpace (outerMark childNegative) (attachingMap parentNegative)

instance instT2SpaceNext (parentNegative childNegative : Bool) :
    T2Space (Next parentNegative childNegative) :=
  Manifold.Attachment.adjunction_t2Space (outerMark childNegative) (attachingMap parentNegative)
    (isClosedEmbedding_outerMark childNegative).injective
    (isClosedEmbedding_attachingMap parentNegative).injective
    (isClosedEmbedding_outerMark childNegative).continuous
    (attachingMap parentNegative).continuous

instance instCompactSpaceNext (parentNegative childNegative : Bool) :
    CompactSpace (Next parentNegative childNegative) :=
  (isQuotientMap_adjunctionMk (outerMark childNegative) (attachingMap parentNegative)).surjective.compactSpace
    (continuous_adjunctionMk (outerMark childNegative) (attachingMap parentNegative))

def childInclusion (parentNegative childNegative : Bool) :
    C(Space childNegative, Next parentNegative childNegative) :=
  ⟨adjunctionCell (outerMark childNegative) (attachingMap parentNegative),
    continuous_adjunctionCell (outerMark childNegative) (attachingMap parentNegative)⟩

def parentInclusion (parentNegative childNegative : Bool) :
    C(Space parentNegative, Next parentNegative childNegative) :=
  ⟨adjunctionLower (i := outerMark childNegative) (attachingMap parentNegative),
    continuous_adjunctionLower (outerMark childNegative) (attachingMap parentNegative)⟩

theorem isClosedEmbedding_childInclusion (parentNegative childNegative : Bool) :
    IsClosedEmbedding (childInclusion parentNegative childNegative) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionCell (outerMark childNegative) (attachingMap parentNegative)
    (isClosedEmbedding_outerMark childNegative).injective
    (isClosedEmbedding_attachingMap parentNegative).injective
    (isClosedEmbedding_outerMark childNegative).continuous
    (attachingMap parentNegative).continuous

theorem isClosedEmbedding_parentInclusion (parentNegative childNegative : Bool) :
    IsClosedEmbedding (parentInclusion parentNegative childNegative) :=
  Manifold.Attachment.isClosedEmbedding_adjunctionLower (outerMark childNegative) (attachingMap parentNegative)
    (isClosedEmbedding_outerMark childNegative).injective
    (isClosedEmbedding_attachingMap parentNegative).injective
    (isClosedEmbedding_outerMark childNegative).continuous
    (attachingMap parentNegative).continuous

theorem attaching_coherence (parentNegative childNegative : Bool) (a : OuterTorus) :
    childInclusion parentNegative childNegative (outerMark childNegative a) =
      parentInclusion parentNegative childNegative (BoundaryTubeMarking.attachMap parentNegative a) :=
  adjunction_coherence (outerMark childNegative) (attachingMap parentNegative) a

def retainedOuterMark (parentNegative childNegative : Bool) :
    OuterTorus → Next parentNegative childNegative :=
  parentInclusion parentNegative childNegative ∘ outerMark parentNegative

theorem isClosedEmbedding_retainedOuterMark (parentNegative childNegative : Bool) :
    IsClosedEmbedding (retainedOuterMark parentNegative childNegative) :=
  (isClosedEmbedding_parentInclusion parentNegative childNegative).comp
    (isClosedEmbedding_outerMark parentNegative)

theorem disjoint_retainedOuterMark_child (parentNegative childNegative : Bool) :
    Disjoint (range (retainedOuterMark parentNegative childNegative))
      (range (childInclusion parentNegative childNegative)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨x,hx⟩
  obtain ⟨a,_,ha⟩ := (adjunction_cell_eq_lower_iff (outerMark childNegative)
    (attachingMap parentNegative) (isClosedEmbedding_attachingMap parentNegative).injective
      x (outerMark parentNegative p)).mp hx
  exact BoundaryTubeMarking.attachMap_ne_outerMark parentNegative a p ha

/-- This filling is the actual child core followed by the actual quotient map. -/
def childCoreFilling (parentNegative childNegative : Bool) :
    C(ClosedCell 2, Next parentNegative childNegative) :=
  GlobalPlumbingFilling.attachedCoreFilling childNegative (attachingMap parentNegative)

theorem childCoreFilling_apply (parentNegative childNegative : Bool) (d : ClosedCell 2) :
    childCoreFilling parentNegative childNegative d =
      childInclusion parentNegative childNegative (GlobalPlumbingFilling.coreDisk childNegative d) := rfl

theorem childCoreFilling_boundary (parentNegative childNegative : Bool) (s : CellBoundary 2) :
    childCoreFilling parentNegative childNegative (cellBoundaryInclusion 2 s) =
      parentInclusion parentNegative childNegative
        (BoundaryPeriodicGenerator.spaceCircle parentNegative
          (BoundaryTubeMarking.boundaryCircleHomeomorph s)) := by
  rw [childCoreFilling, GlobalPlumbingFilling.attachedCoreFilling_boundary]
  change parentInclusion parentNegative childNegative
    (BoundaryTubeMarking.attachMap parentNegative
      (GlobalPlumbingFilling.boundaryParameter s, GlobalPlumbingCore.normalZero)) = _
  rw [BoundaryTubeMarking.attachMap_core, BoundaryTubeMarking.boundaryCircleHomeomorph_apply]

def parentCoreCircle (parentNegative childNegative : Bool) :
    C(loopCircle, Next parentNegative childNegative) :=
  (parentInclusion parentNegative childNegative).comp
    (BoundaryPeriodicGenerator.spaceCircle parentNegative)

theorem attachedBoundary_eq_parentCoreCircle (parentNegative childNegative : Bool) :
    KinkyGeneratorFilling.attachedBoundary (outerMark childNegative) (attachingMap parentNegative)
      GlobalPlumbingFilling.attachingCoreParameter =
        (parentCoreCircle parentNegative childNegative).comp
          (BoundaryTubeMarking.boundaryCircleHomeomorph : C(CellBoundary 2, loopCircle)) := by
  ext s
  change parentInclusion parentNegative childNegative
    (BoundaryTubeMarking.attachMap parentNegative
      (GlobalPlumbingFilling.boundaryParameter s, GlobalPlumbingCore.normalZero)) = _
  rw [BoundaryTubeMarking.attachMap_core]
  change parentInclusion parentNegative childNegative
    (BoundaryPeriodicGenerator.spaceCircle parentNegative
      (BoundaryTubeMarking.circleCoordinate (GlobalPlumbingFilling.boundaryParameter s))) =
    parentInclusion parentNegative childNegative
      (BoundaryPeriodicGenerator.spaceCircle parentNegative
        (BoundaryTubeMarking.boundaryCircleHomeomorph s))
  rw [BoundaryTubeMarking.boundaryCircleHomeomorph_apply]

/-- The child disk's proved radial nullhomotopy kills the actual entire
parent circle, after undoing the actual boundary-circle homeomorphism. -/
theorem parentCoreCircle_nullhomotopic (parentNegative childNegative : Bool) :
    (parentCoreCircle parentNegative childNegative).Nullhomotopic := by
  have h := GlobalPlumbingFilling.attachedCore_nullhomotopic childNegative (attachingMap parentNegative)
  rw [attachedBoundary_eq_parentCoreCircle] at h
  have hn := h.comp_left (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle, CellBoundary 2))
  have he : ((parentCoreCircle parentNegative childNegative).comp
      (BoundaryTubeMarking.boundaryCircleHomeomorph : C(CellBoundary 2, loopCircle))).comp
        (BoundaryTubeMarking.boundaryCircleHomeomorph.symm : C(loopCircle, CellBoundary 2)) =
          parentCoreCircle parentNegative childNegative := by
    ext z
    change parentCoreCircle parentNegative childNegative
      (BoundaryTubeMarking.boundaryCircleHomeomorph
        (BoundaryTubeMarking.boundaryCircleHomeomorph.symm z)) = _
    rw [Homeomorph.apply_symm_apply]
  rw [he] at hn
  exact hn

/-- The whole actual parent inclusion is nullhomotopic, using the already
proved actual generator equivalence. The next space need not be simply connected. -/
theorem parentInclusion_nullhomotopic (parentNegative childNegative : Bool) :
    (parentInclusion parentNegative childNegative).Nullhomotopic :=
  BoundaryPeriodicGenerator.nullhomotopic_of_coreCircle_comp parentNegative
    (parentInclusion parentNegative childNegative) (parentCoreCircle_nullhomotopic parentNegative childNegative)

theorem parentInclusion_kills_fundamentalGroup (parentNegative childNegative : Bool)
    (p : Space parentNegative) (g : FundamentalGroup (Space parentNegative) p) :
    FundamentalGroup.map (parentInclusion parentNegative childNegative) p g = 1 :=
  fundamentalGroup_map_eq_one_of_nullhomotopic (parentInclusion parentNegative childNegative)
    (parentInclusion_nullhomotopic parentNegative childNegative) p g

end Poincare4D.ActualPlumbingAttachment
