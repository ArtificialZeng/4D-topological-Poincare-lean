import Poincare4D.ParentTubeRescaling

/-! The full finite attaching tubes lift into a common open four-dimensional
parent region. Both old and actual parent maps are open embeddings, and all
complete trace equations and whole-source physical-boundary comparisons hold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteKinkAttachmentAtlas
open Set Metric Topology ContinuousMap Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkGeneratorTubes (radius radius_pos radius_lt CommonSpace oldMap actualMap oldRangeHomeomorph)
variable {n:ℕ} (sign:Fin n→Bool)

abbrev RescalingPiece (k:Fin n) :=
  RescalingSource (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le

def parentCommonSet (k:Fin n) : Set (RescalingPiece sign k) :=
  {p | (⟨k,parentRescaledMap (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le p⟩:
    Σj,Space (sign j))∈range (oldMap sign)}

theorem isOpen_parentCommonSet (k:Fin n) : IsOpen (parentCommonSet sign k) :=
  (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).isOpen_range.preimage
    ((@continuous_sigmaMk (Fin n) (fun j=>Space (sign j)) (fun _=>inferInstance) k).comp (isOpenEmbedding_parentRescaledMap (sign k) (radius sign k)
      (radius_pos sign k) (radius_lt sign k).le).continuous)

abbrev ParentCommonPiece (k:Fin n) := parentCommonSet sign k
abbrev ParentCommon := Σk:Fin n,ParentCommonPiece sign k

def commonParentOld (k:Fin n) : ParentCommonPiece sign k→Space (sign k) :=
  parentOldMap (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le ∘ Subtype.val

def commonParentScaled (k:Fin n) : ParentCommonPiece sign k→Space (sign k) :=
  parentRescaledMap (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le ∘ Subtype.val

theorem isOpenEmbedding_commonParentOld (k:Fin n) : IsOpenEmbedding (commonParentOld sign k) :=
  (isOpenEmbedding_parentOldMap (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le).comp
    (isOpen_parentCommonSet sign k).isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_commonParentScaled (k:Fin n) : IsOpenEmbedding (commonParentScaled sign k) :=
  (isOpenEmbedding_parentRescaledMap (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le).comp
    (isOpen_parentCommonSet sign k).isOpenEmbedding_subtypeVal

def parentOldSigma : ParentCommon sign→Σk,Space (sign k) := fun p=>⟨p.1,commonParentOld sign p.1 p.2⟩
def parentScaledSigma : ParentCommon sign→Σk,Space (sign k) := fun p=>⟨p.1,commonParentScaled sign p.1 p.2⟩

theorem isOpenEmbedding_parentOldSigma : IsOpenEmbedding (parentOldSigma sign) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n) (fun k=>ParentCommonPiece sign k) (fun k=>Space (sign k)) id (fun k=>commonParentOld sign k))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr
    (fun k=>isOpenEmbedding_commonParentOld sign k)

theorem isOpenEmbedding_parentScaledSigma : IsOpenEmbedding (parentScaledSigma sign) := by
  change IsOpenEmbedding (@Sigma.map (Fin n) (Fin n) (fun k=>ParentCommonPiece sign k) (fun k=>Space (sign k)) id (fun k=>commonParentScaled sign k))
  exact (Topology.isOpenEmbedding_sigmaMap injective_id).mpr
    (fun k=>isOpenEmbedding_commonParentScaled sign k)

def parentCoordinates : ParentCommon sign→CommonSpace sign :=
  fun p=>(oldRangeHomeomorph sign).symm ⟨parentScaledSigma sign p,p.2.2⟩

theorem parentCoordinates_spec (p:ParentCommon sign) :
    oldMap sign (parentCoordinates sign p)=parentScaledSigma sign p :=
  congrArg Subtype.val ((oldRangeHomeomorph sign).apply_symm_apply _)

theorem isOpenEmbedding_parentCoordinates : IsOpenEmbedding (parentCoordinates sign) :=
  (oldRangeHomeomorph sign).symm.isOpenEmbedding.comp
    (TwoKinkAtlas.isOpenEmbedding_intoSubset (parentScaledSigma sign)
      (isOpenEmbedding_parentScaledSigma sign) (range (oldMap sign)) (fun p=>p.2.2))

def parentNewMap : ParentCommon sign→FiniteKinkPlumbing.Space sign := actualMap sign ∘ parentCoordinates sign

theorem isOpenEmbedding_parentNewMap : IsOpenEmbedding (parentNewMap sign) :=
  (FiniteKinkGeneratorTubes.isOpenEmbedding_actualMap sign).comp (isOpenEmbedding_parentCoordinates sign)

theorem rescaled_attach_eq_oldTube (m:ℕ) (k:Fin n) (a:FiniteKinkPorts.OuterTorus m) :
    (⟨k,BoundaryTubeMarking.attachMap (sign k)
      (rescaledMark (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le (oldTorus m a))⟩:
      Σj,Space (sign j))=
      FiniteKinkGeneratorTubes.oldTube sign k
        (FiniteOuterCoordinates.torusCoordinates m (radius sign k) (radius_pos sign k) a) := by
  apply congrArg (Sigma.mk k)
  change (BoundaryProtectedTube.tube (sign k)
    (BoundaryTubeMarking.circleCoordinate (oldTorus m a).1,
      BoundaryTubeMarking.diskScale normalRadius (BoundaryProtectedTube.radius (sign k))
        (by norm_num) (BoundaryProtectedTube.radius_pos (sign k))
          (rescaledMark (sign k) (radius sign k) (radius_pos sign k) (radius_lt sign k).le (oldTorus m a)).2):Space (sign k))=_
  apply congrArg (fun p:BoundaryProtectedTube.SolidTorus (sign k)=>(BoundaryProtectedTube.tube (sign k) p:Space (sign k)))
  apply Prod.ext
  · exact oldTorus_angle m a
  · apply Subtype.ext
    change (BoundaryProtectedTube.radius (sign k)/normalRadius) •
        ((radius sign k/BoundaryProtectedTube.radius (sign k)) • (a.2:Plane))=
      (radius sign k/normalRadius) • (a.2:Plane)
    rw [smul_smul]
    congr 1
    field_simp [(BoundaryProtectedTube.radius_pos (sign k)).ne']

def parentCommonMark (count:Fin n→ℕ) (a:FiniteKinkMarkedAttachment.Trace count) : ParentCommon sign :=
  ⟨a.1,⟨rescalingMark (sign a.1) (radius sign a.1) (radius_pos sign a.1) (radius_lt sign a.1).le
      (oldTorus (count a.1) a.2),by
    change (⟨a.1,parentRescaledMap _ _ _ _ (rescalingMark _ _ _ _ _)⟩:Σj,Space (sign j))∈range (oldMap sign)
    rw [parentRescaledMap_mark,rescaled_attach_eq_oldTube]
    exact FiniteKinkGeneratorTubes.oldTube_mem_common sign a.1 _⟩⟩

theorem parentOldSigma_mark (count:Fin n→ℕ) (a:FiniteKinkMarkedAttachment.Trace count) :
    parentOldSigma sign (parentCommonMark sign count a)=
      ⟨a.1,BoundaryTubeMarking.attachMap (sign a.1) (oldTorus (count a.1) a.2)⟩ := by
  apply congrArg (Sigma.mk a.1)
  exact parentOldMap_mark _ _ _ _ _

theorem parentCoordinates_mark (count:Fin n→ℕ) (a:FiniteKinkMarkedAttachment.Trace count) :
    parentCoordinates sign (parentCommonMark sign count a)=FiniteKinkGeneratorTubes.coordinateLift sign a.1
      (FiniteOuterCoordinates.torusCoordinates (count a.1) (radius sign a.1) (radius_pos sign a.1) a.2) := by
  apply (FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap sign).injective
  rw [parentCoordinates_spec,FiniteKinkGeneratorTubes.coordinateLift_spec]
  change (⟨a.1,parentRescaledMap _ _ _ _ (rescalingMark _ _ _ _ _)⟩:Σj,Space (sign j))=_
  rw [parentRescaledMap_mark]
  exact rescaled_attach_eq_oldTube sign (count a.1) a.1 a.2

theorem parentNewMap_mark (count:Fin n→ℕ) (a:FiniteKinkMarkedAttachment.Trace count) :
    parentNewMap sign (parentCommonMark sign count a)=FiniteKinkMarkedAttachment.parentMark
      (FiniteKinkActualChildren.attachMap sign count) a := by
  change actualMap sign (parentCoordinates sign (parentCommonMark sign count a))=_
  rw [parentCoordinates_mark]
  rfl

/-- Full-source literal-boundary correspondence of the two ambient parent
maps, proved from time zero and the genuine common quotient coordinates. -/
theorem parent_boundary_iff (p:ParentCommon sign) :
    parentOldSigma sign p∈FiniteKinkGeneratorTubes.modelBoundary sign ↔
      parentNewMap sign p∈FiniteKinkBoundary.boundarySet sign := by
  change parentOldSigma sign p∈FiniteKinkGeneratorTubes.modelBoundary sign ↔
    actualMap sign (parentCoordinates sign p)∈FiniteKinkBoundary.boundarySet sign
  rw [FiniteKinkGeneratorTubes.actualMap_mem_boundary_iff,parentCoordinates_spec]
  change parentOldMap _ _ _ _ p.2.val∈GlobalPlumbingBoundaryDefs.boundarySet (sign p.1) ↔
    parentRescaledMap _ _ _ _ p.2.val∈GlobalPlumbingBoundaryDefs.boundarySet (sign p.1)
  exact rescaling_boundary_iff _ _ _ _ _
end Poincare4D.FiniteKinkAttachmentAtlas
