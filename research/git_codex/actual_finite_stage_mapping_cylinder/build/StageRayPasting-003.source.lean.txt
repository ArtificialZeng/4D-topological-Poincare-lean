import StageRayPieces

/-! Continuous pasting on the actual original Stage boundary pieces.
The geometric seam obligation is named explicitly until its producer is supplied. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder
variable (T : LevelTree) (N : ℕ)

abbrev indexIn (i : BlockIndex T N) := localIn T N i.1 i.2 (Nat.le_of_lt_succ i.1.isLt)

def blockRayIn (i : BlockIndex T N) :
    C(LocalBoundary T N i.1 i.2 × I,Stage T N) :=
  (stageBlock T N i.1 (Nat.le_of_lt_succ i.1.isLt) i.2).comp (localRay T N i.1 i.2)

def rangeCoordinates (i : BlockIndex T N) : LocalBoundary T N i.1 i.2 ≃ₜ piece T N i :=
  (isClosedEmbedding_localIn T N i.1 i.2 (Nat.le_of_lt_succ i.1.isLt)).isEmbedding.toHomeomorph

theorem rangeCoordinates_apply (i : BlockIndex T N) (a : LocalBoundary T N i.1 i.2) :
    (rangeCoordinates T N i a).val = indexIn T N i a := rfl

theorem rangeCoordinates_symm_apply (i : BlockIndex T N) (a : piece T N i) :
    indexIn T N i ((rangeCoordinates T N i).symm a) = a.val :=
  congrArg Subtype.val ((rangeCoordinates T N i).apply_symm_apply a)

def cylinderPiece (i : BlockIndex T N) : Set (PositiveBoundary T N × I) :=
  Prod.fst ⁻¹' piece T N i

def pieceCoordinates (i : BlockIndex T N) :
    C(cylinderPiece T N i,LocalBoundary T N i.1 i.2 × I) :=
  ⟨fun p => ((rangeCoordinates T N i).symm ⟨p.val.1,p.property⟩,p.val.2),
    ((rangeCoordinates T N i).symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val)⟩

def rayPieceMap (i : BlockIndex T N) : C(cylinderPiece T N i,Stage T N) :=
  (blockRayIn T N i).comp (pieceCoordinates T N i)

theorem cylinderPiece_cover : ⋃ i : BlockIndex T N, cylinderPiece T N i = univ := by
  ext p
  simp only [cylinderPiece,mem_iUnion,mem_preimage,mem_univ,iff_true]
  have h : p.1 ∈ ⋃ i : BlockIndex T N, piece T N i := by rw [piece_cover]; trivial
  exact mem_iUnion.mp h

theorem cylinderPiece_closed (i : BlockIndex T N) : IsClosed (cylinderPiece T N i) :=
  (isClosed_piece T N i).preimage continuous_fst

/-- Exact equality of the actual rays on shared original boundary points.
This is not assumed in the final Stage target. -/
def RayCompatible : Prop :=
  ∀ (i j : BlockIndex T N) (a : LocalBoundary T N i.1 i.2)
    (b : LocalBoundary T N j.1 j.2), indexIn T N i a = indexIn T N j b →
    ∀ t : I, blockRayIn T N i (a,t) = blockRayIn T N j (b,t)

variable (h : RayCompatible T N)

include h in
theorem rayPiece_agree (i j : BlockIndex T N) (p : PositiveBoundary T N × I)
    (hi : p ∈ cylinderPiece T N i) (hj : p ∈ cylinderPiece T N j) :
    rayPieceMap T N i ⟨p,hi⟩ = rayPieceMap T N j ⟨p,hj⟩ := by
  apply h i j
  exact (rangeCoordinates_symm_apply T N i ⟨p.1,hi⟩).trans
    (rangeCoordinates_symm_apply T N j ⟨p.1,hj⟩).symm

/-- Conditional only on the visible geometric compatibility, not on existence
of a global map. The map is the actual finite closed-cover pasting. -/
def gluedRay : C(PositiveBoundary T N × I,Stage T N) where
  toFun := Set.liftCover (cylinderPiece T N) (fun i => rayPieceMap T N i)
    (rayPiece_agree T N h) (cylinderPiece_cover T N)
  continuous_toFun := by
    apply (locallyFinite_of_finite (cylinderPiece T N)).continuous
      (cylinderPiece_cover T N) (cylinderPiece_closed T N)
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    simpa +unfoldPartialApp only [Set.domRestrict,Set.liftCover_coe] using
      (rayPieceMap T N i).continuous

theorem gluedRay_piece (i : BlockIndex T N) (p : PositiveBoundary T N × I)
    (hp : p ∈ cylinderPiece T N i) :
    gluedRay T N h p = rayPieceMap T N i ⟨p,hp⟩ := by
  dsimp only [gluedRay,ContinuousMap.coe_mk]
  exact Set.liftCover_of_mem hp

theorem gluedRay_local (i : BlockIndex T N) (a : LocalBoundary T N i.1 i.2) (t : I) :
    gluedRay T N h (indexIn T N i a,t) = blockRayIn T N i (a,t) := by
  rw [gluedRay_piece T N h i _ (show indexIn T N i a ∈ piece T N i from ⟨a,rfl⟩)]
  change blockRayIn T N i ((rangeCoordinates T N i).symm ⟨indexIn T N i a,⟨a,rfl⟩⟩,t) = _
  have he : (⟨indexIn T N i a,⟨a,rfl⟩⟩ : piece T N i) = rangeCoordinates T N i a := rfl
  rw [he,(rangeCoordinates T N i).symm_apply_apply]

theorem gluedRay_one (a : PositiveBoundary T N) : gluedRay T N h (a,1) = a.val := by
  have ha : a ∈ ⋃ i : BlockIndex T N, piece T N i := by rw [piece_cover]; trivial
  obtain ⟨i,b,hb⟩ := mem_iUnion.mp ha
  rw [←hb,gluedRay_local]
  change stageBlock T N i.1 _ i.2 (localRay T N i.1 i.2 (b,1)) = _
  rw [localRay_one]
  rfl

end Poincare4D.ActualFiniteStageRays
