import B7PositiveFaceSelectedObjects

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7PositiveFaceCover
open B7PositiveRoot
open FiniteBranchingPlumbingTower (LevelTree)
open B7Roof (sign rootBlock positiveFace)

variable (Q : LevelTree) (k : Fin (Q.kinkCount 0 (FiniteBranchingPlumbingTower.rootVertex Q)))

abbrev H := roofPositiveFaceAdjunction Q

def roofU : Set ↥(positiveFace Q) := (H Q).symm ⁻¹' U (sign Q) k
def roofV : Set ↥(positiveFace Q) := (H Q).symm ⁻¹' V (sign Q) k

theorem roofU_open : IsOpen (roofU Q k) := (isOpen_U _ _).preimage (H Q).symm.continuous
theorem roofV_open : IsOpen (roofV Q k) := (isOpen_V _ _).preimage (H Q).symm.continuous

theorem roofCover : roofU Q k ∪ roofV Q k = univ := by
  change (H Q).symm ⁻¹' (U (sign Q) k ∪ V (sign Q) k) = _
  rw [cover,preimage_univ]

private def toRoofSubtype (A : Set (X (sign Q))) : ↥A ≃ₜ ↥((H Q).symm ⁻¹' A) :=
  (H Q).subtype (fun x => by
    change x ∈ A ↔ (H Q).symm (H Q x) ∈ A
    rw [Homeomorph.symm_apply_apply])

def roofUHomeo : ↥(U (sign Q) k) ≃ₜ ↥(roofU Q k) := toRoofSubtype Q _
def roofVHomeo : ↥(V (sign Q) k) ≃ₜ ↥(roofV Q k) := toRoofSubtype Q _

theorem roof_preimage_U :
    (H Q ∘ quotient (sign Q)) ⁻¹' roofU Q k =
      Sum.inl '' {c | UCell k c} ∪ range Sum.inr := by
  rw [← preimage_U (sign Q) k]
  ext z
  change (H Q).symm (H Q (quotient (sign Q) z)) ∈ U (sign Q) k ↔ _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem roof_preimage_V :
    (H Q ∘ quotient (sign Q)) ⁻¹' roofV Q k = Sum.inl '' {c | VCell k c} := by
  rw [← preimage_V (sign Q) k]
  ext z
  change (H Q).symm (H Q (quotient (sign Q) z)) ∈ V (sign Q) k ↔ _
  rw [Homeomorph.symm_apply_apply]
  rfl

def roofVRead : (TorusPhases × ↥middle) ≃ₜ ↥(roofV Q k) :=
  (VRead (sign Q) k).trans (roofVHomeo Q k)

def roofOverlapPiece (e : Bool) : Set ↥(positiveFace Q) :=
  (H Q).symm ⁻¹' overlapPiece (sign Q) k e

def roofOverlapRead (e : Bool) :
    (RimPort × ↥(overlapBand e)) ≃ₜ ↥(roofOverlapPiece Q k e) :=
  (overlapRead (sign Q) k e).trans (toRoofSubtype Q _)

theorem roofOverlap_union :
    roofOverlapPiece Q k false ∪ roofOverlapPiece Q k true = roofU Q k ∩ roofV Q k := by
  change (H Q).symm ⁻¹' (overlapPiece (sign Q) k false ∪ overlapPiece (sign Q) k true) = _
  rw [overlap_union]
  rfl

theorem roofOverlap_disjoint : Disjoint (roofOverlapPiece Q k false) (roofOverlapPiece Q k true) :=
  (overlap_disjoint (sign Q) k).preimage _

def roofWHomeo : ↥(U (sign Q) k ∩ V (sign Q) k) ≃ₜ ↥(roofU Q k ∩ roofV Q k) :=
  toRoofSubtype Q _

theorem roofOverlap_pathComponent (e : Bool) (p : RimPort × ↥(overlapBand e)) :
    pathComponent (roofWHomeo Q k (overlapIntoW (sign Q) k e p)) =
      Subtype.val ⁻¹' roofOverlapPiece Q k e := by
  ext y
  obtain ⟨z,rfl⟩ := (roofWHomeo Q k).surjective y
  have h : z ∈ pathComponent (overlapIntoW (sign Q) k e p) ↔ z ∈ overlapPieceIn (sign Q) k e := by
    rw [overlap_pathComponent]
  change Joined (roofWHomeo Q k (overlapIntoW (sign Q) k e p)) (roofWHomeo Q k z) ↔
    (H Q).symm (H Q z.val) ∈ overlapPiece (sign Q) k e
  rw [Homeomorph.symm_apply_apply]
  constructor
  · intro hj
    have hj' := hj.map (roofWHomeo Q k).symm.continuous
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at hj'
    exact h.mp hj'
  · intro hz
    exact (h.mpr hz).map (roofWHomeo Q k).continuous

theorem roofOverlap_marks_not_joined :
    ¬ Joined (roofWHomeo Q k (objectW (sign Q) k false))
      (roofWHomeo Q k (objectW (sign Q) k true)) := by
  intro hj
  obtain h := hj.map (roofWHomeo Q k).symm.continuous
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply] at h
  have hm : objectW (sign Q) k true ∈ pathComponent (objectW (sign Q) k false) := h
  rw [← overlapIntoW_object (sign Q) k false, overlap_pathComponent] at hm
  exact Set.disjoint_left.mp (overlap_disjoint (sign Q) k) hm (object_mem_piece (sign Q) k true)

def roofObject (e : Bool) : ↥(positiveFace Q) := H Q (object (sign Q) k e)

theorem roofObject_ne : roofObject Q k false ≠ roofObject Q k true := by
  intro h
  exact object_ne (sign Q) k ((H Q).injective h)

theorem roofObject_mem (e : Bool) : roofObject Q k e ∈ roofU Q k ∩ roofV Q k :=
  (roofWHomeo Q k (objectW (sign Q) k e)).2

def roofNativeUWhisker :
    Path (roofUHomeo Q k (objectU (sign Q) k false))
      (roofUHomeo Q k (objectU (sign Q) k true)) :=
  (nativeUWhisker (sign Q) k).map (roofUHomeo Q k).continuous

def roofMarks : Set ↥(positiveFace Q) := (H Q).symm ⁻¹' marks (sign Q) k

theorem roofMarks_eq : roofMarks Q k = range (roofObject Q k) := by
  ext x
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,(congrArg (H Q) h).trans ((H Q).apply_symm_apply x)⟩
  · rintro ⟨e,rfl⟩
    exact ⟨e,((H Q).symm_apply_apply _).symm⟩

private def transportMotion {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (M : C(I × A,A)) : C(I × B,B) :=
  ⟨fun p => e (M (p.1,e.symm p.2)),
    e.continuous.comp (M.continuous.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd)))⟩

def roofUMotion : C(I × ↥(roofU Q k),↥(roofU Q k)) :=
  transportMotion (roofUHomeo Q k) (UMotion (sign Q) k)

def roofVMotion : C(I × ↥(roofV Q k),↥(roofV Q k)) :=
  transportMotion (roofVHomeo Q k) (VMotion (sign Q) k)

def roofUCore : Set ↥(positiveFace Q) := (H Q).symm ⁻¹' UCore (sign Q) k
def roofVCore : Set ↥(positiveFace Q) := (H Q).symm ⁻¹' VCore (sign Q) k

theorem roofUCore_subset : roofUCore Q k ⊆ roofU Q k :=
  preimage_mono (UCore_subset (sign Q) k)

theorem roofVCore_subset : roofVCore Q k ⊆ roofV Q k := by
  apply preimage_mono
  rintro _ ⟨p,rfl⟩
  exact ⟨rfl,midpoint_mem⟩

theorem roofUMotion_zero (x : ↥(roofU Q k)) : roofUMotion Q k (0,x) = x := by
  change roofUHomeo Q k (UMotion (sign Q) k (0,(roofUHomeo Q k).symm x)) = _
  rw [UMotion_zero, Homeomorph.apply_symm_apply]

theorem roofVMotion_zero (x : ↥(roofV Q k)) : roofVMotion Q k (0,x) = x := by
  change roofVHomeo Q k (VMotion (sign Q) k (0,(roofVHomeo Q k).symm x)) = _
  rw [VMotion_zero, Homeomorph.apply_symm_apply]

theorem roofUMotion_one (x : ↥(roofU Q k)) : (roofUMotion Q k (1,x)).val ∈ roofUCore Q k := by
  change (H Q).symm (H Q (UMotion (sign Q) k (1,(roofUHomeo Q k).symm x)).val) ∈ UCore (sign Q) k
  rw [Homeomorph.symm_apply_apply]
  exact UMotion_one _ _ _

theorem roofVMotion_one (x : ↥(roofV Q k)) : (roofVMotion Q k (1,x)).val ∈ roofVCore Q k := by
  change (H Q).symm (H Q (VMotion (sign Q) k (1,(roofVHomeo Q k).symm x)).val) ∈ VCore (sign Q) k
  rw [Homeomorph.symm_apply_apply]
  exact VMotion_one _ _ _

theorem roofUMotion_fixed (u : I) (x : ↥(roofU Q k)) (hx : x.val ∈ roofUCore Q k) :
    roofUMotion Q k (u,x) = x := by
  change roofUHomeo Q k (UMotion (sign Q) k (u,(roofUHomeo Q k).symm x)) = _
  have h : ((roofUHomeo Q k).symm x).val ∈ UCore (sign Q) k := hx
  rw [UMotion_fixed (sign Q) k u _ h, Homeomorph.apply_symm_apply]

theorem roofVMotion_fixed (u : I) (x : ↥(roofV Q k)) (hx : x.val ∈ roofVCore Q k) :
    roofVMotion Q k (u,x) = x := by
  change roofVHomeo Q k (VMotion (sign Q) k (u,(roofVHomeo Q k).symm x)) = _
  have h : ((roofVHomeo Q k).symm x).val ∈ VCore (sign Q) k := hx
  rw [VMotion_fixed (sign Q) k u _ h, Homeomorph.apply_symm_apply]

theorem roof_endMark (e : Bool) (p : RimPort) (t : ↥(overlapBand e)) :
    (H Q (push (sign Q) k 1 (overlapRead (sign Q) k e (p,t)).val)).val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus p⟩)) := by
  rw [push_one_overlap]
  let a : BoundaryTrace _ := ⟨(k,e),p⟩
  calc
    _ = rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q) (outsideRimIn (attachOutside a))) :=
      roofPositiveFaceAdjunction_outside Q (attachOutside a)
    _ = _ := congrArg (fun q => rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q) q))
      (attachOutside_original a)

private theorem representative_toRoof (A : Set (X (sign Q)))
    (h : IsRepresentative (selectedIn (marks (sign Q) k) A)) :
    IsRepresentative (selectedIn (roofMarks Q k) ((H Q).symm ⁻¹' A)) := by
  let e := toRoofSubtype Q A
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  obtain ⟨p,hp,hpa⟩ := h a
  refine ⟨e p, ?_, hpa.map e.continuous⟩
  change (H Q).symm (H Q p.val) ∈ marks (sign Q) k
  rwa [Homeomorph.symm_apply_apply]

theorem roofFullPushout : fullGroupoidSquareIsPushoutStatement (roofU Q k) (roofV Q k) :=
  seifertVanKampen _ _ (roofU_open Q k) (roofV_open Q k) (roofCover Q k)

theorem roofMarkedPushout :
    selectedGroupoidSquareIsPushoutStatement (roofMarks Q k) (roofU Q k) (roofV Q k) :=
  seifertVanKampenOn _ _ _ (roofU_open Q k) (roofV_open Q k) (roofCover Q k)
    (representative_toRoof Q k _ (representative_U (sign Q) k))
    (representative_toRoof Q k _ (representative_V (sign Q) k))
    (representative_toRoof Q k _ (representative_W (sign Q) k))

end Poincare4D.B7PositiveFaceCover
