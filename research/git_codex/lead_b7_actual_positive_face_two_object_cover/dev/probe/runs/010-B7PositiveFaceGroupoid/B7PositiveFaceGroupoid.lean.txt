import B7PositiveFaceReads
import DifferentialGeometry.Topology.VanKampen.SelectedObjects

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Function
open DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7PositiveFaceCover
open B7PositiveRoot

variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

def marks : Set (X s) := range (object s k)

def objectW (e : Bool) : ↥(U s k ∩ V s k) := ⟨object s k e,object_mem s k e⟩
def objectU (e : Bool) : ↥(U s k) := ⟨object s k e,(object_mem s k e).1⟩
def objectV (e : Bool) : ↥(V s k) := ⟨object s k e,(object_mem s k e).2⟩

theorem band_joined {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1)
    (a b : ↥(band l u)) : Joined a b := by
  let f : Ioo l u → ↥(band l u) := fun z =>
    ⟨⟨z.val,hl.trans z.2.1.le,z.2.2.le.trans hu⟩,z.2⟩
  have hf : Continuous f := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let a' : Ioo l u := ⟨a.val.val,a.2⟩
  let b' : Ioo l u := ⟨b.val.val,b.2⟩
  have hc : PathConnectedSpace ↥(Ioo l u) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo l u).isPathConnected ⟨a'.val,a'.2⟩)
  exact (PathConnectedSpace.joined a' b').map hf

theorem overlapBand_joined (e : Bool) (a b : ↥(overlapBand e)) : Joined a b := by
  cases e
  · exact band_joined (by norm_num : 0 ≤ (1/5:ℝ)) (by norm_num : (2/5:ℝ) ≤ 1) a b
  · exact band_joined (by norm_num : 0 ≤ (3/5:ℝ)) (by norm_num : (4/5:ℝ) ≤ 1) a b

theorem overlapParam_joined (e : Bool) (a b : RimPort × ↥(overlapBand e)) :
    Joined a b := by
  let : PathConnectedSpace RimPort := rimPort_pathConnected
  exact ⟨(PathConnectedSpace.joined a.1 b.1).somePath.prod
    (overlapBand_joined e a.2 b.2).somePath⟩

def overlapIntoW (e : Bool) (x : RimPort × ↥(overlapBand e)) : ↥(U s k ∩ V s k) :=
  ⟨(overlapRead s k e x).val,overlapPiece_subset s k e (overlapRead s k e x).2⟩

theorem continuous_overlapIntoW (e : Bool) : Continuous (overlapIntoW s k e) :=
  (continuous_subtype_val.comp (overlapRead s k e).continuous).subtype_mk _

theorem overlapIntoW_object (e : Bool) :
    overlapIntoW s k e (nativeRimPort,⟨objectTime e,objectTime_mem e⟩) = objectW s k e := rfl

def overlapPieceIn (e : Bool) : Set ↥(U s k ∩ V s k) := Subtype.val ⁻¹' overlapPiece s k e

private theorem overlapPieceIn_read (e : Bool)
    (x : TorusPhases × ↥(tails ∩ middle)) :
    interRead s k x ∈ overlapPieceIn s k e ↔ x.2.val ∈ overlapBand e := by
  change (interRead s k x).val ∈ overlapPiece s k e ↔ _
  change (readBand s k _ _ x).val ∈ overlapPiece s k e ↔ _
  rw [readBand_apply]
  constructor
  · rintro ⟨q,hq,he⟩
    have hp := injective_atCylinder s k he
    have ht : q.2 = x.2.val := congrArg Prod.snd hp
    have hq' : q.2 ∈ overlapBand e := hq
    rwa [ht] at hq' 
  · intro hx
    exact ⟨(x.1,x.2.val),hx,rfl⟩

theorem overlapPieceIn_open (e : Bool) : IsOpen (overlapPieceIn s k e) := by
  apply (interRead s k).isOpen_preimage.mp
  have he : interRead s k ⁻¹' overlapPieceIn s k e =
      (fun x : TorusPhases × ↥(tails ∩ middle) => x.2.val) ⁻¹' overlapBand e :=
    ext fun x => overlapPieceIn_read s k e x
  rw [he]
  exact (isOpen_overlapBand e).preimage (continuous_subtype_val.comp continuous_snd)

theorem overlapPieceIn_clopen (e : Bool) : IsClopen (overlapPieceIn s k e) := by
  refine ⟨?_,overlapPieceIn_open s k e⟩
  have he : (overlapPieceIn s k e)ᶜ = overlapPieceIn s k (!e) := by
    ext x
    have ht : x.val ∈ overlapPiece s k false ∨ x.val ∈ overlapPiece s k true := by
      change x.val ∈ overlapPiece s k false ∪ overlapPiece s k true
      rw [overlap_union]
      exact x.2
    have hd : ¬ (x.val ∈ overlapPiece s k false ∧ x.val ∈ overlapPiece s k true) := by
      rintro ⟨hl,hr⟩
      exact Set.disjoint_left.mp (overlap_disjoint s k) hl hr
    cases e <;> change (¬ (_ ∈ _)) ↔ (_ ∈ _) <;> tauto
  rw [← isOpen_compl_iff,he]
  exact overlapPieceIn_open s k (!e)

theorem overlap_pathComponent (e : Bool) (x : RimPort × ↥(overlapBand e)) :
    pathComponent (overlapIntoW s k e x) = overlapPieceIn s k e := by
  apply subset_antisymm
  · intro y hy
    exact (overlapPieceIn_clopen s k e).connectedComponent_subset
      (overlapRead s k e x).2 (pathComponent_subset_component _ hy)
  · intro y hy
    obtain ⟨z,hz⟩ := (overlapRead s k e).surjective ⟨y.val,hy⟩
    have he : overlapIntoW s k e z = y := Subtype.ext (congrArg (fun z : ↥(overlapPiece s k e) => z.val) hz)
    rw [← he]
    exact (overlapParam_joined e x z).map (continuous_overlapIntoW s k e)

theorem V_joined (x y : ↥(V s k)) : Joined x y := by
  obtain ⟨⟨p,a⟩,rfl⟩ := (VRead s k).surjective x
  obtain ⟨⟨q,b⟩,rfl⟩ := (VRead s k).surjective y
  let : PathConnectedSpace RimPort := rimPort_pathConnected
  let h := portPhasesHomeo false false
  have hp := (PathConnectedSpace.joined (h.symm p) (h.symm q)).map h.continuous
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at hp
  have ht := band_joined (by norm_num : 0 ≤ (1/5:ℝ)) (by norm_num : (4/5:ℝ) ≤ 1) a b
  exact (show Joined (p,a) (q,b) from ⟨hp.somePath.prod ht.somePath⟩).map (VRead s k).continuous

theorem representative_V : IsRepresentative (selectedIn (marks s k) (V s k)) :=
  fun x => ⟨objectV s k false,⟨false,rfl⟩,V_joined s k (objectV s k false) x⟩

theorem representative_W : IsRepresentative (selectedIn (marks s k) (U s k ∩ V s k)) := by
  intro x
  have hx : x.val ∈ overlapPiece s k false ∪ overlapPiece s k true := by
    rw [overlap_union]; exact x.2
  obtain ⟨e,he⟩ : ∃ e, x.val ∈ overlapPiece s k e := by
    rcases hx with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨z,hz⟩ := (overlapRead s k e).surjective ⟨x.val,he⟩
  have hzx : overlapIntoW s k e z = x := Subtype.ext (congrArg (fun z : ↥(overlapPiece s k e) => z.val) hz)
  refine ⟨objectW s k e, ⟨e,rfl⟩, ?_⟩
  rw [← overlapIntoW_object s k e, ← hzx]
  exact (overlapParam_joined e _ z).map (continuous_overlapIntoW s k e)

theorem fullPushout : fullGroupoidSquareIsPushoutStatement (U s k) (V s k) :=
  seifertVanKampen _ _ (isOpen_U s k) (isOpen_V s k) (cover s k)

theorem markedPushout_of_U
    (h : IsRepresentative (selectedIn (marks s k) (U s k))) :
    selectedGroupoidSquareIsPushoutStatement (marks s k) (U s k) (V s k) :=
  seifertVanKampenOn _ _ _ (isOpen_U s k) (isOpen_V s k) (cover s k)
    h (representative_V s k) (representative_W s k)

end Poincare4D.B7PositiveFaceCover
