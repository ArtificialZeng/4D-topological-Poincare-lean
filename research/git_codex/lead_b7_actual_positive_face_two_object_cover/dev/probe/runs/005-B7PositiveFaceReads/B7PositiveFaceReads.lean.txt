import B7PositiveFaceOpenSets
import Poincare4D.GlobalPlumbingBoundaryLoop

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Function Metric
namespace Poincare4D.B7PositiveFaceCover
open B7PositiveRoot
open GlobalSelfPlumbing (Plane normalRadius portRadius)

variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

theorem atCylinder_end (e : Bool) (p : RimPort) :
    atCylinder s k (cylinderEnd (s k) e p) = outside s (attachOutside ⟨(k,e),p⟩) :=
  DifferentialGeometry.Topology.adjunction_coherence _ _ (⟨(k,e),p⟩ : BoundaryTrace n)

private def cylinderTimeProduct (A : Set I) :
    (TorusPhases × ↥A) ≃ₜ ↥((Prod.snd : TorusCylinder → I) ⁻¹' A) where
  toFun x := ⟨(x.1,x.2.val),x.2.2⟩
  invFun x := (x.val.1,⟨x.val.2,x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

def readBand (A : Set I) {W : Set (X s)}
    (h : atCylinder s k '' (Prod.snd ⁻¹' A) = W) : (TorusPhases × ↥A) ≃ₜ ↥W :=
  (cylinderTimeProduct A).trans
    (((embedding_atCylinder s k).isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h))

theorem readBand_apply (A : Set I) {W : Set (X s)}
    (h : atCylinder s k '' (Prod.snd ⁻¹' A) = W) (x : TorusPhases × ↥A) :
    (readBand s k A h x).val = atCylinder s k (x.1,x.2.val) := rfl

def VRead : (TorusPhases × ↥middle) ≃ₜ ↥(V s k) :=
  readBand s k _ (V_eq_image s k).symm

def interRead : (TorusPhases × ↥(tails ∩ middle)) ≃ₜ ↥(U s k ∩ V s k) :=
  readBand s k _ (inter_eq_image s k).symm

def overlapBand (e : Bool) : Set I := if e then band (3/5) (4/5) else band (1/5) (2/5)

theorem overlapBand_subset (e : Bool) : overlapBand e ⊆ tails ∩ middle := by
  intro t ht
  cases e
  · have h : (1/5 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 2/5 := ht
    exact ⟨Or.inl h.2, h.1, by linarith [h.2]⟩
  · have h : (3/5 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 4/5 := ht
    exact ⟨Or.inr h.1, by linarith [h.1], h.2⟩

theorem mem_overlap_bands {t : I} (h : t ∈ tails ∩ middle) :
    t ∈ overlapBand false ∨ t ∈ overlapBand true := by
  rcases h.1 with hl | hr
  · exact Or.inl ⟨h.2.1,hl⟩
  · exact Or.inr ⟨hr,h.2.2⟩

theorem overlapBands_disjoint : Disjoint (overlapBand false) (overlapBand true) := by
  rw [Set.disjoint_left]
  intro t hl hr
  exact (show ¬ (3/5 : ℝ) < 2/5 by norm_num) (hr.1.trans hl.2)

theorem isOpen_overlapBand (e : Bool) : IsOpen (overlapBand e) := by
  cases e
  · exact isOpen_band (1/5) (2/5)
  · exact isOpen_band (3/5) (4/5)

def portPhases (b e : Bool) (p : RimPort) : TorusPhases := (cylinderEnd b e p).1

theorem continuous_portPhases (b e : Bool) : Continuous (portPhases b e) := by
  have hz : Continuous (fun p : RimPort => portRadius⁻¹ • (p.1 : Plane)) :=
    (continuous_const : Continuous (fun _ : RimPort => (portRadius⁻¹ : ℝ))).smul
      (show Continuous (fun p : RimPort => (p.1 : Plane)) from continuous_subtype_val.comp continuous_fst)
  have hw : Continuous (fun p : RimPort => normalRadius⁻¹ • (p.2 : Plane)) :=
    (continuous_const : Continuous (fun _ : RimPort => (normalRadius⁻¹ : ℝ))).smul
      (show Continuous (fun p : RimPort => (p.2 : Plane)) from continuous_subtype_val.comp continuous_snd)
  cases e
  · have h₁ (p : RimPort) : ((portPhases b false p).1 : Plane) = portRadius⁻¹ • (p.1 : Plane) :=
      congrArg Prod.fst (cylinderEnd_false b p)
    have h₂ (p : RimPort) : ((portPhases b false p).2 : Plane) = normalRadius⁻¹ • (p.2 : Plane) :=
      congrArg (fun q => q.2.1) (cylinderEnd_false b p)
    exact ((show Continuous (fun p => ((portPhases b false p).1 : Plane)) by
      simp only [h₁]; exact hz).subtype_mk _).prodMk
        ((show Continuous (fun p => ((portPhases b false p).2 : Plane)) by
          simp only [h₂]; exact hw).subtype_mk _)
  · have h₁ (p : RimPort) : ((portPhases b true p).1 : Plane) =
        KinkyPlumbing.planeTwist b (normalRadius⁻¹ • (p.2 : Plane)) :=
      congrArg (fun q => q.1.1) (cylinderEnd_true b p)
    have h₂ (p : RimPort) : ((portPhases b true p).2 : Plane) =
        KinkyPlumbing.planeTwist b (portRadius⁻¹ • (p.1 : Plane)) :=
      congrArg (fun q => q.1.2) (cylinderEnd_true b p)
    exact ((show Continuous (fun p => ((portPhases b true p).1 : Plane)) by
      simp only [h₁]; exact (KinkyPlumbing.planeTwist b).continuous.comp hw).subtype_mk _).prodMk
        ((show Continuous (fun p => ((portPhases b true p).2 : Plane)) by
          simp only [h₂]; exact (KinkyPlumbing.planeTwist b).continuous.comp hz).subtype_mk _)

private theorem portPhases_injective (b e : Bool) : Injective (portPhases b e) := by
  intro p q h
  have he : cylinderEnd b e p = cylinderEnd b e q :=
    Prod.ext h ((cylinderEnd_time b e p).trans (cylinderEnd_time b e q).symm)
  have hp := congrArg (fun z => (signedLocalCylinder b z).val) he
  rw [signedLocalCylinder_end, signedLocalCylinder_end] at hp
  have hq := GlobalSelfPlumbing.injective_localPorts b hp
  exact Prod.ext (congrArg (fun z : Bool × GlobalSelfPlumbing.Torus => z.2.1) hq)
    (Subtype.ext (congrArg (fun z : Bool × GlobalSelfPlumbing.Torus => z.2.2.val) hq))

private theorem portPhases_surjective (b e : Bool) : Surjective (portPhases b e) := by
  intro q
  have h : (q,endTime e) ∈ range (cylinderEnd b e) := by rw [range_cylinderEnd]; rfl
  obtain ⟨p,hp⟩ := h
  exact ⟨p,congrArg Prod.fst hp⟩

def portPhasesHomeo (b e : Bool) : RimPort ≃ₜ TorusPhases :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (portPhases b e) ⟨portPhases_injective b e,portPhases_surjective b e⟩)
    (continuous_portPhases b e)

def overlapPiece (e : Bool) : Set (X s) := atCylinder s k '' (Prod.snd ⁻¹' overlapBand e)

def overlapRead (e : Bool) : (RimPort × ↥(overlapBand e)) ≃ₜ ↥(overlapPiece s k e) :=
  ((portPhasesHomeo (s k) e).prodCongr (Homeomorph.refl _)).trans
    (readBand s k _ rfl)

theorem overlapRead_apply (e : Bool) (q : RimPort × ↥(overlapBand e)) :
    (overlapRead s k e q).val = atCylinder s k (portPhases (s k) e q.1,q.2.val) := rfl

theorem overlapPiece_subset (e : Bool) : overlapPiece s k e ⊆ U s k ∩ V s k := by
  rw [inter_eq_image]
  exact image_mono (preimage_mono (overlapBand_subset e))

theorem overlap_union : overlapPiece s k false ∪ overlapPiece s k true = U s k ∩ V s k := by
  apply subset_antisymm (union_subset (overlapPiece_subset s k false) (overlapPiece_subset s k true))
  rw [inter_eq_image]
  rintro _ ⟨q,hq,rfl⟩
  exact (mem_overlap_bands hq).imp (fun h => ⟨q,h,rfl⟩) (fun h => ⟨q,h,rfl⟩)

theorem overlap_disjoint : Disjoint (overlapPiece s k false) (overlapPiece s k true) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ ⟨p,hp,he⟩
  have he' := injective_atCylinder s k he
  subst p
  exact Set.disjoint_left.mp overlapBands_disjoint hq hp

def nativeRimPort : RimPort :=
  (GlobalPlumbingBoundaryLoop.markedPort.1,
    ⟨GlobalPlumbingBoundaryLoop.markedPort.2.val,
      mem_sphere_zero_iff_norm.mpr GlobalPlumbingBoundaryLoop.norm_iNormal⟩)

theorem nativeRimPort_original : rimPortToTorus nativeRimPort = GlobalPlumbingBoundaryLoop.markedPort := rfl

def objectTime (e : Bool) : I :=
  if e then ⟨7/10, by norm_num, by norm_num⟩ else ⟨3/10, by norm_num, by norm_num⟩

theorem objectTime_mem (e : Bool) : objectTime e ∈ overlapBand e := by
  cases e
  · change (1/5 : ℝ) < 3/10 ∧ (3/10 : ℝ) < 2/5
    norm_num
  · change (3/5 : ℝ) < 7/10 ∧ (7/10 : ℝ) < 4/5
    norm_num

def object (e : Bool) : X s := atCylinder s k (portPhases (s k) e nativeRimPort,objectTime e)

theorem object_mem_piece (e : Bool) : object s k e ∈ overlapPiece s k e :=
  ⟨_,objectTime_mem e,rfl⟩

theorem object_mem (e : Bool) : object s k e ∈ U s k ∩ V s k :=
  overlapPiece_subset s k e (object_mem_piece s k e)

theorem object_ne : object s k false ≠ object s k true := by
  intro h
  exact Set.disjoint_left.mp (overlap_disjoint s k) (object_mem_piece s k false)
    (h.symm ▸ object_mem_piece s k true)

end Poincare4D.B7PositiveFaceCover
