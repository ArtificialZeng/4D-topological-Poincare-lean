import ReverseClaspClassNormalization
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap CategoryTheory
open IndependentSignedClasp ClaspSpanning ClaspHomology DifferentialGeometry.Topology

/-- A pair map whose entire image lies in the target subspace factors through
an equal pair, whose actual relative homology vanishes. -/
theorem relativeMap_zero_of_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X,Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (hall : ∀ x, f x∈B) : integralRelativeHomologyMap n f hf=0 := by
  let h₁ : MapsTo (ContinuousMap.id X) A univ := fun _ _ => mem_univ _
  let h₂ : MapsTo f univ B := fun x _ => hall x
  have hi : integralRelativeHomologyMap n (ContinuousMap.id X) h₁=0 := by
    let := integralRelativeHomology_univ_subsingleton (X := X) n
    exact Subsingleton.elim _ _
  have he := integralRelativeHomologyMap_comp n (ContinuousMap.id X) f h₁ h₂
  simpa only [ContinuousMap.comp_id,hi,LinearMap.comp_zero] using he

theorem punctureBall_avoids_other {k j : Fin 4} (hkj : k≠j) (p : punctureBall j) :
    (p.val:ℂ)≠(root k:ℂ) := by
  intro he
  have hp : p.val=puncture k := Subtype.ext he
  have hb : dist p.val (puncture j)<1/1000 := p.property
  rw [hp] at hb
  linarith [puncture_separation hkj]

def localTranslation (k j : Fin 4) : C(punctureBall j,ℂ) :=
  (translateDisk k).comp (localInclusion j)

theorem localTranslation_mapsTo (k j : Fin 4) :
    MapsTo (localTranslation k j) {p : punctureBall j | p.val∈puncturedDisk} puncturedPlane :=
  (translateDisk_mapsTo k).comp (fun _ hp => hp)

theorem other_localization_zero {k j : Fin 4} (hkj : k≠j) :
    integralRelativeHomologyMap 2 (localTranslation k j) (localTranslation_mapsTo k j)=0 := by
  apply relativeMap_zero_of_range
  intro p he
  exact punctureBall_avoids_other hkj p (sub_eq_zero.mp he)

/-- The separately extracted excision class has the same actual localization
as the whole disk. Other summands vanish through equal relative pairs. -/
theorem localDiskClass_normalization (k : Fin 4) (c : H1 Circle) :
    integralRelativeHomologyMap 2 (localTranslation k k) (localTranslation_mapsTo k k)
      (localDiskClass c k)=originDiskClass c := by
  have he := localizedDiskClass_eq_origin k c
  unfold localizedDiskClass at he
  rw [diskRelativeClass_sum,map_sum] at he
  have hcomp (j : Fin 4) :
      integralRelativeHomologyMap 2 (translateDisk k) (translateDisk_mapsTo k)
        (localRelativeInclusion j (localDiskClass c j))=
      integralRelativeHomologyMap 2 (localTranslation k j) (localTranslation_mapsTo k j)
        (localDiskClass c j) := by
    exact (LinearMap.congr_fun (integralRelativeHomologyMap_comp 2
      (localInclusion j) (translateDisk k) (fun _ hp => hp) (translateDisk_mapsTo k)) _).symm
  simp_rw [hcomp] at he
  rw [Finset.sum_eq_single k] at he
  · exact he
  · intro j _ hj
    rw [other_localization_zero (Ne.symm hj),LinearMap.zero_apply]
  · simp

theorem root_margin (k : Fin 4) : |root k|<999/1000 := by
  apply abs_lt.mpr
  constructor <;> apply cubic_strictMono.lt_iff_lt.mp
  · rw [cubic_root]; fin_cases k <;> norm_num [cubic,level]
  · rw [cubic_root]; fin_cases k <;> norm_num [cubic,level]

abbrev CenterBall := ball (0:ℂ) (1/1000:ℝ)

theorem translated_ball_in_disk (k : Fin 4) (z : CenterBall) :
    (root k:ℂ)+(z:ℂ)∈closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  have hz : ‖(z:ℂ)‖<1/1000 := by simpa only [CenterBall,mem_ball_zero_iff] using z.property
  have hr : ‖(root k:ℂ)‖<999/1000 := by simpa using root_margin k
  exact le_of_lt (lt_of_le_of_lt (norm_add_le _ _) (by linarith))

/-- Translation of the fixed excision neighborhood, with its actual disk
subtype, to the ordinary centered open ball. -/
def localBallHomeomorph (k : Fin 4) : punctureBall k ≃ₜ CenterBall where
  toFun p := ⟨(p.val:ℂ)-(root k:ℂ),by
    rw [mem_ball_zero_iff]
    have hp : dist (p.val:ℂ) (root k:ℂ)<1/1000 := p.property
    simpa only [dist_eq_norm] using hp⟩
  invFun z := ⟨⟨(root k:ℂ)+(z:ℂ),translated_ball_in_disk k z⟩,by
    change dist ((root k:ℂ)+(z:ℂ)) (root k:ℂ)<1/1000
    rw [dist_eq_norm,add_sub_cancel_left]
    exact mem_ball_zero_iff.mp z.property⟩
  left_inv p := by apply Subtype.ext; apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val |>.sub continuous_const).subtype_mk _
  continuous_invFun := ((continuous_const.add continuous_subtype_val).subtype_mk _).subtype_mk _

abbrev ballPuncture (r : ℝ) (hr : 0<r) : Set (ball (0:ℂ) r) :=
  {(⟨0,mem_ball_self hr⟩ : ball (0:ℂ) r)}ᶜ

theorem localBallHomeomorph_pair (k : Fin 4) :
    MapsTo (localBallHomeomorph k) {p : punctureBall k | p.val∈puncturedDisk}
      (ballPuncture (1/1000) (by norm_num)) := by
  intro p hp he
  have he' := congrArg (fun z : CenterBall => (z:ℂ)) he
  exact hp ⟨k,Subtype.ext (sub_eq_zero.mp he').symm⟩

theorem localBallHomeomorph_symm_pair (k : Fin 4) :
    MapsTo (localBallHomeomorph k).symm (ballPuncture (1/1000) (by norm_num))
      {p : punctureBall k | p.val∈puncturedDisk} := by
  intro z hz h
  obtain ⟨j,hj⟩ := h
  by_cases hjk : j=k
  · subst j
    apply hz
    apply Subtype.ext
    have he := congrArg (fun p : UnitDisk => (p:ℂ)) hj
    change (root k:ℂ)=(root k:ℂ)+(z:ℂ) at he
    exact (add_left_cancel (he.symm.trans (add_zero _).symm))
  · have he := congrArg (fun p : UnitDisk => (p:ℂ)) hj
    exact punctureBall_avoids_other hjk ((localBallHomeomorph k).symm z) he.symm

def localTranslationIso (k : Fin 4) : LocalRelative k ≅ integralRelativeHomology 2 puncturedPlane :=
  integralRelativeHomologyHomeomorphIso 2 (localBallHomeomorph k) _ _
    (localBallHomeomorph_pair k) (localBallHomeomorph_symm_pair k) ≪≫
    integralLocalHomologyNeighborhoodIso 2 (0:ℂ) CenterBall isOpen_ball (by norm_num [CenterBall])

theorem localTranslationIso_hom (k : Fin 4) :
    (localTranslationIso k).hom.hom=
      integralRelativeHomologyMap 2 (localTranslation k k) (localTranslation_mapsTo k k) := by
  change (integralRelativeHomologyMap 2 (singularSubspaceInclusion CenterBall)
    (neighborhoodPointComplement_mapsTo (0:ℂ) CenterBall (by norm_num [CenterBall]))).comp
    (integralRelativeHomologyMap 2 ⟨localBallHomeomorph k,(localBallHomeomorph k).continuous⟩
      (localBallHomeomorph_pair k))=_
  rw [←integralRelativeHomologyMap_comp]
  rfl

/-- Translate a small centered ball inside the actual normal domain back into
its fixed excision neighborhood. -/
def smallToLocal (b : Bool) (k : Fin 4) (r : ℝ)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) :
    C(ball (0:ℂ) r,punctureBall k) :=
  ⟨fun z => ⟨⟨(root k:ℂ)+(z:ℂ),mem_closedBall_zero_iff.mpr (hs z).1.le⟩,
    (hs z).2.1⟩,
    ((continuous_const.add continuous_subtype_val).subtype_mk _).subtype_mk _⟩

theorem smallToLocal_pair (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) :
    MapsTo (smallToLocal b k r hs) (ballPuncture r hr)
      {p : punctureBall k | p.val∈puncturedDisk} := by
  intro z hz hh
  obtain ⟨j,hj⟩ := hh
  by_cases hjk : j=k
  · subst j
    apply hz
    apply Subtype.ext
    have he := congrArg (fun p : UnitDisk => (p:ℂ)) hj
    change (root k:ℂ)=(root k:ℂ)+(z:ℂ) at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  · exact punctureBall_avoids_other hjk (smallToLocal b k r hs z)
      (congrArg (fun p : UnitDisk => (p:ℂ)) hj).symm

def smallDiskClass (r : ℝ) (hr : 0<r) (c : H1 Circle) :
    integralRelativeHomology 2 (ballPuncture r hr) :=
  (integralLocalHomologyNeighborhoodIso 2 (0:ℂ) (ball (0:ℂ) r)
    isOpen_ball (mem_ball_self hr)).inv.hom (originDiskClass c)

/-- Literal commutativity of translation, the shrinking inclusion, and the
actual local-neighborhood homology isomorphism. -/
theorem small_translation_square (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) :
    (localTranslationIso k).hom.hom.comp
      (integralRelativeHomologyMap 2 (smallToLocal b k r hs) (smallToLocal_pair b k r hr hs))=
    (integralLocalHomologyNeighborhoodIso 2 (0:ℂ) (ball (0:ℂ) r)
      isOpen_ball (mem_ball_self hr)).hom.hom := by
  rw [localTranslationIso_hom,←integralRelativeHomologyMap_comp,
    integralLocalHomologyNeighborhoodIso_hom]
  have hm : (localTranslation k k).comp (smallToLocal b k r hs)=
      singularSubspaceInclusion (ball (0:ℂ) r) := by
    apply ContinuousMap.ext
    intro z
    change (root k:ℂ)+(z:ℂ)-(root k:ℂ)=(z:ℂ)
    exact add_sub_cancel_left _ _
  simp only [hm]

/-- The ACTUAL fixed-radius excision summand is the push of the normalized
class on the ACTUAL small ball. This discharges the shrinking comparison. -/
theorem localDiskClass_from_small (b : Bool) (k : Fin 4) (r : ℝ) (hr : 0<r)
    (hs : ∀ z : ball (0:ℂ) r, (root k:ℂ)+(z:ℂ)∈normalDomain b k) (c : H1 Circle) :
    integralRelativeHomologyMap 2 (smallToLocal b k r hs) (smallToLocal_pair b k r hr hs)
      (smallDiskClass r hr c)=localDiskClass c k := by
  have hinj : Function.Injective (localTranslationIso k).hom.hom := by
    intro x y he
    have h := congrArg (localTranslationIso k).inv.hom he
    have hc (z : LocalRelative k) :
        (localTranslationIso k).inv.hom ((localTranslationIso k).hom.hom z)=z :=
      congrArg (fun f => f.hom z) (localTranslationIso k).hom_inv_id
    simpa only [hc] using h
  apply hinj
  have hsq := LinearMap.congr_fun (small_translation_square b k r hr hs) (smallDiskClass r hr c)
  change (localTranslationIso k).hom.hom
      (integralRelativeHomologyMap 2 (smallToLocal b k r hs) (smallToLocal_pair b k r hr hs)
        (smallDiskClass r hr c))=_ at hsq
  rw [hsq,localTranslationIso_hom,localDiskClass_normalization]
  exact congrArg (fun f => f.hom (originDiskClass c))
    (integralLocalHomologyNeighborhoodIso 2 (0:ℂ) (ball (0:ℂ) r)
      isOpen_ball (mem_ball_self hr)).inv_hom_id

end Poincare4D.ReverseClasp
