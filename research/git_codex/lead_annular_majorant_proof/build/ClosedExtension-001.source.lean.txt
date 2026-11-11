import AnnularComposite
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AnnularLayers
open Set Topology Metric
open Poincare4D.IdealDesign Poincare4D.IdealWholeModel Poincare4D.IdealHandleModel
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem majorant_closed_extension (q : X → Y) (hp : IsProperMap q) (hs : Function.Surjective q)
    (K B : Set X) (hK : IsClosed K) (hB : IsClosed B) (hcover : K ∪ B = univ)
    (satK : q ⁻¹' (q '' K) = K) (hinj : Set.InjOn q B)
    (happ : MajorantNearHomeomorphismRel (imageRestriction q K) (Subtype.val ⁻¹' B)) :
    MajorantNearHomeomorphismRel q B := by
  intro η hη hpos
  classical
  obtain ⟨eK,heK,hfix⟩ := happ (η ∘ Subtype.val) (hη.comp continuous_subtype_val) (fun x => hpos x)
  have hiB : Function.Injective (imageRestriction q B) := by
    intro x y he
    exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val he))
  let eB : ↥B ≃ₜ ↥(q '' B) :=
    (Equiv.ofBijective (imageRestriction q B) ⟨hiB,imageRestriction_surj q B⟩).toHomeomorphOfContinuousClosed
      ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
      ((hp.isClosedMap.domRestrict hB).subtype_mk _)
  let R : Bool → Set X := fun b => if b then B else K
  let S : Bool → Set Y := fun b => if b then q '' B else q '' K
  let E : ∀ b, ↥(R b) ≃ₜ ↥(S b) := fun b => match b with | false => eK | true => eB
  have hcR : ∀ b, IsClosed (R b) := fun b => by cases b <;> assumption
  have hcS : ∀ b, IsClosed (S b) := fun b => by cases b with
    | false => exact hp.isClosedMap _ hK
    | true => exact hp.isClosedMap _ hB
  have covR : ⋃ b, R b = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      rcases (Set.ext_iff.1 hcover x).2 (mem_univ _) with hx | hx
      · exact mem_iUnion.2 ⟨false,hx⟩
      · exact mem_iUnion.2 ⟨true,hx⟩
  have covS : ⋃ b, S b = univ := by
    ext y
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨x,rfl⟩ := hs y
      obtain ⟨b,hb⟩ := mem_iUnion.1 ((Set.ext_iff.1 covR x).2 (mem_univ _))
      exact mem_iUnion.2 ⟨b,by cases b <;> exact ⟨x,hb,rfl⟩⟩
  have agree : ∀ i j x (hi : x ∈ R i) (hj : x ∈ R j), (E i ⟨x,hi⟩ : Y) = (E j ⟨x,hj⟩ : Y) := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · exact congrArg Subtype.val (hfix ⟨x,hi⟩ hj)
    · exact (congrArg Subtype.val (hfix ⟨x,hj⟩ hi)).symm
    · rfl
  have reflect : ∀ i j (x : ↥(R i)), (E i x : Y) ∈ S j → (x : X) ∈ R j := by
    intro i j x hx
    cases i <;> cases j
    · exact x.2
    · obtain ⟨z,hz,he⟩ := hx
      have hzK : z ∈ K := (Set.ext_iff.1 satK z).1 (by change q z ∈ q '' K; rw [he]; exact (eK x).2)
      have hze : (eK ⟨z,hzK⟩ : Y) = q z := congrArg Subtype.val (hfix ⟨z,hzK⟩ hz)
      have hxe : eK x = eK ⟨z,hzK⟩ := Subtype.ext (he.symm.trans hze.symm)
      exact (congrArg Subtype.val (eK.injective hxe)) ▸ hz
    · exact (Set.ext_iff.1 satK x).1 hx
    · exact x.2
  obtain ⟨H,hH⟩ := paste_closed R S hcR hcS covR covS (locallyFinite_of_finite R) (locallyFinite_of_finite S) E agree reflect
  refine ⟨H,fun x => ?_,fun x hx => hH true ⟨x,hx⟩⟩
  by_cases hx : x ∈ K
  · rw [hH false ⟨x,hx⟩]
    exact heK ⟨x,hx⟩
  · have hxB : x ∈ B := by
      rcases (Set.ext_iff.1 hcover x).2 (mem_univ _) with h | h
      · exact False.elim (hx h)
      · exact h
    rw [hH true ⟨x,hxB⟩]
    change dist (q x) (q x) < η x
    simpa using hpos x
end Poincare4D.AnnularLayers
