import I5XRelativeH2
import I5XRetractPi1
import I4CBridge

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology NativeComparisonTransport

theorem setRetract_union_closed {Z : Type} [TopologicalSpace Z] {T K S : Set Z}
    (hT : IsClosed T) (hS : IsClosed S) (hinter : T ∩ S ⊆ K)
    (h : SetRetract T K) : SetRetract (T ∪ S) (K ∪ S) := by
  classical
  let Y := T ∪ S
  obtain ⟨hK, H, hzero, hone, hfix⟩ := h
  let j : C(T,Y) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Zt : Set (unitInterval × Y) := {z | z.2.val ∈ T}
  let Zs : Set (unitInterval × Y) := {z | z.2.val ∈ S}
  have ht : IsClosed Zt := hT.preimage (continuous_subtype_val.comp continuous_snd)
  have hs : IsClosed Zs := hS.preimage (continuous_subtype_val.comp continuous_snd)
  have hcover : Zt ∪ Zs = univ := eq_univ_of_forall (fun z => z.2.property)
  let F : unitInterval × Y → Y := fun z =>
    if h : z.2.val ∈ T then j (H (z.1, ⟨z.2.val, h⟩)) else z.2
  have hFt (z : unitInterval × Y) (hz : z.2.val ∈ T) :
      F z = j (H (z.1, ⟨z.2.val, hz⟩)) := by simp [F, hz]
  have hFs (z : unitInterval × Y) (hz : z.2.val ∈ S) : F z = z.2 := by
    dsimp [F]
    split_ifs with hy
    · rw [hfix z.1 ⟨z.2.val, hy⟩ (hinter ⟨hy, hz⟩)]
      rfl
    · rfl
  have hFsc : ContinuousOn F Zs := continuous_snd.continuousOn.congr hFs
  have hFtc : ContinuousOn F Zt := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun z : Zt => (z.val.1, (⟨z.val.2.val, z.property⟩ : T))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact (j.continuous.comp (H.continuous.comp hmap)).congr (fun z => (hFt z.val z.property).symm)
  have hFc : Continuous F := by
    have hc := hFtc.union_of_isClosed hFsc ht hs
    rwa [hcover, continuousOn_univ] at hc
  refine ⟨union_subset_union_left S hK, ⟨F, hFc⟩, ?_, ?_, ?_⟩
  · intro y
    rcases y.property with hy | hy
    · change F (0, y) = y
      rw [hFt _ hy, hzero]
      rfl
    · exact hFs _ hy
  · intro y
    rcases y.property with hy | hy
    · change (F (1, y)).val ∈ K ∪ S
      rw [hFt _ hy]
      exact Or.inl (hone ⟨y.val, hy⟩)
    · change (F (1, y)).val ∈ K ∪ S
      rw [hFs _ hy]
      exact Or.inr hy
  · rintro t y (hy | hy)
    · change F (t, y) = y
      rw [hFt _ (hK hy), hfix t ⟨y.val, hK hy⟩ hy]
      rfl
    · exact hFs _ hy

theorem relativeSubsingleton_of_setRetract {Z : Type} [TopologicalSpace Z] {T K A : Set Z}
    (h : SetRetract T K) (hA : A ⊆ K) (k : ℕ) (hrel : Subsingleton (relH k K A)) :
    Subsingleton (relH k T A) := by
  obtain ⟨hK, H, h0, h1, hfix⟩ := h
  let f : C(K,T) := ⟨fun z => ⟨z.val, hK z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(T,K) := ⟨fun t => ⟨(H (1,t)).val, h1 t⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hr : r.comp f = ContinuousMap.id K := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun z : T => z.val) (hfix 1 (f x) x.property)
  let HH : ContinuousMap.Homotopy (ContinuousMap.id T) (f.comp r) :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  let e : K ≃ₕ T := ⟨f, r, by rw [hr], ⟨HH.symm⟩⟩
  let a : Set K := {z | z.val ∈ A}
  let b : Set T := {z | z.val ∈ A}
  let e' : a ≃ₜ b :=
    { toFun := fun u => ⟨f u.val, u.property⟩
      invFun := fun v => ⟨⟨v.val.val, hA v.property⟩, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hf : MapsTo f a b := fun _ hz => hz
  let := hrel
  exact (I4C.integralRelativeHomologyMap_bijective_of_homotopyEquiv f hf
    ⟨e, rfl⟩ ⟨e'.toHomotopyEquiv, rfl⟩ k).2.subsingleton

end Poincare4D.H1.Handle.I5X
