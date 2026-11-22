import I5XActualAdjunction
import I5XRelativeH2
import I4CCollarExcision

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X
open DifferentialGeometry.Topology

theorem relativeSubsingleton_of_pairHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (A : Set X) (B : Set Y) (he : ∀ x, e x ∈ B ↔ x ∈ A)
    (k : ℕ) (h : Subsingleton (integralRelativeHomology k A)) :
    Subsingleton (integralRelativeHomology k B) := by
  let f : C(X,Y) := ⟨e, e.continuous⟩
  have hf : MapsTo f A B := fun x hx => (he x).mpr hx
  let e' : A ≃ₜ B :=
    { toFun := fun a => ⟨e a.val, hf a.property⟩
      invFun := fun b => ⟨e.symm b.val, (he _).mp (by simpa using b.property)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let := h
  exact (I4C.integralRelativeHomologyMap_bijective_of_homotopyEquiv f hf
    ⟨e.toHomotopyEquiv, rfl⟩ ⟨e'.toHomotopyEquiv, rfl⟩ k).2.subsingleton

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z]

abbrev puncturedOpenBallInBall (E : Type) [NormedAddCommGroup E] : Set (ball (0 : E) 1) :=
  {z | z.val ≠ 0}

theorem relativeSubsingleton_of_diskAttachment {M : Set Z} (A : I5C.DiskAttachment E Z M)
    (k : ℕ) (h : Subsingleton (integralRelativeHomology k (puncturedOpenBallInBall E))) :
    Subsingleton (integralRelativeHomology k M) := by
  let X := A.f '' ball (0 : E) 1
  let V : Set Z := {A.f 0}ᶜ
  have hV : IsOpen V := isOpen_compl_singleton
  have hM : M ⊆ V := fun _ hz he =>
    disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, he.symm⟩ hz
  have hcover : interior X ∪ interior V = univ := by
    rw [A.isOpen_interior.interior_eq, hV.interior_eq]
    ext z
    suffices z ∈ X ∨ z ∈ V by simp only [mem_union, mem_univ, iff_true]; exact this
    by_cases hz : z = A.f 0
    · left
      exact ⟨0, mem_ball_self zero_lt_one, hz.symm⟩
    · exact Or.inr hz
  let back (z : X) : closedBall (0 : E) 1 :=
    A.closedBallHomeo.symm ⟨z.val, image_mono ball_subset_closedBall z.property⟩
  have hback : Continuous back :=
    A.closedBallHomeo.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun z : X => image_mono ball_subset_closedBall z.property))
  have hback_mem (z : X) : (back z).val ∈ ball 0 1 := by
    obtain ⟨v, hv, hvz⟩ := z.property
    have heq : (back z).val = v :=
      A.hinj (back z).property (ball_subset_closedBall hv)
        ((A.closedBallHomeo_symm_apply ⟨z.val, image_mono ball_subset_closedBall z.property⟩).trans hvz.symm)
    rwa [heq]
  let e : ball (0 : E) 1 ≃ₜ X :=
    { toFun := fun v => ⟨A.f v.val, mem_image_of_mem A.f v.property⟩
      invFun := fun z => ⟨(back z).val, hback_mem z⟩
      left_inv := fun v => Subtype.ext (A.hinj (back _).property (ball_subset_closedBall v.property)
        (A.closedBallHomeo_symm_apply _))
      right_inv := fun z => Subtype.ext (A.closedBallHomeo_symm_apply _)
      continuous_toFun := (A.hf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp hback).subtype_mk hback_mem }
  have he (v : ball (0 : E) 1) : (e v).val ∈ V ↔ v ∈ puncturedOpenBallInBall E := by
    change A.f v.val ≠ A.f 0 ↔ v.val ≠ 0
    exact ⟨fun h h0 => h (congrArg A.f h0),
      fun h h0 => h (A.hinj (ball_subset_closedBall v.property) (mem_closedBall_self zero_le_one) h0)⟩
  have hXV := relativeSubsingleton_of_pairHomeo e _ {z : X | z.val ∈ V} he k h
  have hZV : Subsingleton (integralRelativeHomology k V) := by
    let := hXV
    exact (I4C.integralRelativeHomologyMap_bijective_of_interior_cover X V hcover k).2.subsingleton
  obtain ⟨H, hH0, hH1, hHfix⟩ := A.puncturedRetract
  let f : C(M, V) := ⟨fun m => ⟨m.val, hM m.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(V, M) :=
    ⟨fun z => ⟨(H (1, z)).val, hH1 z⟩,
      (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hrf : r.comp f = ContinuousMap.id M := by
    apply ContinuousMap.ext
    intro m
    apply Subtype.ext
    exact congrArg (fun z : V => z.val) (hHfix 1 (f m) m.property)
  let HH : ContinuousMap.Homotopy (ContinuousMap.id V) (f.comp r) :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := hH0
      map_one_left := fun _ => rfl }
  let eqv : M ≃ₕ V := ⟨f, r, by rw [hrf], ⟨HH.symm⟩⟩
  have hj : MapsTo (ContinuousMap.id Z) M V := hM
  let := hZV
  exact (I4C.integralRelativeHomologyMap_bijective_of_homotopyEquiv _ hj
    (I4C.homotopyEquiv_id_witness Z) ⟨eqv, rfl⟩ k).1.subsingleton

theorem relativeSubsingleton_of_actualAdjunction (A : Set Z) (hA : IsClosed A)
    (f : E → Z) (hf : Continuous f) (hi : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ Aᶜ)
    (k : ℕ) (h : Subsingleton (integralRelativeHomology k (puncturedOpenBallInBall E))) :
    Subsingleton (relH k (diskUnion A f) A) :=
  relativeSubsingleton_of_diskAttachment (actualDiskAttachment A hA f hf hi hb hd) k h

end Poincare4D.H1.Handle.I5X
