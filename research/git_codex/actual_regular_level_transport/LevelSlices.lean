import ActualNativeRegularCollar

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.RegularLevelTransport
open RegularCollarAttachment

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}

/-- The genuine fixed-time fiber of the source PRODUCT, with no resident
or desired target map assumed. Empty levels are covered as well. -/
def fixedTimeHomeomorph (t : ℝ) (ht : t∈Icc a b) :
    level g a ≃ₜ {q : collar g a b // q.2.val=t} where
  toFun x := ⟨(x,⟨t,ht⟩),rfl⟩
  invFun q := q.val.1
  left_inv _ := rfl
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext q.property.symm
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The fixed energy fiber of the actual slab is the LITERAL level subtype. -/
def slabFiberHomeomorph (t : ℝ) (ht : t∈Icc a b) :
    {z : {x : X // g x∈Icc a b} // g z.val=t} ≃ₜ level g t where
  toFun z := ⟨z.val.val,z.property⟩
  invFun x := ⟨⟨x.val,by rw [x.property]; exact ht⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Restrict the SAME actual slab product to a fixed energy. -/
def sliceHomeomorph (C : ProductCollar g a b hab) (t : ℝ) (ht : t∈Icc a b) :
    level g a ≃ₜ level g t :=
  (fixedTimeHomeomorph (g:=g) t ht).trans
    ((C.homeo.subtype (fun q => by rw [C.level_value])).trans (slabFiberHomeomorph t ht))

theorem sliceHomeomorph_point (C : ProductCollar g a b hab) (t : ℝ) (ht : t∈Icc a b)
    (x : level g a) :
    (sliceHomeomorph C t ht x).val=(C.homeo (x,⟨t,ht⟩)).val := rfl

theorem sliceHomeomorph_inverse_point (C : ProductCollar g a b hab)
    (t : ℝ) (ht : t∈Icc a b) (x : level g t) :
    (sliceHomeomorph C t ht).symm x=
      (C.homeo.symm ⟨x.val,by rw [x.property]; exact ht⟩).1 := rfl

theorem sliceHomeomorph_initial (C : ProductCollar g a b hab) :
    sliceHomeomorph C a ⟨le_rfl,hab⟩=Homeomorph.refl (level g a) := by
  apply Homeomorph.ext
  intro x
  apply Subtype.ext
  exact C.face_value x

/-- Maps between two original levels are produced by the SAME source product,
so three-level compatibility is a theorem, not an additional certificate. -/
def between (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b)
    (t : ℝ) (ht : t∈Icc a b) : level g s≃ₜlevel g t :=
  (sliceHomeomorph C s hs).symm.trans (sliceHomeomorph C t ht)

theorem between_point (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b)
    (t : ℝ) (ht : t∈Icc a b) (x : level g s) :
    (between C s hs t ht x).val=
      (C.homeo ((sliceHomeomorph C s hs).symm x,⟨t,ht⟩)).val := rfl

theorem between_refl (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b) :
    between C s hs s hs=Homeomorph.refl (level g s) := by
  apply Homeomorph.ext
  intro x
  change sliceHomeomorph C s hs ((sliceHomeomorph C s hs).symm x)=x
  exact (sliceHomeomorph C s hs).apply_symm_apply x

theorem between_symm (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b)
    (t : ℝ) (ht : t∈Icc a b) :
    (between C s hs t ht).symm=between C t ht s hs := rfl

theorem between_comp (C : ProductCollar g a b hab)
    (r : ℝ) (hr : r∈Icc a b) (s : ℝ) (hs : s∈Icc a b)
    (t : ℝ) (ht : t∈Icc a b) (x : level g r) :
    between C s hs t ht (between C r hr s hs x)=between C r hr t ht x := by
  change sliceHomeomorph C t ht
    ((sliceHomeomorph C s hs).symm
      (sliceHomeomorph C s hs ((sliceHomeomorph C r hr).symm x)))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The whole time-dependent realization is jointly continuous into the
ORIGINAL ambient space. This is not an ambient isotopy assertion. -/
def sweep (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b) :
    level g s × times a b→X :=
  fun q => (C.homeo ((sliceHomeomorph C s hs).symm q.1,q.2)).val

theorem continuous_sweep (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b) :
    Continuous (sweep C s hs) := by
  exact continuous_subtype_val.comp (C.homeo.continuous.comp
    (((sliceHomeomorph C s hs).symm.continuous.comp continuous_fst).prodMk continuous_snd))

theorem sweep_level (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b)
    (q : level g s × times a b) : g (sweep C s hs q)=q.2.val := C.level_value _

theorem sweep_at (C : ProductCollar g a b hab) (s : ℝ) (hs : s∈Icc a b)
    (t : ℝ) (ht : t∈Icc a b) (x : level g s) :
    sweep C s hs (x,⟨t,ht⟩)=(between C s hs t ht x).val := rfl

end Poincare4D.RegularLevelTransport
