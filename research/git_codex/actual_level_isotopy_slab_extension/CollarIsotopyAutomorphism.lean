import CompactLevelIsotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical

namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment RegularLevelTransport DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ} {hab : a≤b}
  (C : ProductCollar g a b hab) (I : CompactLevelIsotopy (level g b))

/-- Actual identification of the product's lower reference with literal upper level. -/
def upperReference : level g a≃ₜlevel g b := sliceHomeomorph C b ⟨hab,le_rfl⟩

/-- Actual height parameter; this is not an assumed collar-time certificate. -/
def collarTime (s : ℝ) : ℝ := (s-a)/(b-a)

@[simp] theorem collarTime_lower : collarTime (a:=a) (b:=b) a=0 := by
  simp only [collarTime,sub_self,zero_div]

theorem collarTime_upper (hlt : a<b) : collarTime (a:=a) (b:=b) b=1 := by
  exact div_self (sub_ne_zero.mpr (ne_of_gt hlt))

/-- The WHOLE actual product is changed, preserving the actual energy coordinate.
The reference level is explicitly transported to upper level and back. -/
def collarIsotopyHomeomorph : collar g a b≃ₜcollar g a b where
  toFun q := ((upperReference C).symm
    (I.maps (collarTime q.2.val) (upperReference C q.1)),q.2)
  invFun q := ((upperReference C).symm
    ((I.maps (collarTime q.2.val)).symm (upperReference C q.1)),q.2)
  left_inv q := by
    apply Prod.ext
    · change (upperReference C).symm ((I.maps (collarTime q.2.val)).symm
        (upperReference C ((upperReference C).symm
          (I.maps (collarTime q.2.val) (upperReference C q.1)))))=q.1
      rw [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    · rfl
  right_inv q := by
    apply Prod.ext
    · change (upperReference C).symm (I.maps (collarTime q.2.val)
        (upperReference C ((upperReference C).symm
          ((I.maps (collarTime q.2.val)).symm (upperReference C q.1)))))=q.1
      rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]
    · rfl
  continuous_toFun := by
    have hs : Continuous (fun q : collar g a b=>collarTime (a:=a) (b:=b) q.2.val) := by
      unfold collarTime
      fun_prop
    exact ((upperReference C).symm.continuous.comp (I.joint.comp
      (((upperReference C).continuous.comp continuous_fst).prodMk hs))).prodMk continuous_snd
  continuous_invFun := by
    have hs : Continuous (fun q : collar g a b=>collarTime (a:=a) (b:=b) q.2.val) := by
      unfold collarTime
      fun_prop
    exact ((upperReference C).symm.continuous.comp (I.joint_inverse.comp
      (((upperReference C).continuous.comp continuous_fst).prodMk hs))).prodMk continuous_snd

@[simp] theorem collarIsotopyHomeomorph_height (q : collar g a b) :
    (collarIsotopyHomeomorph C I q).2=q.2 := rfl

/-- The COMPLETE lower attachment face is pointwise fixed. -/
theorem collarIsotopyHomeomorph_face (x : level g a) :
    collarIsotopyHomeomorph C I (face g a b hab x)=face g a b hab x := by
  apply Prod.ext
  · change (upperReference C).symm (I.maps (collarTime (a:=a) (b:=b) a)
      (upperReference C x))=x
    rw [collarTime_lower,I.zero,Homeomorph.symm_apply_apply]
  · rfl

/-- The actual quotient seam commutes exactly, so the existing generic
adjunction homeomorphism applies with identity on the ORIGINAL lower base. -/
def collarSourceHomeomorph : source g a b hab≃ₜsource g a b hab :=
  adjunctionHomeomorph (face g a b hab) (attaching g a) (face g a b hab) (attaching g a)
    (Equiv.refl (level g a)) (collarIsotopyHomeomorph C I) (Homeomorph.refl (SublevelSpace g a))
    (collarIsotopyHomeomorph_face C I) (fun _=>rfl)

@[simp] theorem collarSourceHomeomorph_lower (x : SublevelSpace g a) :
    collarSourceHomeomorph C I (adjunctionLower (attaching g a) x)=adjunctionLower (attaching g a) x :=
  adjunctionHomeomorph_lower _ _ _ _ _ _ _ _ _ x

@[simp] theorem collarSourceHomeomorph_collar (q : collar g a b) :
    collarSourceHomeomorph C I (adjunctionCell (face g a b hab) (attaching g a) q)=
      adjunctionCell (face g a b hab) (attaching g a) (collarIsotopyHomeomorph C I q) :=
  adjunctionHomeomorph_cell _ _ _ _ _ _ _ _ _ q

end Poincare4D.ActualLevelIsotopySlabExtension
