import DifferentialGeometry.Topology.Attachment.MappingCylinderGluing
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.CompactOpen

/-! Explicit homotopies of the actual mapping-cylinder quotient. The
original target is a strong deformation retract. If the attaching map is
a homotopy equivalence, its actual free end is a homotopy equivalence and
has a strict retraction. No relative deformation onto that free end, or
ordinary-pushout invariance, is assumed or asserted here. -/

noncomputable section

namespace Poincare4D.MappingCylinderHomotopy

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

def freeEnd (f : C(A, X)) : C(A, MappingCylinder f) :=
  (mappingCylinderProduct f).comp ⟨fun a => (a, 1), continuous_id.prodMk continuous_const⟩

theorem freeEnd_apply (f : C(A, X)) (a : A) :
    freeEnd f a = mappingCylinderProduct f (a, 1) := rfl

def contractionTime (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * (t : ℝ), mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1,
    (mul_le_mul_of_nonneg_right (by linarith [s.2.1] : 1 - (s : ℝ) ≤ 1) t.2.1).trans
      (by simpa using t.2.2)⟩

theorem continuous_contractionTime : Continuous (fun p : I × I => contractionTime p.1 p.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

def contractionRep (f : C(A, X)) (s : I) : (A × I) ⊕ X → MappingCylinder f :=
  Sum.elim (fun p => mappingCylinderProduct f (p.1, contractionTime s p.2))
    (mappingCylinderOriginal f)

theorem contractionRep_rel (f : C(A, X)) (s : I) (p q : (A × I) ⊕ X)
    (h : adjunctionRel (fun a : A => (a, (0 : I))) f p q) :
    contractionRep f s p = contractionRep f s q := by
  have hzero (a : A) : contractionRep f s (Sum.inl (a, 0)) =
      contractionRep f s (Sum.inr (f a)) := by
    have ht : contractionTime s 0 = 0 := Subtype.ext (by simp [contractionTime])
    change mappingCylinderProduct f (a, contractionTime s 0) = mappingCylinderOriginal f (f a)
    rw [ht]
    exact mappingCylinder_seam f a
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hzero a
  · exact (hzero a).symm

def contraction (f : C(A, X)) (p : I × MappingCylinder f) : MappingCylinder f :=
  Quot.lift (contractionRep f p.1) (contractionRep_rel f p.1) p.2

theorem contraction_product (f : C(A, X)) (s : I) (p : A × I) :
    contraction f (s, mappingCylinderProduct f p) =
      mappingCylinderProduct f (p.1, contractionTime s p.2) := rfl

theorem contraction_original (f : C(A, X)) (s : I) (x : X) :
    contraction f (s, mappingCylinderOriginal f x) = mappingCylinderOriginal f x := rfl

theorem continuous_contraction (f : C(A, X)) : Continuous (contraction f) := by
  apply (isQuotientMap_adjunctionMk (fun a : A => (a, (0 : I))) f).continuous_lift_prod_right
  have he : (fun p : I × ((A × I) ⊕ X) => contraction f
      (p.1, adjunctionMk (fun a : A => (a, (0 : I))) f p.2)) =
      (Sum.elim
        (fun p : I × (A × I) => mappingCylinderProduct f (p.2.1, contractionTime p.1 p.2.2))
        (fun p : I × X => mappingCylinderOriginal f p.2)) ∘
        Homeomorph.prodSumDistrib := by
    funext p
    rcases p with ⟨s, p | x⟩ <;> rfl
  rw [he]
  apply Continuous.comp _ Homeomorph.prodSumDistrib.continuous
  apply Continuous.sumElim
  · exact (mappingCylinderProduct f).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_contractionTime.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  · exact (mappingCylinderOriginal f).continuous.comp continuous_snd

theorem contraction_zero (f : C(A, X)) (p : MappingCylinder f) : contraction f (0, p) = p := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change mappingCylinderProduct f (p.1, contractionTime 0 p.2) = mappingCylinderProduct f p
      have ht : contractionTime 0 p.2 = p.2 := Subtype.ext (by simp [contractionTime])
      rw [ht]
    | inr x => rfl

theorem contraction_one (f : C(A, X)) (p : MappingCylinder f) :
    contraction f (1, p) = mappingCylinderOriginal f (mappingCylinderRetract f p) := by
  induction p using Quot.ind with
  | mk p =>
    cases p with
    | inl p =>
      change mappingCylinderProduct f (p.1, contractionTime 1 p.2) = mappingCylinderOriginal f (f p.1)
      have ht : contractionTime 1 p.2 = 0 := Subtype.ext (by simp [contractionTime])
      rw [ht]
      exact mappingCylinder_seam f p.1
    | inr x => rfl

def contractionHomotopy (f : C(A, X)) :
    (ContinuousMap.id (MappingCylinder f)).Homotopy
      ((mappingCylinderOriginal f).comp (mappingCylinderRetract f)) where
  toFun := contraction f
  continuous_toFun := continuous_contraction f
  map_zero_left := contraction_zero f
  map_one_left := contraction_one f

def originalEquiv (f : C(A, X)) : MappingCylinder f ≃ₕ X where
  toFun := mappingCylinderRetract f
  invFun := mappingCylinderOriginal f
  left_inv := ⟨(contractionHomotopy f).symm⟩
  right_inv := by
    have he : (mappingCylinderRetract f).comp (mappingCylinderOriginal f) = ContinuousMap.id X := by
      ext x
      rfl
    rw [he]

def freeEndHomotopy (f : C(A, X)) :
    (freeEnd f).Homotopy ((mappingCylinderOriginal f).comp f) where
  toFun p := mappingCylinderProduct f (p.2, unitInterval.symm p.1)
  continuous_toFun := (mappingCylinderProduct f).continuous.comp
    (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
  map_zero_left a := by
    change mappingCylinderProduct f (a, unitInterval.symm 0) = freeEnd f a
    simp only [unitInterval.symm_zero]
    rfl
  map_one_left a := by
    change mappingCylinderProduct f (a, unitInterval.symm 1) = mappingCylinderOriginal f (f a)
    simpa only [unitInterval.symm_one] using mappingCylinder_seam f a

/-- The forward map is the actual free end, with no free-end equivalence
or cylinder deformation conclusion included as an input. -/
def freeEndEquiv (e : A ≃ₕ X) : A ≃ₕ MappingCylinder e.toFun := by
  let d := e.trans (originalEquiv e.toFun).symm
  have h : (freeEnd e.toFun).Homotopic d.toFun := ⟨freeEndHomotopy e.toFun⟩
  exact {
    toFun := freeEnd e.toFun
    invFun := d.invFun
    left_inv := ((Homotopic.refl d.invFun).comp h).trans d.left_inv
    right_inv := (h.comp (Homotopic.refl d.invFun)).trans d.right_inv }

theorem freeEndEquiv_apply (e : A ≃ₕ X) (a : A) :
    freeEndEquiv e a = mappingCylinderProduct e.toFun (a, 1) := rfl

def inverseHomotopy (e : A ≃ₕ X) : (e.invFun.comp e.toFun).Homotopy (ContinuousMap.id A) :=
  e.left_inv.some

/-- A strict retraction onto the free-end parameter space, constructed from
an ordinary homotopy inverse and its actual left homotopy. -/
def freeRetraction (e : A ≃ₕ X) : C(MappingCylinder e.toFun, A) :=
  mappingCylinderDesc e.toFun
    ⟨fun p => inverseHomotopy e (p.2, p.1), (inverseHomotopy e).continuous.comp continuous_swap⟩
    e.invFun (fun a => (inverseHomotopy e).apply_zero a)

theorem freeRetraction_original (e : A ≃ₕ X) (x : X) :
    freeRetraction e (mappingCylinderOriginal e.toFun x) = e.invFun x := rfl

theorem freeRetraction_product (e : A ≃ₕ X) (a : A) (t : I) :
    freeRetraction e (mappingCylinderProduct e.toFun (a, t)) = inverseHomotopy e (t, a) := rfl

theorem freeRetraction_freeEnd (e : A ≃ₕ X) (a : A) :
    freeRetraction e (freeEnd e.toFun a) = a :=
  (inverseHomotopy e).apply_one a

theorem freeRetraction_comp_freeEnd (e : A ≃ₕ X) :
    (freeRetraction e).comp (freeEnd e.toFun) = ContinuousMap.id A := by
  ext a
  exact freeRetraction_freeEnd e a

theorem freeRetraction_homotopic_inverse (e : A ≃ₕ X) :
    (freeEndEquiv e).invFun.Homotopic (freeRetraction e) := by
  have h := (Homotopic.refl (freeRetraction e)).comp (freeEndEquiv e).right_inv
  change ((freeRetraction e).comp ((freeEnd e.toFun).comp (freeEndEquiv e).invFun)).Homotopic
    ((freeRetraction e).comp (ContinuousMap.id (MappingCylinder e.toFun))) at h
  rw [← ContinuousMap.comp_assoc, freeRetraction_comp_freeEnd, ContinuousMap.id_comp,
    ContinuousMap.comp_id] at h
  exact h

/-- This is an ordinary homotopy. It is deliberately not claimed to be
fixed on the free end: that relative correction is a separate obligation. -/
theorem freeEnd_comp_freeRetraction_homotopic (e : A ≃ₕ X) :
    ((freeEnd e.toFun).comp (freeRetraction e)).Homotopic
      (ContinuousMap.id (MappingCylinder e.toFun)) :=
  ((Homotopic.refl (freeEnd e.toFun)).comp
    (freeRetraction_homotopic_inverse e).symm).trans (freeEndEquiv e).right_inv

def freeEndRetractionEquiv (e : A ≃ₕ X) : A ≃ₕ MappingCylinder e.toFun where
  toFun := freeEnd e.toFun
  invFun := freeRetraction e
  left_inv := by
    rw [freeRetraction_comp_freeEnd]
  right_inv := freeEnd_comp_freeRetraction_homotopic e

end Poincare4D.MappingCylinderHomotopy
