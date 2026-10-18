/-
Adapted rectangular strictification from SphereSixComplex/Topology/RelativeHomotopy.lean,
deancureton/sphere-six-complex, commit 895c0a0661501581c34d42fea3c553d4f0ee43b1.
Original project license: Apache-2.0. This adaptation uses only the ordinary
homotopy-extension theorem proved locally for the actual mapping cylinder.
No external project module or mathematical axiom is imported.
-/
import Poincare4D.MappingCylinderHomotopy
import Poincare4D.MappingCylinderFreeEndHEP

/-! Actual free-end strong deformation for a closed embedded attaching map
which is a homotopy equivalence. The rectangular correction makes the
ordinary inverse homotopy pointwise fixed on the actual free end. -/

noncomputable section

namespace Poincare4D.MappingCylinderFreeEndStrong

open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- The proved ordinary free-end HEP, multiplied by an interval via the
compact-open mapping space. All extension equalities remain actual formulas. -/
theorem exists_product_extension (f : C(A, X)) (hf : IsClosedEmbedding f)
    (k : C(I × MappingCylinder f, Y)) (H : C(I × (I × A), Y))
    (h₀ : ∀ t a, H (0, (t, a)) = k (t, freeEnd f a)) :
    ∃ F : C(I × (I × MappingCylinder f), Y),
      (∀ t x, F (0, (t, x)) = k (t, x)) ∧
      ∀ u t a, F (u, (t, freeEnd f a)) = H (u, (t, a)) := by
  let kC : C(MappingCylinder f, C(I, Y)) :=
    ContinuousMap.curry ⟨fun p : MappingCylinder f × I => k (p.2, p.1),
      k.continuous.comp continuous_swap⟩
  let HC : C(I × A, C(I, Y)) :=
    ContinuousMap.curry ⟨fun p : (I × A) × I => H (p.1.1, (p.2, p.1.2)),
      H.continuous.comp (continuous_fst.fst.prodMk (continuous_snd.prodMk continuous_fst.snd))⟩
  have hC : ∀ a, HC (0, a) = kC (MappingCylinderFreeEndHEP.freeEnd f a) := by
    intro a
    ext t
    exact h₀ t a
  obtain ⟨FC, hFC₀, hFC⟩ :=
    MappingCylinderFreeEndHEP.exists_homotopy_extension f hf kC HC hC
  let F : C(I × (I × MappingCylinder f), Y) :=
    ⟨fun p => FC (p.1, p.2.2) p.2.1,
      continuous_eval.comp
        ((FC.continuous.comp (continuous_fst.prodMk continuous_snd.snd)).prodMk continuous_snd.fst)⟩
  refine ⟨F, ?_, ?_⟩
  · intro t x
    exact congrArg (fun g : C(I, Y) => g t) (hFC₀ x)
  · intro u t a
    exact congrArg (fun g : C(I, Y) => g t) (hFC u a)

def foldTime (t : I) : I :=
  ⟨|2 * (t : ℝ) - 1|, abs_nonneg _, by
    rw [abs_le]
    constructor <;> linarith [t.2.1, t.2.2]⟩

theorem foldTime_zero : foldTime 0 = 1 := by
  apply Subtype.ext
  norm_num [foldTime]

theorem foldTime_one : foldTime 1 = 1 := by
  apply Subtype.ext
  norm_num [foldTime]

theorem continuous_foldTime : Continuous foldTime := by
  apply Continuous.subtype_mk
  fun_prop

def rectangleTime (p : I × I) : I := max (foldTime p.2) p.1

theorem rectangleTime_zero (t : I) : rectangleTime (0, t) = foldTime t := max_eq_left bot_le

theorem rectangleTime_one (t : I) : rectangleTime (1, t) = 1 := max_eq_right (foldTime t).2.2

theorem rectangleTime_left (u : I) : rectangleTime (u, 0) = 1 := by
  rw [rectangleTime, foldTime_zero]
  exact max_eq_left u.2.2

theorem rectangleTime_right (u : I) : rectangleTime (u, 1) = 1 := by
  rw [rectangleTime, foldTime_one]
  exact max_eq_left u.2.2

theorem continuous_rectangleTime : Continuous rectangleTime :=
  (continuous_foldTime.comp continuous_snd).max continuous_fst

abbrev retractMap (e : A ≃ₕ X) : C(MappingCylinder e.toFun, MappingCylinder e.toFun) :=
  (freeEnd e.toFun).comp (freeRetraction e)

theorem retractMap_freeEnd (e : A ≃ₕ X) (a : A) :
    retractMap e (freeEnd e.toFun a) = freeEnd e.toFun a :=
  congrArg (freeEnd e.toFun) (freeRetraction_freeEnd e a)

theorem retractMap_idempotent (e : A ≃ₕ X) : (retractMap e).comp (retractMap e) = retractMap e := by
  ext x
  exact retractMap_freeEnd e (freeRetraction e x)

def returnHomotopy (e : A ≃ₕ X) :
    (retractMap e).Homotopy (ContinuousMap.id (MappingCylinder e.toFun)) :=
  (freeEnd_comp_freeRetraction_homotopic e).some

def imageLoop (e : A ≃ₕ X) : (retractMap e).Homotopy (retractMap e) where
  toFun p := returnHomotopy e (p.1, retractMap e p.2)
  continuous_toFun := (returnHomotopy e).continuous.comp
    (continuous_fst.prodMk ((retractMap e).continuous.comp continuous_snd))
  map_zero_left x := by
    rw [(returnHomotopy e).apply_zero]
    exact ContinuousMap.congr_fun (retractMap_idempotent e) x
  map_one_left x := (returnHomotopy e).apply_one (retractMap e x)

abbrev rectangularBase (e : A ≃ₕ X) :
    (ContinuousMap.id (MappingCylinder e.toFun)).Homotopy (retractMap e) :=
  (returnHomotopy e).symm.trans (imageLoop e)

theorem rectangularBase_freeEnd (e : A ≃ₕ X) (t : I) (a : A) :
    rectangularBase e (t, freeEnd e.toFun a) = returnHomotopy e (foldTime t, freeEnd e.toFun a) := by
  rw [rectangularBase, ContinuousMap.Homotopy.trans_apply]
  split_ifs with ht
  · change returnHomotopy e (unitInterval.symm ⟨2 * (t : ℝ), _⟩, freeEnd e.toFun a) = _
    congr 2
    apply Subtype.ext
    simp only [foldTime, unitInterval.coe_symm_eq]
    rw [abs_of_nonpos]
    · ring
    · linarith
  · change returnHomotopy e (⟨2 * (t : ℝ) - 1, _⟩, retractMap e (freeEnd e.toFun a)) = _
    rw [retractMap_freeEnd]
    congr 2
    apply Subtype.ext
    simp only [foldTime]
    rw [abs_of_nonneg]
    linarith

def subspaceRectangle (e : A ≃ₕ X) : C(I × (I × A), MappingCylinder e.toFun) :=
  ⟨fun p => returnHomotopy e (rectangleTime (p.1, p.2.1), freeEnd e.toFun p.2.2),
    (returnHomotopy e).continuous.comp
      ((continuous_rectangleTime.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        ((freeEnd e.toFun).continuous.comp continuous_snd.snd))⟩

theorem subspaceRectangle_zero (e : A ≃ₕ X) (t : I) (a : A) :
    subspaceRectangle e (0, (t, a)) = rectangularBase e (t, freeEnd e.toFun a) := by
  change returnHomotopy e (rectangleTime (0, t), freeEnd e.toFun a) = _
  rw [rectangleTime_zero, rectangularBase_freeEnd]

theorem subspaceRectangle_one (e : A ≃ₕ X) (t : I) (a : A) :
    subspaceRectangle e (1, (t, a)) = freeEnd e.toFun a := by
  change returnHomotopy e (rectangleTime (1, t), freeEnd e.toFun a) = _
  rw [rectangleTime_one, (returnHomotopy e).apply_one]
  rfl

theorem subspaceRectangle_left (e : A ≃ₕ X) (u : I) (a : A) :
    subspaceRectangle e (u, (0, a)) = freeEnd e.toFun a := by
  change returnHomotopy e (rectangleTime (u, 0), freeEnd e.toFun a) = _
  rw [rectangleTime_left, (returnHomotopy e).apply_one]
  rfl

theorem subspaceRectangle_right (e : A ≃ₕ X) (u : I) (a : A) :
    subspaceRectangle e (u, (1, a)) = freeEnd e.toFun a := by
  change returnHomotopy e (rectangleTime (u, 1), freeEnd e.toFun a) = _
  rw [rectangleTime_right, (returnHomotopy e).apply_one]
  rfl

/-- Actual relative correction. Side homotopies compensate the possibly
moving endpoints of the HEP extension; no endpoint preservation is assumed. -/
theorem exists_relative_homotopy (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    Nonempty ((retractMap e).HomotopyRel
      (ContinuousMap.id (MappingCylinder e.toFun)) (range (freeEnd e.toFun))) := by
  obtain ⟨F, hF₀, hF⟩ := exists_product_extension e.toFun hf
    (rectangularBase e).toContinuousMap (subspaceRectangle e) (subspaceRectangle_zero e)
  let g₀ : C(MappingCylinder e.toFun, MappingCylinder e.toFun) :=
    ⟨fun x => F (1, (0, x)), F.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  let g₁ : C(MappingCylinder e.toFun, MappingCylinder e.toFun) :=
    ⟨fun x => F (1, (1, x)), F.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  let L : (ContinuousMap.id (MappingCylinder e.toFun)).HomotopyRel g₀ (range (freeEnd e.toFun)) := {
    toHomotopy := {
      toFun p := F (p.1, (0, p.2))
      continuous_toFun := F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      map_zero_left x := (hF₀ 0 x).trans ((rectangularBase e).apply_zero x)
      map_one_left _ := rfl }
    prop' := by
      intro u x hx
      obtain ⟨a, rfl⟩ := hx
      exact (hF u 0 a).trans (subspaceRectangle_left e u a) }
  let M : g₀.HomotopyRel g₁ (range (freeEnd e.toFun)) := {
    toHomotopy := {
      toFun p := F (1, (p.1, p.2))
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      map_zero_left _ := rfl
      map_one_left _ := rfl }
    prop' := by
      intro t x hx
      obtain ⟨a, rfl⟩ := hx
      exact ((hF 1 t a).trans (subspaceRectangle_one e t a)).trans
        ((hF 1 0 a).trans (subspaceRectangle_one e 0 a)).symm }
  let R : (retractMap e).HomotopyRel g₁ (range (freeEnd e.toFun)) := {
    toHomotopy := {
      toFun p := F (p.1, (1, p.2))
      continuous_toFun := F.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
      map_zero_left x := (hF₀ 1 x).trans ((rectangularBase e).apply_one x)
      map_one_left _ := rfl }
    prop' := by
      intro u x hx
      obtain ⟨a, rfl⟩ := hx
      exact ((hF u 1 a).trans (subspaceRectangle_right e u a)).trans (retractMap_freeEnd e a).symm }
  exact ⟨((L.trans M).trans R.symm).symm⟩

def relativeHomotopy (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) :
    (retractMap e).HomotopyRel (ContinuousMap.id (MappingCylinder e.toFun)) (range (freeEnd e.toFun)) :=
  (exists_relative_homotopy e hf).some

theorem relativeHomotopy_fixed (e : A ≃ₕ X) (hf : IsClosedEmbedding e.toFun) (t : I) (a : A) :
    relativeHomotopy e hf (t, freeEnd e.toFun a) = freeEnd e.toFun a :=
  ((relativeHomotopy e hf).eq_fst t ⟨a, rfl⟩).trans (retractMap_freeEnd e a)

end Poincare4D.MappingCylinderFreeEndStrong
