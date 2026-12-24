import Submission.P4D.Port436
import Submission.P4D.HornFaceCoordinates
import Submission.P4D.FiniteParameterFamilyPasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual regular-family pasting on every face of a coordinate simplex.
The parameter is the literal whole boundary; total regularity is supplied by
the existing finite closed-cover pasting theorem. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped BigOperators ContinuousMap
open Convexity.StdSimplex LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHandleContract (RegularFamily)

namespace LashofRegularBoundaryPasting

/-- The whole boundary consists of all points with a zero coordinate. -/
def Boundary (m : ℕ) : Set (Simplex m) := {z | ∃ j, z.val j = 0}

def boundaryInclusion (m : ℕ) : C(Boundary m, Simplex m) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The original standard coface, regarded as a point of the whole boundary. -/
def faceInBoundary {m : ℕ} (j : Fin (m + 2)) : C(Face m, Boundary m) :=
  ⟨fun z => ⟨coface j z, j, coface_zero j z⟩,
    (continuous_coordinateMap j.succAbove).subtype_mk _⟩

@[simp] theorem boundaryInclusion_faceInBoundary {m : ℕ}
    (j : Fin (m + 2)) (z : Face m) :
    boundaryInclusion m (faceInBoundary j z) = coface j z := rfl

def faceCarrier (m : ℕ) (j : Fin (m + 2)) : Set (Boundary m) :=
  {z | z.val.val j = 0}

theorem isClosed_faceCarrier (m : ℕ) (j : Fin (m + 2)) :
    IsClosed (faceCarrier m j) :=
  isClosed_eq ((continuous_apply j).comp continuous_subtype_val.subtype_val) continuous_const

theorem faceCarrier_cover (m : ℕ) (z : Boundary m) :
    ∃ j : Fin (m + 2), z ∈ faceCarrier m j := z.property

/-- The inverse of a whole boundary face is literal zero-coordinate deletion. -/
def faceHomeomorph (m : ℕ) (j : Fin (m + 2)) :
    Face m ≃ₜ faceCarrier m j where
  toFun z := ⟨faceInBoundary j z, coface_zero j z⟩
  invFun z := ⟨fun k => z.val.val.val (j.succAbove k), by
    constructor
    · intro k
      exact z.val.val.property.1 _
    · have h := z.val.val.property.2
      rw [Fin.sum_univ_succAbove (fun k => z.val.val.val k) j, z.property, zero_add] at h
      exact h⟩
  left_inv z := Subtype.ext (funext (coface_other j z))
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : k = j
    · subst k
      exact (coface_zero _ _).trans z.property.symm
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      exact coface_other _ _ l
  continuous_toFun := (faceInBoundary j).continuous.subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    exact (continuous_apply (j.succAbove k)).comp
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))

@[simp] theorem faceHomeomorph_val (m : ℕ) (j : Fin (m + 2)) (z : Face m) :
    (faceHomeomorph m j z).val = faceInBoundary j z := rfl

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

/-- Ordinary double-face equality controls every actual face intersection. -/
theorem face_overlap_of_double_faces (m : ℕ)
    (f : Fin (m + 2) → RegularFamily (Face m) M Q)
    (hcompat : ∀ (a : Fin (m + 2)) (b : Fin (m + 1))
      (u : DoubleFace m) (x : M),
      (f a).eval (coface b u, x) =
        (f (a.succAbove b)).eval (coface (b.predAbove a) u, x)) :
    ∀ (j k : Fin (m + 2)) (z w : Face m), coface j z = coface k w →
      ∀ x : M, (f j).eval (z, x) = (f k).eval (w, x) := by
  intro j k z w he x
  by_cases hjk : j = k
  · subst k
    have hzw := coface_injective j he
    subst w
    rfl
  · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
    have hz : z.val b = 0 := by
      calc z.val b = (coface j z).val (j.succAbove b) := (coface_other j z b).symm
           _ = (coface (j.succAbove b) w).val (j.succAbove b) :=
             congrArg (fun y => y.val (j.succAbove b)) he
           _ = 0 := coface_zero _ _
    obtain ⟨u, rfl⟩ := (coface_range_iff b z).mpr hz
    have hw : coface (b.predAbove j) u = w :=
      coface_injective (j.succAbove b) ((coface_double j b u).symm.trans he)
    rw [← hw]
    exact hcompat j b u x

/-- All compatible standard faces produce an actual whole-boundary regular
family retaining every original face value at every original spatial point. -/
theorem exists_regular_boundary_of_double_faces (m : ℕ)
    (f : Fin (m + 2) → RegularFamily (Face m) M Q)
    (hcompat : ∀ (a : Fin (m + 2)) (b : Fin (m + 1))
      (u : DoubleFace m) (x : M),
      (f a).eval (coface b u, x) =
        (f (a.succAbove b)).eval (coface (b.predAbove a) u, x)) :
    ∃ F : RegularFamily (Boundary m) M Q,
      ∀ (j : Fin (m + 2)) (z : Face m) (x : M),
        F.eval (faceInBoundary j z, x) = (f j).eval (z, x) := by
  let g (j : Fin (m + 2)) := (f j).reparam
    ⟨(faceHomeomorph m j).symm, (faceHomeomorph m j).symm.continuous⟩
  have hg : ∀ j k (z : Boundary m)
      (hj : z ∈ faceCarrier m j) (hk : z ∈ faceCarrier m k) (x : M),
      (g j).eval (⟨z, hj⟩, x) = (g k).eval (⟨z, hk⟩, x) := by
    intro j k z hj hk x
    apply face_overlap_of_double_faces m f hcompat j k _ _ ?_ x
    have hleft := (faceHomeomorph m j).apply_symm_apply ⟨z, hj⟩
    have hright := (faceHomeomorph m k).apply_symm_apply ⟨z, hk⟩
    exact (congrArg (fun p => p.val.val) hleft).trans
      (congrArg (fun p => p.val.val) hright).symm
  obtain ⟨F, hF⟩ := LashofFiniteParameterPasting.exists_paste_finite
    (faceCarrier m) (isClosed_faceCarrier m) (faceCarrier_cover m) g hg
  refine ⟨F, ?_⟩
  intro j z x
  have h := hF j (faceHomeomorph m j z) x
  change F.eval (faceInBoundary j z, x) =
    (f j).eval ((faceHomeomorph m j).symm (faceHomeomorph m j z), x) at h
  simpa only [Homeomorph.symm_apply_apply] using h

end LashofRegularBoundaryPasting

#print axioms LashofRegularBoundaryPasting.faceHomeomorph
#print axioms LashofRegularBoundaryPasting.face_overlap_of_double_faces
#print axioms LashofRegularBoundaryPasting.exists_regular_boundary_of_double_faces
