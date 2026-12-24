import Submission.P4D.Port436
import Submission.P4D.HornFaceCoordinates
import Submission.P4D.FiniteParameterFamilyPasting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Lashof, printed p294: compatible standard regular simplex faces give a
whole-horn regular family on the SAME physical source. Total regularity is
produced by closed-target descent, not inferred from continuous face descent. -/
noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap
open Convexity.StdSimplex LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHandleContract (RegularFamily)

namespace LashofRegularHornFacePasting

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

/-- An actual finite closed cover of the horn by its whole face subtypes. -/
theorem exists_regular_horn_of_face_subtypes (m : ℕ) (i : Fin (m+2))
    (f : ∀ j : {j : Fin (m+2) // j ≠ i},
      RegularFamily (faceCarrier m i j.val) M Q)
    (hjoin : ∀ j k (z : horn m i)
      (hj : z ∈ faceCarrier m i j.val) (hk : z ∈ faceCarrier m i k.val) (x : M),
      (f j).eval (⟨z,hj⟩,x) = (f k).eval (⟨z,hk⟩,x)) :
    ∃ F : RegularFamily (horn m i) M Q,
      ∀ j (z : faceCarrier m i j.val) (x : M), F.eval (z.val,x) = (f j).eval (z,x) :=
  LashofFiniteParameterPasting.exists_paste_finite
    (fun j : {j : Fin (m+2) // j ≠ i} => faceCarrier m i j.val)
    (fun j => isClosed_faceCarrier m i j.val) (faceCarrier_cover m i) f hjoin

/-- Standard simplex face data with actual coordinate-overlap equality are
transported to closed face subtypes, then pasted with genuine total regularity. -/
theorem exists_regular_horn_of_face_overlap (m : ℕ) (i : Fin (m+2))
    (f : ∀ j : Fin (m+2), j ≠ i → RegularFamily (Face m) M Q)
    (hcompat : ∀ (j k : Fin (m+2)) (hj : j ≠ i) (hk : k ≠ i)
      (z w : Face m), coface j z = coface k w →
      ∀ x : M, (f j hj).eval (z,x) = (f k hk).eval (w,x)) :
    ∃ F : RegularFamily (horn m i) M Q,
      ∀ (j : Fin (m+2)) (hj : j ≠ i) (z : Face m) (x : M),
        F.eval (faceInHorn j hj z,x) = (f j hj).eval (z,x) := by
  let g (j : {j : Fin (m+2) // j ≠ i}) :=
    (f j.val j.property).reparam
      ⟨(faceHomeomorph m i j.val j.property).symm,
        (faceHomeomorph m i j.val j.property).symm.continuous⟩
  have hg : ∀ j k (z : horn m i)
      (hj : z ∈ faceCarrier m i j.val) (hk : z ∈ faceCarrier m i k.val) (x : M),
      (g j).eval (⟨z,hj⟩,x) = (g k).eval (⟨z,hk⟩,x) := by
    intro j k z hj hk x
    apply hcompat j.val k.val j.property k.property _ _ ?_ x
    change coface j.val ((faceHomeomorph m i j.val j.property).symm ⟨z,hj⟩) =
      coface k.val ((faceHomeomorph m i k.val k.property).symm ⟨z,hk⟩)
    have hleft := (faceHomeomorph m i j.val j.property).apply_symm_apply ⟨z,hj⟩
    have hright := (faceHomeomorph m i k.val k.property).apply_symm_apply ⟨z,hk⟩
    exact (congrArg (fun p => p.val.val) hleft).trans
      (congrArg (fun p => p.val.val) hright).symm
  obtain ⟨F,hF⟩ := exists_regular_horn_of_face_subtypes m i g hg
  refine ⟨F,?_⟩
  intro j hj z x
  have h := hF ⟨j,hj⟩ (faceHomeomorph m i j hj z) x
  change F.eval (faceInHorn j hj z,x) =
    (f j hj).eval ((faceHomeomorph m i j hj).symm (faceHomeomorph m i j hj z),x) at h
  simpa only [Homeomorph.symm_apply_apply] using h

/-- Ordinary simplicial double-face compatibility implies equality on every
actual overlap, including intersections of any higher codimension. -/
theorem face_overlap_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : ∀ j : Fin (m+2), j ≠ i → RegularFamily (Face m) M Q)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i) (u : DoubleFace m) (x : M),
      (f a ha).eval (coface b u,x) =
      (f (a.succAbove b) hb).eval (coface (b.predAbove a) u,x)) :
    ∀ (j k : Fin (m+2)) (hj : j ≠ i) (hk : k ≠ i) (z w : Face m),
      coface j z = coface k w →
      ∀ x : M, (f j hj).eval (z,x) = (f k hk).eval (w,x) := by
  intro j k hj hk z w he x
  by_cases hjk : j = k
  · subst k
    have hzw := coface_injective j he
    subst w
    rfl
  · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hjk)
    have hz : z.val b = 0 := by
      calc z.val b = (coface j z).val (j.succAbove b) := (coface_other j z b).symm
           _ = (coface (j.succAbove b) w).val (j.succAbove b) :=
             congrArg (fun y => y.val (j.succAbove b)) he
           _ = 0 := coface_zero _ _
    obtain ⟨u,rfl⟩ := (coface_range_iff b z).mpr hz
    have hw : coface (b.predAbove j) u = w :=
      coface_injective (j.succAbove b) ((coface_double j b u).symm.trans he)
    rw [← hw]
    exact hcompat j b hj hk u x

/-- Actual standard simplex face families satisfying only the standard
simplicial double-face law produce a whole-horn RegularFamily. No spatial
shrinking occurs: every face value at every original x : M is retained. -/
theorem exists_regular_horn_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : ∀ j : Fin (m+2), j ≠ i → RegularFamily (Face m) M Q)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i) (u : DoubleFace m) (x : M),
      (f a ha).eval (coface b u,x) =
      (f (a.succAbove b) hb).eval (coface (b.predAbove a) u,x)) :
    ∃ F : RegularFamily (horn m i) M Q,
      ∀ (j : Fin (m+2)) (hj : j ≠ i) (z : Face m) (x : M),
        F.eval (faceInHorn j hj z,x) = (f j hj).eval (z,x) :=
  exists_regular_horn_of_face_overlap m i f (face_overlap_of_double_faces m i f hcompat)

/-- Nonvacuity: the actual standard identity face families satisfy the double
face condition in every dimension, and the producer pastes them on the horn. -/
theorem exists_identity_horn_from_standard_faces
    (m : ℕ) (i : Fin (m+2)) :
    ∃ F : RegularFamily (horn m i) M M, ∀ (p : horn m i) (x : M), F.eval (p,x) = x := by
  obtain ⟨F,hF⟩ := exists_regular_horn_of_double_faces m i
    (fun _ _ => RegularFamily.identity (Face m) M) (fun _ _ _ _ _ _ => rfl)
  refine ⟨F,?_⟩
  intro p x
  obtain ⟨j,hj,hz⟩ := p.property
  obtain ⟨z,he⟩ := (coface_range_iff j p.val).mpr hz
  have hp : faceInHorn j hj z = p := Subtype.ext he
  have h : F.eval (faceInHorn j hj z,x) = x := hF j hj z x
  simpa only [hp] using h

end LashofRegularHornFacePasting
