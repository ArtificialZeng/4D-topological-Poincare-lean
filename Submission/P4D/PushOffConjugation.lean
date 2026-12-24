/-
DS-016 --- push-off conjugation.

For an arbitrary topological space `X`, a homeomorphism `G : X ≃ₜ X` and a
continuous map `F : C(unitInterval × X, X)`, define the conjugate

  `conjugate G F (t, x) = G.symm (F (t, G x))`.

The source map `F` is the compression family produced by the geometric
consumer; the conjugation moves its domain by `G`, runs the compression and
returns by `G.symm`.  The two inputs `G` and `F` are the only geometric data
of this algebra helper: no compactness, metric, nonempty, finite-index or
properness hypothesis is used, and no whole-hole producer is authored here.

The main exact statements are `conjugate_avoids_original` (a push-off that
keeps the points of `B` away from the compressed time-one range) and
`conjugate_companion_avoids_original` (the version for a whole family whose
time-one image of `D` is already disjoint from `D`).  The calibration at the
end is an actual nonidentity translation of `ℝ` with nonempty `B` and `D`.
-/
import Submission.P4D.Port436
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Maps.Basic
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section

namespace PushOffConjugation

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- The actual continuous conjugate of a compression family `F` by a
homeomorphism `G`: `conjugate G F (t, x) = G.symm (F (t, G x))`. -/
def conjugate (G : X ≃ₜ X) (F : C(unitInterval × X, X)) :
    C(unitInterval × X, X) where
  toFun p := G.symm (F (p.1, G p.2))
  continuous_toFun :=
    G.symm.continuous.comp
      (F.continuous.comp
        (continuous_fst.prodMk (G.continuous.comp continuous_snd)))

/-- The pointwise formula defining the conjugate. -/
theorem conjugate_apply (G : X ≃ₜ X) (F : C(unitInterval × X, X))
    (t : unitInterval) (x : X) :
    conjugate G F (t, x) = G.symm (F (t, G x)) := rfl

/-- The conjugate starts at the identity whenever `F` does. -/
theorem conjugate_zero (G : X ≃ₜ X) (F : C(unitInterval × X, X))
    (hF0 : ∀ x : X, F (0, x) = x) (x : X) :
    conjugate G F (0, x) = x := by
  rw [conjugate_apply, hF0, Homeomorph.symm_apply_apply]

/-- The zero-time slice of the conjugate is the identity map. -/
theorem conjugate_starts_at_id (G : X ≃ₜ X) (F : C(unitInterval × X, X))
    (hF0 : ∀ x : X, F (0, x) = x) :
    (fun x : X => conjugate G F (0, x)) = id := by
  funext x
  exact conjugate_zero G F hF0 x

/-- Every time slice of the conjugate is an open embedding as soon as every
time slice of `F` is one.  The slice is `G.symm ∘ F_t ∘ G`. -/
theorem conjugate_isOpenEmbedding_slice (G : X ≃ₜ X)
    (F : C(unitInterval × X, X))
    (hF : ∀ t : unitInterval, IsOpenEmbedding (fun x : X => F (t, x))) :
    ∀ t : unitInterval,
      IsOpenEmbedding (fun x : X => conjugate G F (t, x)) := by
  intro t
  have h : IsOpenEmbedding
      (fun x : X => G.symm (F (t, G x))) :=
    (Homeomorph.isOpenEmbedding G.symm).comp
      ((hF t).comp (Homeomorph.isOpenEmbedding G))
  simpa only [Function.comp_apply, conjugate_apply] using h

/-- Every time slice of the conjugate is bijective as soon as every time
slice of `F` is bijective. -/
theorem conjugate_bijective_slice (G : X ≃ₜ X)
    (F : C(unitInterval × X, X))
    (hF : ∀ t : unitInterval,
      Function.Bijective (fun x : X => F (t, x))) :
    ∀ t : unitInterval,
      Function.Bijective (fun x : X => conjugate G F (t, x)) := by
  intro t
  have h : Function.Bijective
      (fun x : X => G.symm (F (t, G x))) :=
    G.symm.bijective.comp ((hF t).comp G.bijective)
  simpa only [Function.comp_apply, conjugate_apply] using h

/-- The time-one range of the conjugate is the image under `G.symm` of the
time-one range of `F`.  This is the only range computation used below. -/
theorem range_conjugate_one (G : X ≃ₜ X)
    (F : C(unitInterval × X, X)) :
    range (fun x : X => conjugate G F (1, x)) =
      G.symm '' range (fun x : X => F (1, x)) := by
  have hslice : (fun x : X => conjugate G F (1, x)) =
      G.symm ∘ (fun x : X => F (1, G x)) := rfl
  rw [hslice, Set.range_comp]
  have hG : range (fun x : X => F (1, G x)) =
      range (fun x : X => F (1, x)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨G x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨G.symm x, by
        show F (1, G (G.symm x)) = F (1, x)
        rw [Homeomorph.apply_symm_apply]⟩
  rw [hG]

/-- Main exact push-off statement.  If `F` starts at the identity, all its
slices are open embeddings, `G` carries `B` into `D`, and the time-one range
of `F` misses `D`, then the conjugate starts at the identity, has all slices
open embeddings, and its time-one range misses `B`.

This is the conjugation restoring the same original holes after compression;
`G` and `F` are supplied by the root geometric consumer. -/
theorem conjugate_avoids_original (G : X ≃ₜ X)
    (F : C(unitInterval × X, X))
    (hF0 : ∀ x : X, F (0, x) = x)
    (hF : ∀ t : unitInterval, IsOpenEmbedding (fun x : X => F (t, x)))
    (B D : Set X)
    (hGB : G '' B ⊆ D)
    (hFD : Disjoint (range (fun x : X => F (1, x))) D) :
    ((fun x : X => conjugate G F (0, x)) = id) ∧
      (∀ t : unitInterval,
        IsOpenEmbedding (fun x : X => conjugate G F (t, x))) ∧
      Disjoint (range (fun x : X => conjugate G F (1, x))) B := by
  refine ⟨conjugate_starts_at_id G F hF0,
    conjugate_isOpenEmbedding_slice G F hF, ?_⟩
  rw [Set.disjoint_left]
  intro y hy hyB
  rw [range_conjugate_one] at hy
  obtain ⟨z, hzrange, hzy⟩ := hy
  have hGy : G y = z := by
    rw [← hzy, Homeomorph.apply_symm_apply]
  have hzD : z ∈ D := by
    have hmem : G y ∈ D := hGB ⟨y, hyB, rfl⟩
    rwa [hGy] at hmem
  exact (Set.disjoint_left.mp hFD hzrange) hzD

/-- Exact companion push-off statement.  If all slices of `F` are bijective,
the time-one image of `D` misses `D`, and `G` carries `B` into `D`, then the
time-one image of `B` under the conjugate misses `B`. -/
theorem conjugate_companion_avoids_original (G : X ≃ₜ X)
    (F : C(unitInterval × X, X))
    (hF : ∀ t : unitInterval,
      Function.Bijective (fun x : X => F (t, x)))
    (D B : Set X)
    (hFD : Disjoint ((fun x : X => F (1, x)) '' D) D)
    (hGB : G '' B ⊆ D) :
    Disjoint ((fun x : X => conjugate G F (1, x)) '' B) B := by
  -- The bijectivity of the whole family is part of the consumer contract;
  -- the set-theoretic conclusion uses the specified disjointness data.
  have hbij1 : Function.Bijective (fun x : X => F (1, x)) := hF 1
  rw [Set.disjoint_left]
  intro y hy hyB
  obtain ⟨x, hxB, hxy⟩ := hy
  have hval : G.symm (F (1, G x)) = y := hxy
  have hGy : G y = F (1, G x) := by
    rw [← hval, Homeomorph.apply_symm_apply]
  have hmemD : F (1, G x) ∈ D := by
    have h : G y ∈ D := hGB ⟨y, hyB, rfl⟩
    rwa [hGy] at h
  have hFDmem : F (1, G x) ∈ (fun x : X => F (1, x)) '' D :=
    ⟨G x, hGB ⟨x, hxB, rfl⟩, rfl⟩
  exact (Set.disjoint_left.mp hFD hFDmem) hmemD

/-! ## Calibration: an actual nonidentity translation of `ℝ`

The calibration uses `G x = x + 2` and the translation flow
`F (t, x) = x - t`.  Both `B = [-3/2, -1]` and `D = [1/2, 1]` are nonempty.
The assumptions of `conjugate_companion_avoids_original` are verified
explicitly, and the conjugate is evaluated at the actual point `-2`. -/

/-- Translation of `ℝ` by `a`. -/
def translation (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by ring
  right_inv x := by ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The calibration translation is the expected nonidentity map. -/
theorem translation_apply (a x : ℝ) : translation a x = x + a := rfl

/-- Applying the inverse calibration translation. -/
theorem translation_symm_apply (a x : ℝ) : (translation a).symm x = x - a := rfl

/-- The elementary translation flow `F (t, x) = x - t` (towards the left). -/
def translationFlow : C(unitInterval × ℝ, ℝ) where
  toFun p := p.2 - (p.1 : ℝ)
  continuous_toFun := by fun_prop

/-- Pointwise formula for the translation flow. -/
theorem translationFlow_apply (t : unitInterval) (x : ℝ) :
    translationFlow (t, x) = x - (t : ℝ) := rfl

/-- Every slice of the translation flow is bijective. -/
theorem translationFlow_bijective (t : unitInterval) :
    Function.Bijective (fun x : ℝ => translationFlow (t, x)) := by
  constructor
  · intro x y h
    simp only [translationFlow_apply] at h
    linarith
  · intro y
    exact ⟨y + (t : ℝ), by simp only [translationFlow_apply]; ring⟩

/-- The time-one image of `D = [1/2, 1]` misses `D`. -/
theorem translationFlow_image_D_disjoint :
    Disjoint ((fun x : ℝ => translationFlow (1, x)) '' Icc ((1 : ℝ) / 2) 1)
      (Icc ((1 : ℝ) / 2) 1) := by
  rw [Set.disjoint_left]
  intro y hy hyD
  obtain ⟨x, hx, hxy⟩ := hy
  change translationFlow (1, x) = y at hxy
  rw [translationFlow_apply] at hxy
  norm_num at hxy
  simp only [Set.mem_Icc] at hx hyD
  linarith

/-- The nonidentity translation `G x = x + 2` carries `B = [-3/2, -1]` into
`D = [1/2, 1]`. -/
theorem translation_image_B_subset_D :
    translation 2 '' Icc (-(3 : ℝ) / 2) (-1) ⊆ Icc ((1 : ℝ) / 2) 1 := by
  rintro y ⟨x, hx, rfl⟩
  rw [translation_apply]
  simp only [Set.mem_Icc] at hx ⊢
  constructor <;> linarith

/-- Actual nonempty calibration.  The sets `B` and `D` are nonempty, `G` is
the nonidentity translation by `2`, the companion theorem applies, and at the
concrete point `-3/2 ∈ B` the conjugated time-one slice takes the value `-5/2`,
which is outside `B`. -/
theorem calibration_translation :
    (conjugate (translation 2) translationFlow (1, -(3 : ℝ) / 2) =
      -(5 : ℝ) / 2) ∧
      (-(3 : ℝ) / 2 ∈ Icc (-(3 : ℝ) / 2) (-1)) ∧
      (-(5 : ℝ) / 2 ∉ Icc (-(3 : ℝ) / 2) (-1)) ∧
      ((Icc ((1 : ℝ) / 2) 1).Nonempty) ∧
      Disjoint
        ((fun x : ℝ =>
          conjugate (translation 2) translationFlow (1, x)) ''
            Icc (-(3 : ℝ) / 2) (-1))
        (Icc (-(3 : ℝ) / 2) (-1)) := by
  have hmain : Disjoint
      ((fun x : ℝ => conjugate (translation 2) translationFlow (1, x)) ''
        Icc (-(3 : ℝ) / 2) (-1))
      (Icc (-(3 : ℝ) / 2) (-1)) :=
    conjugate_companion_avoids_original (translation 2) translationFlow
      translationFlow_bijective
      (Icc ((1 : ℝ) / 2) 1) (Icc (-(3 : ℝ) / 2) (-1))
      translationFlow_image_D_disjoint translation_image_B_subset_D
  refine ⟨?_, ?_, ?_, ⟨1, by norm_num⟩, hmain⟩
  · rw [conjugate_apply, translation_apply, translationFlow_apply,
      translation_symm_apply]
    norm_num
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]

end PushOffConjugation
