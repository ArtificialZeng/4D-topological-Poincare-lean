import Submission.P4D.Port436
import Submission.P4D.CompactTranslationEscape
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap

namespace LashofVerticalDisplacement

variable {A B F : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual ambient isotopy: it fixes both time and the horizontal coordinate.
Its inverse subtracts the same displacement, since that coordinate is preserved. -/
def verticalFamily (χ : C(A,ℝ)) (d : ℝ) (v : F) :
    (unitInterval × (A × F)) ≃ₜ (unitInterval × (A × F)) where
  toFun z := (z.1,(z.2.1,z.2.2 + (((z.1 : ℝ) * χ z.2.1 * d) • v)))
  invFun z := (z.1,(z.2.1,z.2.2 - (((z.1 : ℝ) * χ z.2.1 * d) • v)))
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.add
      ((((continuous_subtype_val.comp continuous_fst).mul
        (χ.continuous.comp continuous_snd.fst)).mul continuous_const).smul continuous_const)))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.fst.prodMk
    (continuous_snd.snd.sub
      ((((continuous_subtype_val.comp continuous_fst).mul
        (χ.continuous.comp continuous_snd.fst)).mul continuous_const).smul continuous_const)))

@[simp] theorem verticalFamily_apply (χ : C(A,ℝ)) (d : ℝ) (v : F)
    (t : unitInterval) (a : A) (y : F) :
    verticalFamily χ d v (t,(a,y)) = (t,(a,y + (((t : ℝ) * χ a * d) • v))) := rfl

@[simp] theorem verticalFamily_symm_apply (χ : C(A,ℝ)) (d : ℝ) (v : F)
    (t : unitInterval) (a : A) (y : F) :
    (verticalFamily χ d v).symm (t,(a,y)) =
      (t,(a,y - (((t : ℝ) * χ a * d) • v))) := rfl

@[simp] theorem verticalFamily_zero (χ : C(A,ℝ)) (d : ℝ) (v : F)
    (a : A) (y : F) : verticalFamily χ d v (0,(a,y)) = (0,(a,y)) := by simp

/-- Entire fibres over the cutoff-zero set are fixed at all times. -/
theorem verticalFamily_fixed (χ : C(A,ℝ)) (d : ℝ) (v : F)
    {a : A} (ha : χ a = 0) (t : unitInterval) (y : F) :
    verticalFamily χ d v (t,(a,y)) = (t,(a,y)) := by simp [ha]

/-- Compactness actually supplies one positive displacement, rather than a
presupposed avoidance certificate. The protected set need not be compact. -/
theorem exists_vertical_displacement (χ : C(A,ℝ))
    (L R : Set A) (hL : EqOn χ (fun _ => 1) L) (hR : EqOn χ (fun _ => 0) R)
    (C : Set F) (hC : IsCompact C) (K : Set (A × F)) (hK : IsCompact K)
    (v : F) (hv : v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ (t : unitInterval) (a : A), a ∈ R → ∀ y, verticalFamily χ d v (t,(a,y)) = (t,(a,y))) ∧
      (∀ a ∈ L, ∀ y ∈ C, (verticalFamily χ d v (1,(a,y))).2 ∉ K) := by
  obtain ⟨d,hd,he⟩ := exists_positive_translation_avoiding C (Prod.snd '' K)
    hC (hK.image continuous_snd) v hv
  refine ⟨d,hd,?_,?_⟩
  · intro t a ha y
    exact verticalFamily_fixed χ d v (hR ha) t y
  · intro a ha y hy hk
    have he' := he y hy
    apply he'
    have hs : (verticalFamily χ d v (1,(a,y))).2 = (a,y + d • v) := by
      simp [hL ha]
    rw [hs] at hk
    exact ⟨(a,y + d • v),hk,rfl⟩

/-- Transport to an actual direction-coordinate homeomorphism. No whole
product chart or inverse-domain assertion is assumed: e is a given homeomorphism. -/
def transferredFamily (e : B ≃ₜ F) (χ : C(A,ℝ)) (d : ℝ) (v : F) :
    (unitInterval × (A × B)) ≃ₜ (unitInterval × (A × B)) :=
  let E := (Homeomorph.refl unitInterval).prodCongr ((Homeomorph.refl A).prodCongr e)
  (E.trans (verticalFamily χ d v)).trans E.symm

@[simp] theorem transferredFamily_apply (e : B ≃ₜ F) (χ : C(A,ℝ)) (d : ℝ) (v : F)
    (t : unitInterval) (a : A) (b : B) :
    transferredFamily e χ d v (t,(a,b)) =
      (t,(a,e.symm (e b + (((t : ℝ) * χ a * d) • v)))) := rfl

@[simp] theorem transferredFamily_symm_apply (e : B ≃ₜ F) (χ : C(A,ℝ)) (d : ℝ) (v : F)
    (t : unitInterval) (a : A) (b : B) :
    (transferredFamily e χ d v).symm (t,(a,b)) =
      (t,(a,e.symm (e b - (((t : ℝ) * χ a * d) • v)))) := rfl

@[simp] theorem transferredFamily_zero (e : B ≃ₜ F) (χ : C(A,ℝ)) (d : ℝ) (v : F)
    (a : A) (b : B) : transferredFamily e χ d v (0,(a,b)) = (0,(a,b)) := by simp

/-- The same compact escape and protected-fibre conclusion in actual B
coordinates; all compact images are formed through the given homeomorphism. -/
theorem exists_transferred_vertical_displacement (e : B ≃ₜ F) (χ : C(A,ℝ))
    (L R : Set A) (hL : EqOn χ (fun _ => 1) L) (hR : EqOn χ (fun _ => 0) R)
    (C : Set B) (hC : IsCompact C) (K : Set (A × B)) (hK : IsCompact K)
    (v : F) (hv : v ≠ 0) :
    ∃ d : ℝ, 0 < d ∧
      (∀ (t : unitInterval) (a : A), a ∈ R → ∀ b,
        transferredFamily e χ d v (t,(a,b)) = (t,(a,b))) ∧
      (∀ a ∈ L, ∀ b ∈ C, (transferredFamily e χ d v (1,(a,b))).2 ∉ K) := by
  let E : (A × B) ≃ₜ (A × F) := (Homeomorph.refl A).prodCongr e
  obtain ⟨d,hd,_hfixed,he⟩ := exists_vertical_displacement χ L R hL hR
    (e '' C) (hC.image e.continuous) (E '' K) (hK.image E.continuous) v hv
  refine ⟨d,hd,?_,?_⟩
  · intro t a ha b
    simp [hR ha]
  · intro a ha b hb hk
    apply he a ha (e b) ⟨b,hb,rfl⟩
    have hh := Set.mem_image_of_mem E hk
    simpa [E] using hh

end LashofVerticalDisplacement
