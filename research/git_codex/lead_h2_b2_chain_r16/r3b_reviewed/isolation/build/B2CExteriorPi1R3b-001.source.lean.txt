import B2CExteriorModelR3b
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.B2S.ExteriorModel
open ProperCobordism Section10Skeleton

local notation "X" => MW
local notation "B" => triad.carrier

private def slideTime (s c t : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * (t : ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) c.property.1)
      (mul_nonneg s.property.1 t.property.1), by
      have hc := mul_le_mul_of_nonneg_left c.property.2 (sub_nonneg.mpr s.property.2)
      have ht := mul_le_mul_of_nonneg_left t.property.2 s.property.1
      linarith⟩

private def slide (c : unitInterval) (s : unitInterval × B) : B :=
  ⟨liftW (s.2.val.val.1, slideTime s.1 c s.2.val.val.2), s.2.property⟩

private theorem slide_continuous (c : unitInterval) : Continuous (slide c) := by
  have hi : Continuous (fun s : unitInterval × B => (s.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous (fun s : unitInterval × B => s.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun s : unitInterval × B => (s.2.val.val.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp hP)
  have htime : Continuous (fun s : unitInterval × B => slideTime s.1 c s.2.val.val.2) :=
    (((continuous_const.sub hi).mul continuous_const).add (hi.mul ht)).subtype_mk _
  exact (((continuous_fst.comp hP).prodMk htime).subtype_mk _).subtype_mk _

private theorem slide_zero (c : unitInterval) (z : B) :
    slide c (0,z) = ⟨liftW (z.val.val.1,c),z.property⟩ := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (c : ℝ) + 0 * (z.val.val.2 : ℝ) = c
  ring

private theorem slide_one (c : unitInterval) (z : B) : slide c (1,z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (c : ℝ) + 1 * (z.val.val.2 : ℝ) = z.val.val.2
  ring

private def faceRetract (c : unitInterval) (A : Set X)
    (hA : A = {y | y ∈ carrier ∧ y.val.2 = c}) : C(B,A) :=
  ⟨fun z => ⟨(slide c (0,z)).val, by
    rw [slide_zero,hA]
    exact ⟨z.property,rfl⟩⟩,
    ((continuous_subtype_val.comp ((slide_continuous c).comp
      (continuous_const.prodMk continuous_id)))).subtype_mk _⟩

private theorem faceRetract_inclusion (c : unitInterval) (A : Set X)
    (hA : A = {y | y ∈ carrier ∧ y.val.2 = c}) (hAB : A ⊆ B)
    (x : A) : faceRetract c A hA (inc A B hAB x) = x := by
  have he : x.val.val.2 = c := (show x.val ∈ {y : MW | y ∈ carrier ∧ y.val.2 = c}
    from hA ▸ x.property).2
  apply Subtype.ext
  change (slide c (0,inc A B hAB x)).val = x.val
  rw [slide_zero]
  apply Subtype.ext
  change (x.val.val.1,c) = x.val.val
  exact Prod.ext rfl he.symm

private def faceHomotopy (c : unitInterval) (A : Set X)
    (hA : A = {y | y ∈ carrier ∧ y.val.2 = c}) (hAB : A ⊆ B) :
    ContinuousMap.Homotopy ((inc A B hAB).comp (faceRetract c A hA)) (ContinuousMap.id B) where
  toContinuousMap := ⟨slide c,slide_continuous c⟩
  map_zero_left := fun z => by apply Subtype.ext; rfl
  map_one_left := slide_one c

private def faceEquiv (c : unitInterval) (A : Set X)
    (hA : A = {y | y ∈ carrier ∧ y.val.2 = c}) (hAB : A ⊆ B) :
    A ≃ₕ B where
  toFun := inc A B hAB
  invFun := faceRetract c A hA
  left_inv := by
    have hr : (faceRetract c A hA).comp (inc A B hAB) = ContinuousMap.id A :=
      ContinuousMap.ext (faceRetract_inclusion c A hA hAB)
    rw [hr]
  right_inv := ⟨faceHomotopy c A hA hAB⟩

private theorem face_pi1 (c : unitInterval) (A : Set X)
    (hA : A = {y | y ∈ carrier ∧ y.val.2 = c}) (hAB : A ⊆ B) :
    Pi1Iso A B hAB := by
  let r := faceRetract c A hA
  let H := faceHomotopy c A hA hAB
  let e := faceEquiv c A hA hAB
  refine ⟨?_,?_,?_⟩
  · intro z
    refine ⟨r z,⟨?_⟩⟩
    exact {
      toContinuousMap := ⟨fun t => slide c (t,z),
        (slide_continuous c).comp (continuous_id.prodMk continuous_const)⟩
      source' := H.map_zero_left z
      target' := H.map_one_left z }
  · intro x y h
    have hrx : r (inc A B hAB x) = x := faceRetract_inclusion c A hA hAB x
    have hry : r (inc A B hAB y) = y := faceRetract_inclusion c A hA hAB y
    simpa only [hrx,hry] using (h.map r.continuous)
  · intro x
    change Bijective (FundamentalGroup.map e.toFun x)
    have hF : (FundamentalGroupoid.map e.toFun).FullyFaithful :=
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor
    constructor
    · intro a b hab
      apply CategoryTheory.End.ext
      apply hF.map_injective
      exact congrArg CategoryTheory.End.asHom hab
    · intro q
      refine ⟨.of (hF.preimage q.asHom), ?_⟩
      apply CategoryTheory.End.ext
      exact hF.map_preimage q.asHom


/-- Both faces of the compact component are equivalent to that same
component by the literal vertical deformation. -/
theorem exterior_product_pi1R3b : Pi1Data triad := by
  have hl : Pi1Iso triad.lower B triad.lower_in := by
    apply face_pi1 0
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨lift_left p 0,rfl⟩
    · rintro ⟨⟨p,hp⟩,ht⟩
      exact ⟨p,Subtype.ext (Prod.ext hp ht.symm)⟩
  have hu : Pi1Iso triad.upper B triad.upper_in := by
    apply face_pi1 1
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨lift_left p 1,rfl⟩
    · rintro ⟨⟨p,hp⟩,ht⟩
      exact ⟨p,Subtype.ext (Prod.ext hp ht.symm)⟩
  refine ⟨hl,hu,?_,?_⟩
  · intro z
    obtain ⟨y,h⟩ := hl.1 z
    exact ⟨y,h.symm⟩
  · intro z
    obtain ⟨y,h⟩ := hu.1 z
    exact ⟨y,h.symm⟩

end Poincare4D.B2S.ExteriorModel
