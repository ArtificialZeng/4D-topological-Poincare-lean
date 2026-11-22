import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

/-!
# Canonical clopen-summand projection on `H_1` and obstruction map `H_2(X, A) → H_1(X)` (`I4CClopenH1`)

For any topological space `A` and clopen subset `C ⊆ A` (possibly empty), constructs
the canonical linear projection `clopenProjection1 hC : H_1(A; ℤ) →ₗ[ℤ] H_1(C; ℤ)` via
`A → C ⊕ PUnit` and the excision isomorphism `H_1(C) ≅ H_1(C ⊕ PUnit)`.
Then defines `clopenObstructionMap hC : H_2(X, A; ℤ) →ₗ[ℤ] H_1(X; ℤ)` and proves its
exact naturality under continuous pair maps preserving the clopen partition.
-/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Topology
open scoped Classical

universe u

namespace Poincare4D.H1.Handle.I4C
open DifferentialGeometry.Topology

/-- Continuous map `A → C ⊕ PUnit` keeping `C` and collapsing `A \ C` to the point. -/
def clopenOptionMap {A : Type u} [TopologicalSpace A] {C : Set A} (hC : IsClopen C) :
    C(A, C ⊕ PUnit.{u + 1}) :=
  ⟨fun a => if ha : a ∈ C then Sum.inl ⟨a, ha⟩ else Sum.inr PUnit.unit, by
    have hc : ContinuousOn (fun a => if ha : a ∈ C then Sum.inl (⟨a, ha⟩ : C)
        else Sum.inr PUnit.unit) (C ∪ Cᶜ) := by
      apply ContinuousOn.union_of_isClosed _ _ hC.isClosed hC.isOpen.isClosed_compl
      · rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_inl.congr fun a => by
          change Sum.inl a = if ha : a.val ∈ C then Sum.inl ⟨a.val, ha⟩ else Sum.inr PUnit.unit
          rw [dite_eq_left a.property]
      · exact continuousOn_const.congr fun a ha => by
          exact dite_eq_right ha
    simpa [union_compl_self, continuousOn_univ] using hc⟩

/-- Continuous `Sum.inl : C → C ⊕ PUnit`. -/
def sumInlMap (C : Type u) [TopologicalSpace C] : C(C, C ⊕ PUnit.{u + 1}) :=
  ⟨Sum.inl, continuous_inl⟩

/-- `Sum.inl : C → C ⊕ PUnit` induces a bijection on `H_1`. -/
theorem sumInl_homology1_bijective (C : Type u) [TopologicalSpace C] :
    Function.Bijective (integralSingularHomologyMap 1 (sumInlMap C)) := by
  let Z := C ⊕ PUnit.{u + 1}
  let L : Set Z := range (Sum.inl : C → Z)
  let R : Set Z := range (Sum.inr : PUnit.{u + 1} → Z)
  have hL_open : IsOpen L := isOpen_range_inl
  have hR_open : IsOpen R := isOpen_range_inr
  have hcov : R ∪ L = univ := by
    ext z
    cases z <;> simp [L, R]
  have hR_tot : TotallyDisconnectedSpace R := by
    refine ⟨fun s _ _ x _ y _ => ?_⟩
    rcases x.property with ⟨⟨⟩, hx'⟩
    rcases y.property with ⟨⟨⟩, hy'⟩
    exact Subtype.ext (hx'.symm.trans hy')
  have hR1_sub : Subsingleton (integralSingularHomology 1 R) :=
    integralSingularHomology_subsingleton_of_totallyDisconnected 1 (by decide) R
  have hret0 : Function.Injective (integralSingularHomologyMap 0 (singularSubspaceInclusion R)) := by
    let r0 : R := ⟨Sum.inr PUnit.unit, ⟨PUnit.unit, rfl⟩⟩
    let ret : C(Z, R) := ContinuousMap.const Z r0
    have hcomp : ret.comp (singularSubspaceInclusion R) = ContinuousMap.id R := by
      ext ⟨z, ⟨⟨⟩, rfl⟩⟩
      rfl
    have hlin : (integralSingularHomologyMap 0 ret).comp
        (integralSingularHomologyMap 0 (singularSubspaceInclusion R)) = LinearMap.id := by
      rw [← integralSingularHomologyMap_comp, hcomp, integralSingularHomologyMap_id]
    exact Function.LeftInverse.injective (fun a => LinearMap.congr_fun hlin a)
  have hAbsRelZ : Function.Bijective (integralAbsoluteToRelative 1 R) := by
    constructor
    · intro a b hab
      have hsub : integralAbsoluteToRelative 1 R (a - b) = 0 := by rw [map_sub, hab, sub_self]
      obtain ⟨r, hr⟩ := (integralRelative_exact_absolute 1 R (a - b)).mp hsub
      have hr0 : r = 0 := hR1_sub.allEq r 0
      rw [hr0, map_zero] at hr
      exact sub_eq_zero.mp hr.symm
    · intro y
      have hconn : integralRelativeConnecting 0 R y = 0 := by
        apply hret0
        rw [map_zero]
        exact (integralRelative_exact_subspace 0 R _).mpr ⟨y, rfl⟩
      exact (integralRelative_exact_relative 0 R y).mp hconn
  have hexc : Function.Bijective (integralRelativeHomologyMap 1 (singularSubspaceInclusion L)
      (subspaceIntersection_mapsTo R L)) := by
    let E := integralRelativeOpenExcisionIso 1 R L hR_open hL_open hcov
    exact ⟨(ModuleCat.mono_iff_injective E.hom).mp inferInstance,
      (ModuleCat.epi_iff_surjective E.hom).mp inferInstance⟩
  have hinter : subspaceIntersection R L = (∅ : Set L) := by
    ext ⟨z, c, hc⟩
    simp only [subspaceIntersection, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨u, hu⟩
    exact Sum.inl_ne_inr (hc.trans hu.symm)
  have hAbsRelL : Function.Bijective (integralAbsoluteToRelative 1 (subspaceIntersection R L)) := by
    rw [hinter]
    exact (integralAbsoluteToRelativeEmptyEquiv 1 L).bijective
  let eCL : C ≃ₜ L :=
    { toFun := fun c => ⟨Sum.inl c, ⟨c, rfl⟩⟩
      invFun := fun l => match l with
        | ⟨Sum.inl c, _⟩ => c
        | ⟨Sum.inr _, h⟩ => absurd h (by rintro ⟨c, hc⟩; exact Sum.inl_ne_inr hc)
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨_, c, rfl⟩; rfl
      continuous_toFun := continuous_inl.subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro s hs
        have heq : (fun l : L => match l with
            | ⟨Sum.inl c, _⟩ => c
            | ⟨Sum.inr _, h⟩ => absurd h (by rintro ⟨c, hc⟩; exact Sum.inl_ne_inr hc)) ⁻¹' s =
            Subtype.val ⁻¹' (Sum.inl '' s) := by
          ext ⟨z, c, hc⟩
          subst hc
          simp
        rw [heq]
        exact (isOpen_sum_iff.mpr ⟨by simpa [Sum.inl_injective.preimage_image] using hs,
          by simp⟩).preimage continuous_subtype_val }
  have hCL : Function.Bijective (integralSingularHomologyMap 1 (⟨eCL, eCL.continuous⟩ : C(C, L))) :=
    (integralSingularHomologyHomotopyEquiv 1 eCL.toHomotopyEquiv).bijective
  have hcomp_map : (singularSubspaceInclusion L).comp (⟨eCL, eCL.continuous⟩ : C(C, L)) =
      sumInlMap C := rfl
  have hsq : integralAbsoluteToRelative 1 R ∘ integralSingularHomologyMap 1 (sumInlMap C) =
      (integralRelativeHomologyMap 1 (singularSubspaceInclusion L)
          (subspaceIntersection_mapsTo R L) ∘
        integralAbsoluteToRelative 1 (subspaceIntersection R L)) ∘
        integralSingularHomologyMap 1 (⟨eCL, eCL.continuous⟩ : C(C, L)) := by
    ext a
    change (integralAbsoluteToRelative 1 R).comp (integralSingularHomologyMap 1 (sumInlMap C)) a =
      ((integralRelativeHomologyMap 1 (singularSubspaceInclusion L)
          (subspaceIntersection_mapsTo R L)).comp
        (integralAbsoluteToRelative 1 (subspaceIntersection R L))).comp
        (integralSingularHomologyMap 1 (⟨eCL, eCL.continuous⟩ : C(C, L))) a
    rw [← hcomp_map, integralSingularHomologyMap_comp, ← LinearMap.comp_assoc,
      integralAbsoluteToRelative_natural 1 (singularSubspaceInclusion L)
        (subspaceIntersection_mapsTo R L)]
  have hright : Function.Bijective
      ((integralRelativeHomologyMap 1 (singularSubspaceInclusion L)
          (subspaceIntersection_mapsTo R L) ∘
        integralAbsoluteToRelative 1 (subspaceIntersection R L)) ∘
        integralSingularHomologyMap 1 (⟨eCL, eCL.continuous⟩ : C(C, L))) :=
    (hexc.comp hAbsRelL).comp hCL
  exact (hAbsRelZ.of_comp_iff' _).mp (hsq ▸ hright)

/-- Canonical `H_1(C ⊕ PUnit) ≃ₗ[ℤ] H_1(C)`. -/
def sumInlEquiv1 (C : Type u) [TopologicalSpace C] :
    integralSingularHomology 1 (C ⊕ PUnit.{u + 1}) ≃ₗ[ℤ] integralSingularHomology 1 C :=
  (LinearEquiv.ofBijective _ (sumInl_homology1_bijective C)).symm

/-- Canonical projection `H_1(A; ℤ) →ₗ[ℤ] H_1(C; ℤ)` onto a clopen subset `C ⊆ A`. -/
def clopenProjection1 {A : Type u} [TopologicalSpace A] {C : Set A} (hC : IsClopen C) :
    integralSingularHomology 1 A →ₗ[ℤ] integralSingularHomology 1 C :=
  (sumInlEquiv1 C).toLinearMap.comp (integralSingularHomologyMap 1 (clopenOptionMap hC))

/-- Naturality of `clopenProjection1` under continuous maps preserving the clopen partition. -/
theorem clopenProjection1_natural {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) {C : Set A} {D : Set B} (hC : IsClopen C) (hD : IsClopen D)
    (hCD : ∀ a : A, a ∈ C ↔ f a ∈ D) :
    (clopenProjection1 hD).comp (integralSingularHomologyMap 1 f) =
      (integralSingularHomologyMap 1 (singularPairRestriction f (fun a ha => (hCD a).mp ha))).comp
        (clopenProjection1 hC) := by
  let fC : C(C, D) := singularPairRestriction f (fun a ha => (hCD a).mp ha)
  let fSum : C(C ⊕ PUnit.{u + 1}, D ⊕ PUnit.{u + 1}) :=
    ⟨Sum.map fC id, continuous_sumMap.mpr ⟨fC.continuous, continuous_id⟩⟩
  have h1 : fSum.comp (clopenOptionMap hC) = (clopenOptionMap hD).comp f := by
    ext a
    dsimp [fSum, clopenOptionMap, fC, singularPairRestriction]
    by_cases ha : a ∈ C
    · rw [dite_eq_left ha, dite_eq_left ((hCD a).mp ha)]; rfl
    · rw [dite_eq_right ha, dite_eq_right (fun h => ha ((hCD a).mpr h))]; rfl
  have h2 : fSum.comp (sumInlMap C) = (sumInlMap D).comp fC := by
    ext c; rfl
  have hsum : (integralSingularHomologyMap 1 (sumInlMap D)).comp
      (integralSingularHomologyMap 1 fC) =
      (integralSingularHomologyMap 1 fSum).comp (integralSingularHomologyMap 1 (sumInlMap C)) := by
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, h2]
  have hinv : (sumInlEquiv1 D).toLinearMap.comp (integralSingularHomologyMap 1 fSum) =
      (integralSingularHomologyMap 1 fC).comp (sumInlEquiv1 C).toLinearMap := by
    ext z
    apply (sumInl_homology1_bijective D).1
    have hD_apply : ∀ w, integralSingularHomologyMap 1 (sumInlMap D) (sumInlEquiv1 D w) = w :=
      fun w => (LinearEquiv.ofBijective _ (sumInl_homology1_bijective D)).apply_symm_apply w
    have hC_apply : ∀ w, integralSingularHomologyMap 1 (sumInlMap C) (sumInlEquiv1 C w) = w :=
      fun w => (LinearEquiv.ofBijective _ (sumInl_homology1_bijective C)).apply_symm_apply w
    calc
      integralSingularHomologyMap 1 (sumInlMap D)
          (((sumInlEquiv1 D).toLinearMap.comp (integralSingularHomologyMap 1 fSum)) z)
        = integralSingularHomologyMap 1 fSum z := hD_apply _
      _ = integralSingularHomologyMap 1 fSum
            (integralSingularHomologyMap 1 (sumInlMap C) (sumInlEquiv1 C z)) := by
            rw [hC_apply]
      _ = ((integralSingularHomologyMap 1 fSum).comp
            (integralSingularHomologyMap 1 (sumInlMap C))) (sumInlEquiv1 C z) := rfl
      _ = ((integralSingularHomologyMap 1 (sumInlMap D)).comp
            (integralSingularHomologyMap 1 fC)) (sumInlEquiv1 C z) := by rw [← hsum]
      _ = integralSingularHomologyMap 1 (sumInlMap D)
            (((integralSingularHomologyMap 1 fC).comp (sumInlEquiv1 C).toLinearMap) z) := rfl
  calc
    (clopenProjection1 hD).comp (integralSingularHomologyMap 1 f)
      = (sumInlEquiv1 D).toLinearMap.comp
          ((integralSingularHomologyMap 1 (clopenOptionMap hD)).comp
            (integralSingularHomologyMap 1 f)) := by
          simp only [clopenProjection1, LinearMap.comp_assoc]
    _ = (sumInlEquiv1 D).toLinearMap.comp
          ((integralSingularHomologyMap 1 fSum).comp
            (integralSingularHomologyMap 1 (clopenOptionMap hC))) := by
          rw [← integralSingularHomologyMap_comp, ← h1, integralSingularHomologyMap_comp]
    _ = ((sumInlEquiv1 D).toLinearMap.comp (integralSingularHomologyMap 1 fSum)).comp
          (integralSingularHomologyMap 1 (clopenOptionMap hC)) := by
          simp only [LinearMap.comp_assoc]
    _ = (integralSingularHomologyMap 1 fC).comp (clopenProjection1 hC) := by
          rw [hinv]; simp only [clopenProjection1, LinearMap.comp_assoc]

/-- The obstruction homomorphism `Ψ(X, A, C) : H_2(X, A; ℤ) →ₗ[ℤ] H_1(X; ℤ)`:
boundary `∂ : H_2(X, A) → H_1(A)`, followed by clopen projection `H_1(A) → H_1(C)`,
followed by inclusion `H_1(C) → H_1(X)`. -/
def clopenObstructionMap {X : Type u} [TopologicalSpace X] {A : Set X} {C : Set A}
    (hC : IsClopen C) :
    integralRelativeHomology 2 A →ₗ[ℤ] integralSingularHomology 1 X :=
  (integralSingularHomologyMap 1
    ((singularSubspaceInclusion A).comp (singularSubspaceInclusion C))).comp
    ((clopenProjection1 hC).comp (integralRelativeConnecting 1 A))

/-- Exact naturality of `clopenObstructionMap` under any continuous pair map preserving the clopen partition. -/
theorem clopenObstructionMap_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    {C : Set A} {D : Set B} (hC : IsClopen C) (hD : IsClopen D)
    (hCD : ∀ a : A, a ∈ C ↔ singularPairRestriction f hf a ∈ D) :
    (integralSingularHomologyMap 1 f).comp (clopenObstructionMap hC) =
      (clopenObstructionMap hD).comp (integralRelativeHomologyMap 2 f hf) := by
  let fA : C(A, B) := singularPairRestriction f hf
  let fC : C(C, D) := singularPairRestriction fA (fun a ha => (hCD a).mp ha)
  let incCX : C(C, X) := (singularSubspaceInclusion A).comp (singularSubspaceInclusion C)
  let incDY : C(D, Y) := (singularSubspaceInclusion B).comp (singularSubspaceInclusion D)
  have hcomp : f.comp incCX = incDY.comp fC := rfl
  have h1 : (integralSingularHomologyMap 1 f).comp (integralSingularHomologyMap 1 incCX) =
      (integralSingularHomologyMap 1 incDY).comp (integralSingularHomologyMap 1 fC) := by
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp, hcomp]
  have h2 := clopenProjection1_natural fA hC hD hCD
  have h3 := integralRelativeConnecting_natural 1 f hf
  calc
    (integralSingularHomologyMap 1 f).comp (clopenObstructionMap hC)
      = ((integralSingularHomologyMap 1 f).comp (integralSingularHomologyMap 1 incCX)).comp
          ((clopenProjection1 hC).comp (integralRelativeConnecting 1 A)) := rfl
    _ = (integralSingularHomologyMap 1 incDY).comp
          (((integralSingularHomologyMap 1 fC).comp (clopenProjection1 hC)).comp
            (integralRelativeConnecting 1 A)) := by
          rw [h1]; rfl
    _ = (integralSingularHomologyMap 1 incDY).comp
          ((clopenProjection1 hD).comp
            ((integralSingularHomologyMap 1 fA).comp (integralRelativeConnecting 1 A))) := by
          rw [← h2]; rfl
    _ = (clopenObstructionMap hD).comp (integralRelativeHomologyMap 2 f hf) := by
          rw [h3]; rfl

end Poincare4D.H1.Handle.I4C
