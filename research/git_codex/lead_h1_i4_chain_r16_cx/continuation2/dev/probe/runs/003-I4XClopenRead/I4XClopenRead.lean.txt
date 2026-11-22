import I4CObstruction
import I4XDiskGeneration

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I4C (clopenOptionMap clopenProjection1 sumInlMap sumInlEquiv1
  sumInl_homology1_bijective clopenObstructionMap)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The clopen projection is the actual map into the component when every
point of the source lands there. -/
theorem clopenProjection1_map_inside {C : Set Y} (hc : IsClopen C) (f : C(Z, Y))
    (hf : ∀ z, f z ∈ C) (a : integralSingularHomology 1 Z) :
    clopenProjection1 hc (integralSingularHomologyMap 1 f a) =
      integralSingularHomologyMap 1 (⟨fun z => ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩ : C(Z, C)) a := by
  let fC : C(Z, C) := ⟨fun z => ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩
  have he : (clopenOptionMap hc).comp f = (sumInlMap C).comp fC := by
    apply ContinuousMap.ext
    intro z
    change (clopenOptionMap hc) (f z) = Sum.inl (fC z)
    simp only [clopenOptionMap, ContinuousMap.coe_mk, dite_eq_left (hf z)]
    rfl
  have hMap := integralSingularHomologyMap_comp 1 f (clopenOptionMap hc)
  rw [he, integralSingularHomologyMap_comp] at hMap
  have hm := LinearMap.congr_fun hMap a
  change sumInlEquiv1 C (integralSingularHomologyMap 1 (clopenOptionMap hc)
      (integralSingularHomologyMap 1 f a)) = integralSingularHomologyMap 1 fC a
  simp only [LinearMap.comp_apply] at hm
  rw [← hm]
  exact (LinearEquiv.ofBijective _ (sumInl_homology1_bijective C)).symm_apply_apply _

theorem clopenProjection1_map_outside {C : Set Y} (hc : IsClopen C) (f : C(Z, Y))
    (hf : ∀ z, f z ∉ C) (a : integralSingularHomology 1 Z) :
    clopenProjection1 hc (integralSingularHomologyMap 1 f a) = 0 := by
  let o : C(Z, PUnit.{1}) := ContinuousMap.const Z PUnit.unit
  let j : C(PUnit.{1}, C ⊕ PUnit.{1}) := ⟨Sum.inr, continuous_inr⟩
  have he : (clopenOptionMap hc).comp f = j.comp o := by
    apply ContinuousMap.ext
    intro z
    change (clopenOptionMap hc) (f z) = Sum.inr PUnit.unit
    simp only [clopenOptionMap, ContinuousMap.coe_mk, dite_eq_right (hf z)]
  have hm := integralSingularHomologyMap_comp 1 f (clopenOptionMap hc)
  rw [he, integralSingularHomologyMap_comp] at hm
  have hzero := integralSingularHomology_subsingleton_of_contractible 1 (by decide) PUnit.{1}
  have hab := LinearMap.congr_fun hm a
  simp only [LinearMap.comp_apply, hzero.allEq (integralSingularHomologyMap 1 o a) 0,
    map_zero] at hab
  change sumInlEquiv1 C (integralSingularHomologyMap 1 (clopenOptionMap hc)
      (integralSingularHomologyMap 1 f a)) = 0
  rw [← hab, map_zero]

theorem clopenObstructionMap_kills_connected_boundary {A : Set X} {B : Set Z} {C : Set A}
    [PreconnectedSpace B] (hc : IsClopen C) (f : C(Z, X)) (hf : MapsTo f B A)
    (a : integralRelativeHomology 2 B) :
    clopenObstructionMap hc (integralRelativeHomologyMap 2 f hf a) = 0 := by
  let fA := singularPairRestriction f hf
  let b := integralRelativeConnecting 1 B a
  let j := (singularSubspaceInclusion A).comp (singularSubspaceInclusion C)
  have hn := LinearMap.congr_fun (integralRelativeConnecting_natural 1 f hf) a
  change integralSingularHomologyMap 1 fA b =
    integralRelativeConnecting 1 A (integralRelativeHomologyMap 2 f hf a) at hn
  change integralSingularHomologyMap 1 j
    (clopenProjection1 hc (integralRelativeConnecting 1 A (integralRelativeHomologyMap 2 f hf a))) = 0
  rw [← hn]
  have hpre : IsClopen (fA ⁻¹' C) :=
    ⟨hc.isClosed.preimage fA.continuous, hc.isOpen.preimage fA.continuous⟩
  by_cases hne : (fA ⁻¹' C).Nonempty
  · have hin (z : B) : fA z ∈ C := by
      change z ∈ fA ⁻¹' C
      rw [hpre.eq_univ hne]
      exact mem_univ _
    rw [clopenProjection1_map_inside hc fA hin b]
    let fC : C(B, C) := ⟨fun z => ⟨fA z, hin z⟩, fA.continuous.subtype_mk _⟩
    change ((integralSingularHomologyMap 1 j).comp (integralSingularHomologyMap 1 fC)) b = 0
    rw [← integralSingularHomologyMap_comp]
    have hcomp : j.comp fC = f.comp (singularSubspaceInclusion B) := rfl
    rw [hcomp, integralSingularHomologyMap_comp, LinearMap.comp_apply]
    have hδ : integralSingularHomologyMap 1 (singularSubspaceInclusion B) b = 0 :=
      (integralRelative_exact_subspace 1 B b).mpr ⟨a, rfl⟩
    rw [hδ, map_zero]
  · have hout (z : B) : fA z ∉ C := fun hz => hne ⟨z, hz⟩
    rw [clopenProjection1_map_outside hc fA hout b, map_zero]

theorem obstruction_of_matching_boundary_classes {A : Set X} {C : Set A}
    (hc : IsClopen C)
    (a : integralSingularHomology 1 C) (b : integralSingularHomology 1 (Cᶜ : Set A))
    (he : integralSingularHomologyMap 1
        ((singularSubspaceInclusion A).comp (singularSubspaceInclusion C)) a =
      integralSingularHomologyMap 1
        ((singularSubspaceInclusion A).comp (singularSubspaceInclusion Cᶜ)) b)
    (hn : integralSingularHomologyMap 1
        ((singularSubspaceInclusion A).comp (singularSubspaceInclusion C)) a ≠ 0) :
    ∃ x : integralRelativeHomology 2 A, clopenObstructionMap hc x ≠ 0 := by
  let j := singularSubspaceInclusion A
  let i := singularSubspaceInclusion C
  let k := singularSubspaceInclusion Cᶜ
  let a' := integralSingularHomologyMap 1 i a
  let b' := integralSingularHomologyMap 1 k b
  have hker : integralSingularHomologyMap 1 j (a' - b') = 0 := by
    rw [map_sub, sub_eq_zero]
    change ((integralSingularHomologyMap 1 j).comp (integralSingularHomologyMap 1 i)) a =
      ((integralSingularHomologyMap 1 j).comp (integralSingularHomologyMap 1 k)) b
    rw [← integralSingularHomologyMap_comp, ← integralSingularHomologyMap_comp]
    exact he
  obtain ⟨x, hx⟩ := (integralRelative_exact_subspace 1 A (a' - b')).mp hker
  have hia : clopenProjection1 hc a' = a := by
    rw [clopenProjection1_map_inside hc i (fun z => z.property)]
    have hi : (⟨fun z : C => ⟨i z, z.property⟩,
      i.continuous.subtype_mk _⟩ : C(C, C)) = ContinuousMap.id C := rfl
    rw [hi, integralSingularHomologyMap_id, LinearMap.id_apply]
  refine ⟨x, ?_⟩
  change integralSingularHomologyMap 1 (j.comp i)
    (clopenProjection1 hc (integralRelativeConnecting 1 A x)) ≠ 0
  rw [hx, map_sub, hia]
  have hb : clopenProjection1 hc b' = 0 :=
    clopenProjection1_map_outside hc k (fun z => z.property) _
  rwa [hb, sub_zero]

variable {P : Type} [TopologicalSpace P] {U : Opens P}

private theorem diskTwoBoundary_preconnected : PreconnectedSpace diskTwoBoundary := by
  have hr := Module.one_lt_rank_of_one_lt_finrank
    (by norm_num [Disk] : 1 < Module.finrank ℝ (Disk 2))
  have h := (isPathConnected_sphere hr (0 : Disk 2) (r := 1) zero_le_one).preimage_coe
    (sphere_subset_closedBall : sphere (0 : Disk 2) 1 ⊆ closedBall 0 1)
  have : PathConnectedSpace diskTwoBoundary := isPathConnected_iff_pathConnectedSpace.mp h
  infer_instance

theorem diskSpan_le_obstruction_ker (n : ℕ) (X : Set (W U))
    {C : Set (minusBoundary n X)} (hc : IsClopen C) :
    Submodule.span ℤ (diskClasses n X) ≤ LinearMap.ker (clopenObstructionMap hc) := by
  apply Submodule.span_le.mpr
  rintro z ⟨f, hf, a, rfl⟩
  have := diskTwoBoundary_preconnected
  exact LinearMap.mem_ker.mpr (clopenObstructionMap_kills_connected_boundary hc f hf a)

end Poincare4D.H1.Handle.I4X
