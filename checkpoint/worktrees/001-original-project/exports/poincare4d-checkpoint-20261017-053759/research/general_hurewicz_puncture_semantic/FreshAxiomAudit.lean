import PoincareLib.Topology.Homotopy.Hurewicz.HurewiczInjectivity
import Poincare4D.PunctureLowHomotopy

/-!
# All positive homotopy groups of a punctured homotopy four-sphere

This uses the general Hurewicz injectivity proof, ported from the exact
frenzymath/PoincareConjecture snapshot recorded in the adjacent provenance.
The singular homology and coefficient objects are the existing benchmark
objects, as verified by definitional equalities below.

No CW homotopy type, contractibility, or Euclidean puncture is asserted.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap
open Metric Set DifferentialGeometry.Topology

namespace Poincare4D.GeneralPunctureHomotopy

universe u

/-- The existing integral coefficient object is exactly the one used by
    the imported general Hurewicz theorem. -/
theorem integerCoefficients_defeq :
    SingularPair.integerCoefficients.{u} = ModuleCat.of ℤ (ULift.{u} ℤ) := rfl

/-- Both APIs use the same actual singular simplicial set chain complex. -/
theorem singularHomology_defeq (X : TopCat.{u}) (n : ℕ) :
    SingularPair.singularHomology SingularPair.integerCoefficients.{u} X n =
      (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{u} ℤ)) n := rfl

/-- Strong induction applies general Hurewicz injectivity in every degree. -/
theorem homotopyGroup_subsingleton_of_simplyConnected_acyclic
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : SingularPair.acyclic SingularPair.integerCoefficients.{u} (TopCat.of X))
    (x : X) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n X x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n
      exact HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hlow (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
          Subsingleton (HomotopyGroup.Pi k X x) := ih k (by omega) hk
      refine ⟨fun a b => ?_⟩
      apply Poincare.Topology.homotopyGroupSingularHomologyMap_injective
        (TopCat.of X) x m hlow
      exact (hX.1 (m + 2) (by omega)).eq_of_tgt _ _

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- Under the exact benchmark hypotheses, every puncture has trivial
    homotopy groups in every positive degree, at every basepoint. -/
theorem homotopyGroup_subsingleton_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) (q : ({p}ᶜ : Set M))
    (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n ({p}ᶜ : Set M) q) := by
  let := simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  exact homotopyGroup_subsingleton_of_simplyConnected_acyclic
    (acyclic_compl_singleton_of_homotopyEquiv_sphere4 h p) q n hn

/-- Every map of every positive-dimensional standard sphere into a puncture
    is null-homotopic.  This conclusion is not identified with contractibility. -/
theorem sphereMap_nullhomotopic_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) (n : ℕ)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, ({p}ᶜ : Set M))) :
    f.Nullhomotopic := by
  let := simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let q : ({p}ᶜ : Set M) := Classical.choice inferInstance
  let := homotopyGroup_subsingleton_compl_singleton_of_homotopyEquiv_sphere4
    h p q (n + 1) (by omega)
  exact sphereMap_nullhomotopic_of_homotopyGroup_subsingleton n q f

end Poincare4D.GeneralPunctureHomotopy

#print axioms Poincare.Topology.simplicialSimplexDifference_d_eq_zero
#print axioms Poincare.Topology.singularConstantSimplex
#print axioms Poincare.Topology.singularConstantSimplex_face
#print axioms Poincare.Topology.singularConstantSimplex_map
#print axioms Poincare.Topology.singularSimplexDifference_d_eq_zero
#print axioms Poincare.Topology.simplicialSimplexDifferenceHomologyClass
#print axioms Poincare.Topology.simplicialSimplexDifferenceHomologyClass_naturality
#print axioms Poincare.Topology.simplicialSimplexDifferenceHomologyClass_eq_of_boundary
#print axioms Poincare.Topology.singularSimplexHomologyClass
#print axioms Poincare.Topology.singularSimplexHomologyClass_eq_of_homotopy
#print axioms Poincare.Topology.singularSimplexHomologyClass_naturality
#print axioms Poincare.Topology.singularSimplexHomologyClass_const
#print axioms Poincare.Topology.singularSimplexHomologyClass_eq_of_simplex_homotopy
#print axioms Poincare.Topology.simplicialPrism_onSimplex
#print axioms Poincare.Topology.simplicialPrism_difference_boundary
#print axioms Poincare.Topology.singularPrism_piece_eq_of_agree
#print axioms Poincare.Topology.singularPrism_boundary_of_constant_faces
#print axioms Poincare.Topology.exists_cube_homotopy_of_boundary_homotopy
#print axioms Poincare.Topology.cube_homotopicRel_of_homotopies_with_same_boundary
#print axioms Poincare.Topology.exists_cube_homotopy_extension
#print axioms Poincare.Topology.exists_cube_cylinder_homeomorph
#print axioms Poincare.Topology.exists_cube_nullhomotopy_with_prescribed_boundary
#print axioms Poincare.Topology.exists_stdSimplex_cube_coordinates
#print axioms Poincare.Topology.stdSimplex_cube_coordinates_boundary_iff
#print axioms Poincare.Topology.stdSimplex_cube_coordinates_injOn
#print axioms Poincare.Topology.stdSimplex_cube_coordinates_surjective
#print axioms Poincare.Topology.exists_stdSimplex_map_of_cube_boundary
#print axioms Poincare.Topology.stdSimplex_cube_coordinates_homotopicRel_iff
#print axioms Poincare.Topology.exists_cube_closedBall_homeomorph
#print axioms Poincare.Topology.exists_onePoint_quotient_of_isOpen
#print axioms Poincare.Topology.exists_cube_sphere_quotient_of_card_eq
#print axioms Poincare.Topology.exists_sphere_genLoopEquiv
#print axioms Poincare.Topology.stdSimplex_cube_coordinates_cons
#print axioms Poincare.Topology.stdSimplex_three_face_fold_cube_first
#print axioms Poincare.Topology.stdSimplex_three_face_fold_cube_second
#print axioms Poincare.Topology.exists_stdSimplex_three_face_fold
#print axioms Poincare.Topology.stdSimplex_three_face_fold_homotopicRel
#print axioms Poincare.Topology.exists_closedBall_cylinder_retraction
#print axioms Poincare.Topology.exists_closedBall_homotopy_extension
#print axioms Poincare.Topology.sphere_nullhomotopic_iff_extends_closedBall
#print axioms Poincare.Topology.exists_closedBall_cylinder_deformation
#print axioms Poincare.Topology.pointedSimplex_alternating_face_sum
#print axioms Poincare.Topology.mapGenLoop
#print axioms Poincare.Topology.mapGenLoop_homotopic
#print axioms Poincare.Topology.homotopyGroupMap
#print axioms Poincare.Topology.homotopyGroupMap_mk
#print axioms Poincare.Topology.homotopyGroupSingularHomologyMap_injective
#print axioms Poincare.Topology.genLoopSingularSimplex
#print axioms Poincare.Topology.genLoopSingularSimplex_face
#print axioms Poincare.Topology.genLoopSingularSimplex_const
#print axioms Poincare.Topology.genLoopSingularSimplex_map
#print axioms Poincare.Topology.genLoopSingularHomologyClass
#print axioms Poincare.Topology.genLoopSingularHomologyClass_eq_of_homotopic
#print axioms Poincare.Topology.homotopyGroupSingularHomologyMap
#print axioms Poincare.Topology.homotopyGroupSingularHomologyMap_mk
#print axioms Poincare.Topology.homotopyGroupSingularHomologyMap_one
#print axioms Poincare.Topology.homotopyGroupSingularHomologyMap_naturality
#print axioms Convexity.StdSimplex.coordinateSetUnique
#print axioms Convexity.StdSimplex.coordinateZeroUnique
#print axioms Convexity.StdSimplex.coordinate_sum_eq_one
#print axioms Convexity.StdSimplex.coordinate_eq_one_of_unique
#print axioms Convexity.StdSimplex.coordinateHomeomorph_symm_map
#print axioms TopCat.legacyToSSetObjEquiv
#print axioms TopCat.legacyToSSetObjEquiv_symm_naturality
#print axioms TopCat.legacyToSSetObjEquiv_naturality_apply
#print axioms TopCat.legacyToSSetObjEquiv_δ_apply
#print axioms TopCat.legacyToSSetObjEquiv_σ_apply
#print axioms Poincare.Topology.stdSimplex_face_map_apply
#print axioms Poincare.Topology.stdSimplex_ordered_face_map_injective
#print axioms Poincare.Topology.stdSimplex_face_map_comp
#print axioms Poincare.Topology.exists_stdSimplex_face_intersection
#print axioms Poincare.Topology.stdSimplex_face_homotopies_agree_of_double_faces
#print axioms Poincare.Topology.stdSimplex_interval_face_homotopies_agree
#print axioms Poincare.Topology.singularSimplex_double_face
#print axioms Poincare.Topology.exists_stdSimplex_boundary_homotopy_extension
#print axioms Poincare.Topology.exists_coherent_singularSimplex_boundary_nullhomotopy
#print axioms Poincare.Topology.exists_coherent_singularSimplex_nullhomotopies
#print axioms Poincare.Topology.exists_singularSimplex_straightening
#print axioms Poincare.Topology.exists_normalized_coherent_singularSimplex_nullhomotopies
#print axioms Poincare.Topology.exists_normalized_singularSimplex_straightening
#print axioms Poincare.Topology.exists_singularSimplex_straightening_extension
#print axioms Poincare.Topology.exists_simplex_closedBall_pair_homeomorph
#print axioms Poincare.Topology.stdSimplex_face_convexHull
#print axioms Poincare.Topology.stdSimplex_intrinsicFrontier
#print axioms Poincare.Topology.exists_stdSimplex_closedBall_pair_homeomorph
#print axioms Poincare.Topology.exists_stdSimplex_cube_pair_homeomorph
#print axioms Poincare.Topology.exists_stdSimplex_boundary_face_quotient
#print axioms Poincare.Topology.existsUnique_stdSimplex_boundary_face_homotopy
#print axioms Poincare.Topology.exists_stdSimplex_nullhomotopy_with_prescribed_boundary
#print axioms Poincare.Topology.exists_simplexCharacteristicMap
#print axioms Poincare.Topology.simplex_intrinsicFrontier
#print axioms Poincare.Topology.simplex_intrinsicInterior_disjoint_face
#print axioms Poincare.Topology.stdSimplex_face_map_range
#print axioms Poincare.Topology.singularSimplex_constant_faces_iff_boundary
#print axioms Poincare.Topology.exists_genLoop_of_singularSimplex_constant_faces
#print axioms Poincare.Topology.exists_genLoop_quotient_map
#print axioms Poincare.Topology.stdSimplex_central_face_homotopicRel_transAt
#print axioms Poincare.Topology.stdSimplex_adjacent_faces_eq_of_zero
#print axioms Poincare.Topology.stdSimplex_adjacent_faces_homotopicRel
#print axioms Poincare.Topology.singular_const_apply
#print axioms Poincare.Topology.singular_relStruct_homotopicRel
#print axioms Poincare.Topology.exists_stdSimplex_horn_retraction
#print axioms Poincare.Topology.exists_stdSimplex_horn_extension
#print axioms Poincare.Topology.stdSimplex_face_zero
#print axioms Poincare.Topology.stdSimplex_face_succAbove
#print axioms Poincare.Topology.stdSimplex_face_range_iff
#print axioms Poincare.Topology.exists_stdSimplex_compatible_face_extension
#print axioms Poincare.Topology.pointedSimplex_additive_mulStruct
#print axioms Poincare.Topology.exists_pointedSimplex_of_constant_faces
#print axioms Poincare.Topology.pointedSimplex_horn_compatible
#print axioms Poincare.Topology.exists_kan_pointedSimplex_horn_filler
#print axioms Poincare.Topology.exists_kan_mulStruct
#print axioms Poincare.Topology.simplicial_values_eq_of_homology_eq
#print axioms Poincare.Topology.singularPointedSimplexClass_eq_of_homology_eq
#print axioms Poincare.Topology.stdSimplexCubeMap
#print axioms Poincare.Topology.stdSimplexCubeMap_spec
#print axioms Poincare.Topology.singularPointedSimplexGenLoop
#print axioms Poincare.Topology.singularPointedSimplexGenLoop_val
#print axioms Poincare.Topology.singularPointedSimplexClass
#print axioms Poincare.Topology.singularPointedSimplexClass_const
#print axioms Poincare.Topology.singularPointedSimplexClass_eq_of_relStruct
#print axioms Poincare.Topology.singularPointedSimplexClass_mul
#print axioms Poincare.Topology.singularPointedSimplexClass_surjective
#print axioms Poincare.Topology.stdSimplex_face_map_injective
#print axioms Poincare.Topology.stdSimplex_two_face_comp
#print axioms Poincare.Topology.exists_stdSimplex_two_face_preimage
#print axioms Poincare.Topology.singular_horn_faces_agree
#print axioms Poincare.Topology.singular_kanComplex
#print axioms Poincare.Topology.exists_singular_pointedSimplex_of_genLoop
#print axioms Poincare.Topology.singular_pointedSimplex_boundary
#print axioms Poincare.Topology.exists_singular_pointedSimplex_genLoop
#print axioms Poincare.Topology.singular_relStruct_genLoop_homotopic
#print axioms Poincare.Topology.singular_mulStruct_genLoop_mul
#print axioms Poincare4D.GeneralPunctureHomotopy.integerCoefficients_defeq
#print axioms Poincare4D.GeneralPunctureHomotopy.singularHomology_defeq
#print axioms Poincare4D.GeneralPunctureHomotopy.homotopyGroup_subsingleton_of_simplyConnected_acyclic
#print axioms Poincare4D.GeneralPunctureHomotopy.homotopyGroup_subsingleton_compl_singleton_of_homotopyEquiv_sphere4
#print axioms Poincare4D.GeneralPunctureHomotopy.sphereMap_nullhomotopic_compl_singleton_of_homotopyEquiv_sphere4
