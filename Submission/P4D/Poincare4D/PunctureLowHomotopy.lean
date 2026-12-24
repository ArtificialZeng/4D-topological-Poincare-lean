import Submission.P4D.Port436
import Submission.P4D.Poincare4D.BasicTopology
import Submission.P4D.DifferentialGeometry.Topology.Homology.HurewiczTwo
import Submission.P4D.DifferentialGeometry.Topology.Homology.HurewiczThree

noncomputable section

/-!
# Low homotopy groups of a punctured homotopy four-sphere

The hypotheses on `M` below are precisely those of the benchmark.  The
reference library's proved Hurewicz theorems in degrees two and three imply
that every puncture has trivial second and third homotopy groups.  Maps of
the two- and three-sphere into a puncture are consequently null-homotopic.

These are low-degree results.  This file does not assert that a puncture is
contractible, or that it has CW homotopy type; neither assertion is supplied
as a hypothesis.
-/

noncomputable section

open scoped ContinuousMap
open Metric Set
open DifferentialGeometry.Topology

namespace Poincare4D

universe u

/-- The proved degree-two and degree-three Hurewicz maps suffice for these
two homotopy groups of a simply connected acyclic space. -/
theorem homotopyTwoThree_subsingleton_of_simplyConnected_acyclic
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (hX : SingularPair.acyclic SingularPair.integerCoefficients.{u} (TopCat.of X))
    (x : X) :
    Subsingleton (HomotopyGroup (Fin 2) X x) ∧
      Subsingleton (HomotopyGroup (Fin 3) X x) := by
  let : Subsingleton (integralSingularHomology 2 X) :=
    ModuleCat.subsingleton_of_isZero (hX.1 2 (by decide))
  let : Subsingleton (HomotopyGroup (Fin 2) X x) :=
    (injective_sphereHurewicz_triangleSphereFundamentalClass x).subsingleton
  let : Subsingleton (integralSingularHomology 3 X) :=
    ModuleCat.subsingleton_of_isZero (hX.1 3 (by decide))
  exact ⟨inferInstance,
    (bijective_sphereHurewicz_tetrahedronSphereFundamentalClass x).1.subsingleton⟩

/-- A free sphere map is null-homotopic when the corresponding based
homotopy group is trivial.  The basepoint may be chosen independently of
the map because the target is simply connected. -/
theorem sphereMap_nullhomotopic_of_homotopyGroup_subsingleton
    {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (n : ℕ) (x : X) [Subsingleton (HomotopyGroup (Fin (n + 1)) X x)]
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X)) :
    f.Nullhomotopic := by
  obtain ⟨a, ha⟩ := homotopyGroupToFreeSphere_surjective n x (ZerothHomotopy.mk f)
  apply (zerothHomotopy_mk_eq_const_iff_nullhomotopic n x f).mp
  rw [← ha, Subsingleton.elim a 1, homotopyGroupToFreeSphere_one]

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euclidean4 M]

/-- Under the exact benchmark hypotheses, every puncture has trivial
second and third homotopy groups, at every basepoint. -/
theorem homotopyTwoThree_subsingleton_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M) (q : ({p}ᶜ : Set M)) :
    Subsingleton (HomotopyGroup (Fin 2) ({p}ᶜ : Set M) q) ∧
      Subsingleton (HomotopyGroup (Fin 3) ({p}ᶜ : Set M) q) := by
  let := simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  exact homotopyTwoThree_subsingleton_of_simplyConnected_acyclic
    (acyclic_compl_singleton_of_homotopyEquiv_sphere4 h p) q

/-- Every map of the standard two-sphere into any puncture is
null-homotopic; no smooth structure is assumed. -/
theorem sphereTwoMap_nullhomotopic_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ({p}ᶜ : Set M))) :
    f.Nullhomotopic := by
  let := simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let q : ({p}ᶜ : Set M) := Classical.choice inferInstance
  let := (homotopyTwoThree_subsingleton_compl_singleton_of_homotopyEquiv_sphere4 h p q).1
  exact sphereMap_nullhomotopic_of_homotopyGroup_subsingleton 1 q f

/-- Every map of the standard three-sphere into any puncture is
null-homotopic.  This conclusion alone is not contractibility. -/
theorem sphereThreeMap_nullhomotopic_compl_singleton_of_homotopyEquiv_sphere4
    (h : M ≃ₕ Sphere4) (p : M)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ({p}ᶜ : Set M))) :
    f.Nullhomotopic := by
  let := simplyConnectedSpace_compl_singleton_of_homotopyEquiv_sphere4 h p
  let q : ({p}ᶜ : Set M) := Classical.choice inferInstance
  let := (homotopyTwoThree_subsingleton_compl_singleton_of_homotopyEquiv_sphere4 h p q).2
  exact sphereMap_nullhomotopic_of_homotopyGroup_subsingleton 2 q f

end Poincare4D
