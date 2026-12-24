import Submission.P4D.Port436
import Submission.P4D.PoincareLib.Topology.Homotopy.Hurewicz.HurewiczInjectivity
import Submission.P4D.Poincare4D.PunctureLowHomotopy

noncomputable section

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
  | _ n ih =>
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
