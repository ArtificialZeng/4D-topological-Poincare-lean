import Poincare4DModern.Core.OAI_P1C_SelectedCrossingFills4D

/-! Decision 15: the retained transverse capped torus geometry is
a contract on the selected model, not a universal production theorem
over arbitrary three-level towers and open subsets of C². -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- Input to same-level separation on the selected three-level OAI
tower family. The generic discs are selected together with the
transverse torus factory. For every finite number of requested
root representatives the factory gives actual disjoint transverse
torus bodies and relative nullhomotopies of their two generators.
In particular the bodies meet the *capped* support at exactly their
specified regular points; the generator fills miss the OLD and
NEW supports and all other transverse bodies.

No disjointness of the generator fillings themselves is assumed. -/
structure P1CPreparedRootTorusGeometry
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    (G : TowerFamily I V) where
  ambientOpen : IsOpen V
  threeLevels : ∀ i, (G i).tower.HasLevels
    [.uncapped, .uncapped, .partiallyCapped]
  d : G.Terminal → ambientSelfMap
  disks : G.TerminalDisks d
  rootTori : ∀ {J : Type} [Finite J], ∀ i : J → I,
    ∃ D : J → twoTorus → complexTwoSpace,
      TorusFillings V (G.cappedSupport d) D ∧
      ∀ j, torusCenter (D j) ∈ (G (i j)).collar.interiorSupport

/-- The Decision-15 selected, rather than universally-generated,
second-layer statement. Its output is exactly the original CLAIM
output, with no weakening of cap, germ or disjointness conditions. -/
def P1CPreparedSecondLayerSeparated : Prop :=
  ∀ {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} (P : P1CPreparedRootTorusGeometry G),
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped])

theorem P1CPreparedRootTorusGeometry.exists_separated_secondLayer
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} (P : P1CPreparedRootTorusGeometry G) :
    ∃ z : G.Terminal → Tower,
      G.CompatibleExtensions z ∧
      (∀ j, (z j).HasLevels [.partiallyCapped]) := by
  apply exists_separated_lastLevel_of_rootSupports_P1C P.disks P.ambientOpen
  intro J _ i
  obtain ⟨D,hD,hcenter⟩ := P.rootTori i
  obtain ⟨K,hpw,hK⟩ := hD.exists_disjoint_meridianSupports
  exact ⟨fun j => torusCenter (D j), K, hcenter, hK, hpw⟩

theorem p1c_preparedSecondLayerSeparated : P1CPreparedSecondLayerSeparated :=
  fun P => P.exists_separated_secondLayer

/-- The selected result can be consumed immediately by the assembly:
no assumptions about nullhomotopies of the final outlets. -/
theorem P1CPreparedRootTorusGeometry.exists_cappingPattern
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {G : TowerFamily I V} (P : P1CPreparedRootTorusGeometry G) :
    ∃ R : TowerFamily I V, R.PairwiseDisjoint ∧
      (∀ i, (R i).tower.HasLevels Tower.cappingPattern) ∧
      (∀ i, (R i).collar = (G i).collar) ∧
      G.support ⊆ R.support := by
  obtain ⟨z,b,hz⟩ := P.exists_separated_secondLayer
  refine ⟨b.extend,b.fits,fun i => b.grade i (P.threeLevels i) hz,
    fun _ => rfl, ?_⟩
  rw [b.wall_eq]
  exact subset_union_left

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1c_preparedSecondLayerSeparated
#print axioms Poincare4DModern.Core.P1CPreparedRootTorusGeometry.exists_cappingPattern
