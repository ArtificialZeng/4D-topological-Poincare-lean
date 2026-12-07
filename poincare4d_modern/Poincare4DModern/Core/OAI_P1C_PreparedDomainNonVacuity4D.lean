import Poincare4DModern.Core.OAI_P1C_PreparedRootTori4D
import Poincare4DModern.Core.OAI_P1C_CornerModelCollar4D

/-! Construction of the selected geometry from an actual OAI corner-torus
domain, retaining its meridian-lifting data through the first three levels.
This is a model witness construction, not a claim that arbitrary V3 handoff
data furnish such a domain. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Function Filter Topology
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles

/-- A three-level tower already lying in an ambient corner-torus domain
with the exterior condition has the selected generic second-layer disks
and root-transverse torus factory required by the separation theorem. -/
theorem exists_preparedRootTorusGeometry_of_exterior_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {a : I → Collar V} (p : AmbientTowerDomain a)
    {G : TowerFamily I V} (u : G.HasCollars a)
    (g : G.ExteriorCondition ∅)
    (lev : ∀ i, (G i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]) :
    Nonempty (P1CPreparedRootTorusGeometry G) := by
  obtain ⟨_, b, _⟩ := g.exists_diskFamily_disjoint p.openDomain
  obtain ⟨d, b, lifts⟩ := u.exists_terminalDisks_with_meridian_lifts p b
    (by simpa using g.liftsTransport)
  refine ⟨⟨p.openDomain, lev, d, b, ?_⟩⟩
  intro J _ i
  obtain ⟨K, hKsub, hKcompact, hKcover⟩ := u.covered_by_collar_and_compact
  obtain ⟨D, hD, hc⟩ := p.admitsCornerTori (G.cappedSupport d)
    (u.collarUnion_subset.trans subset_union_left)
    ⟨_, union_subset hKsub b.sub, hKcompact.union b.compact_support,
      union_assoc .. ▸ union_subset_union hKcover Subset.rfl⟩
    (b.proper p.openDomain) lifts
    (fun i => u i ▸ b.propagates.collar_subset_regularLocus i)
    isCompact_empty (empty_subset _) i
  exact ⟨D, hD, fun j => (u (i j)).symm ▸ (hc j).1⟩

/-- Unlike the existence theorem for an arbitrary tower family, retain the
exterior condition after the first three levels in the corner-torus domain,
and then construct the selected disk/tori data from it. No assertion is
made that the chosen tower has positive-genus branches. -/
theorem exists_preparedRootTorusGeometry_of_ambientTowerDomain_P1C
    {I : Type} [Finite I] {V : Set complexTwoSpace}
    {a : I → Collar V} (p : AmbientTowerDomain a) :
    ∃ G : TowerFamily I V, G.HasCollars a ∧
      Nonempty (P1CPreparedRootTorusGeometry G) := by
  let G : TowerFamily I V := fun i => (a i).terminalTower
  have m i : (G i).tower.HasLevels [] := by simp [G, Collar.terminalTower]
  have w i : (G i).support = (a i).support := by
    rw [CollaredTower.support_eq]
    simp [G, Collar.terminalTower]
  have b : G.PairwiseDisjoint := fun i j n => by
    dsimp only
    rw [w, w]
    exact p.disjoint n
  have s : G.ExteriorCondition ∅ :=
    ⟨b, by simpa using p.openDomain, disjoint_empty _,
      fun _ y _ => ⟨_, p.openDomain, y.trans G.support_subset_ambient, Subset.rfl,
        p.inessential⟩, by
        simpa using b.loose p.openDomain (G.proper p.openDomain) G.support_subset_ambient m⟩
  obtain ⟨R, k, v, f⟩ := TowerFamily.extend_tower_levels _
    (fun _ => rfl) p s m [.uncapped, .uncapped, .partiallyCapped]
  have lev : ∀ i, (R i).tower.HasLevels [.uncapped, .uncapped, .partiallyCapped] := by
    simpa using f
  exact ⟨R, k, exists_preparedRootTorusGeometry_of_exterior_P1C p k v lev⟩

/-- Concrete Decision-8 non-vacuity: the actual singleton corner domain,
with two distinct transverse root tori in the factory. This proves the
prepared geometric contract has an inhabitant with a genuine root collar
and nonempty (indeed two-element) family of transverse tori. It does not
assert that the existentially selected three-level tower has a nonempty
terminal index. -/
theorem p1c_preparedRootTorusGeometry_nonvacuous :
    ∃ G : TowerFamily Unit p1cCornerRegion,
      G.HasCollars p1cCornerCollarFamily ∧
      ∃ P : P1CPreparedRootTorusGeometry G,
      ∃ D : Fin 2 → twoTorus → complexTwoSpace,
        TorusFillings p1cCornerRegion (G.cappedSupport P.d) D ∧
        (∀ j, torusCenter (D j) ∈ (G ()).collar.interiorSupport) ∧
        torusCenter (D 0) ≠ torusCenter (D 1) := by
  obtain ⟨G, hG, ⟨P⟩⟩ :=
    exists_preparedRootTorusGeometry_of_ambientTowerDomain_P1C
      p1cCornerCollar_ambientTowerDomain
  obtain ⟨D, hD, hc⟩ := P.rootTori (fun _ : Fin 2 => ())
  refine ⟨G, hG, P, D, hD, hc, ?_⟩
  have hcim (j : Fin 2) : torusCenter (D j) ∈ torusImage (D j) :=
    mem_image_of_mem _ zero_mem_square
  intro e
  exact disjoint_left.mp (hD.disjoint (show (0 : Fin 2) ≠ 1 by decide))
    (hcim 0) (e.symm ▸ hcim 1)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_preparedRootTorusGeometry_of_exterior_P1C
#print axioms Poincare4DModern.Core.exists_preparedRootTorusGeometry_of_ambientTowerDomain_P1C

#print axioms Poincare4DModern.Core.p1c_preparedRootTorusGeometry_nonvacuous
