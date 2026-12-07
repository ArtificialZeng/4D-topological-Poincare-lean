import OAI.DifferentialTopology.Handles.DiskFillingCriterion

/-! The ambient corner-domain construction uses an open-ended collar.
A compact collar cannot satisfy its corner-torus hypothesis. -/
noncomputable section
open Set Function Topology
open OAI.DifferentialTopology.Handles
namespace OAIBridge

theorem ambientTowerDomain_not_compact_collar {I : Type} [Finite I]
    {V : Set complexTwoSpace} {a : I → Collar V}
    (p : AmbientTowerDomain a) (i : I) : ¬ IsCompact (a i).support := by
  intro hc
  let G : TowerFamily I V := fun i => (a i).terminalTower
  have m i : (G i).tower.HasLevels [] := by simp [G, Collar.terminalTower]
  have w i : (G i).support = (a i).support := by
    rw [CollaredTower.support_eq]; simp [G, Collar.terminalTower]
  have b : G.PairwiseDisjoint := fun i j n => by
    dsimp only
    rw [w, w]
    exact p.disjoint n
  have he : G.support = collarUnion a := by simp only [TowerFamily.support, collarUnion, w]
  have ho : IsOpen (V \ collarUnion a) := by
    rw [← he]
    exact G.proper p.openDomain
  have hl : LiftsMeridians (V \ collarUnion a) V := by
    rw [← he]
    exact b.loose p.openDomain (G.proper p.openDomain) G.support_subset_ambient m
  have hr : ∀ j, (a j).interiorSupport ⊆ regularLocus (collarUnion a) := by
    intro j
    rw [← he]
    exact b.propagates.collar_subset_regularLocus j
  obtain ⟨D, hD, h⟩ := p.admitsCornerTori (collarUnion a) Subset.rfl
    ⟨∅, empty_subset _, isCompact_empty, by simp⟩ ho hl hr hc (a i).subset (fun _ : Unit => i)
  exact Set.disjoint_left.mp (h ()).2 (mem_image_of_mem _ zero_mem_square) (h ()).1.1

end OAIBridge

#print axioms OAIBridge.ambientTowerDomain_not_compact_collar
