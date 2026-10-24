import ThirdCoreCrossing

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian

/-- Full incidence, including both original source parameters, before passing to the tower. -/
theorem original_block_track_incidence {n : ℕ} (sign : Fin n → Bool) (m : ℕ) (k : Fin n)
    (t : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius m)) (u : Circle × Circle) :
    FiniteKinkRetraction.homotopyFun sign
        (t, CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k (z, GlobalPlumbingCore.normalZero)) =
      FiniteKinkRetraction.homotopyFun sign
        (crossTime, FiniteKinkPlumbing.localInclusion sign k (boundaryPatch (sign k) u)) ↔
      (t : ℝ) = 1 / 8 ∧ z = crossingSource m (sign k) ∧ u = crossingAngles (sign k) := by
  let x := CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k (z, GlobalPlumbingCore.normalZero)
  let y := FiniteKinkPlumbing.localInclusion sign k (boundaryPatch (sign k) u)
  have hx : x ∈ FiniteKinkBoundary.boundarySet sign :=
    CoreFramedTubeBridge.explicitAttachMap_mem_boundary sign (fun _ => m) k _
  have hy : y ∈ FiniteKinkBoundary.boundarySet sign :=
    (FiniteKinkBoundary.localInclusion_mem_iff sign k _).mpr (boundaryPatch_mem_boundary _ _)
  have hxo : ∀ a, x ≠ FiniteKinkPlumbing.outerMark sign a := explicitAttach_ne_outerMark sign m k _
  have hyo : ∀ a, y ≠ FiniteKinkPlumbing.outerMark sign a := by
    intro a h
    exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals sign) ⟨a,h.symm⟩ ⟨_,rfl⟩
  constructor
  · intro he
    have ht : (t : ℝ) < 1 := by
      by_contra hn
      have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt hn))
      have hc := (track_props sign y hy hyo crossTime).1 (by norm_num [crossTime])
      exact hc (he ▸ (ht1 ▸ FiniteKinkRetraction.homotopyFun_one_mem_core sign x))
    obtain ⟨htt,hxy⟩ := track_injective sign x y hx hy hxo hyo t crossTime ht
      (by norm_num [crossTime]) he
    have hu : u = crossingAngles (sign k) := by
      change CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
        (z, GlobalPlumbingCore.normalZero) = _ at hxy
      rw [explicitAttach_core_eq_block] at hxy
      have hblock : CassonDesignRealization.ArbitraryFinite.block sign k
          (BoundaryPeriodicFamily.coreCircle (sign k) (FiniteOuterCoordinates.circleCoordinate m z)) =
        CassonDesignRealization.ArbitraryFinite.block sign k
          (GlobalSelfPlumbing.localInclusion (sign k) (boundaryPatch (sign k) u)) := hxy
      exact original_coreCircle_crossing (sign k) _ u
        (CassonDesignRealization.ArbitraryFinite.injective_block sign k hblock)
    refine ⟨congrArg Subtype.val htt, ?_, hu⟩
    have hz : CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
        (z, GlobalPlumbingCore.normalZero) =
      CoreFramedTubeBridge.explicitAttachMap sign (fun _ => m) k
        (crossingSource m (sign k), GlobalPlumbingCore.normalZero) := by
      rw [original_attach_at_crossing]
      simpa only [x, y, hu] using hxy
    exact congrArg Prod.fst ((CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap
      sign (fun _ => m) k).injective hz)
  · rintro ⟨ht, rfl, rfl⟩
    have htt : t = crossTime := Subtype.ext ht
    rw [htt, original_attach_at_crossing]

theorem thirdCoreTrackTarget_holds : thirdCoreTrackTarget := by
  intro T w
  refine ⟨crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2), ?_⟩
  intro t z u
  rw [← original_inner_torus_as_track T (T.children 1 w).1 (T.children 1 w).2 u]
  change blockIn T 1 (T.children 1 w).1 _ = blockIn T 1 (T.children 1 w).1 _ ↔ _
  rw [(DistinguishedTorus.isEmbedding_blockIn T 1 (T.children 1 w).1).injective.eq_iff]
  exact original_block_track_incidence _ _ _ t z u

/-- A literal hit, with every original source parameter supplied explicitly. -/
theorem thirdCoreTrack_at_crossing (T : LevelTree) (w : Vertex T 2) :
    thirdCoreTrack T w crossTime
      (crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) =
    TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2
      (crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)) := by
  unfold thirdCoreTrack
  rw [original_attach_at_crossing]
  exact original_inner_torus_as_track T _ _ _

/-- The exact frozen raw consumer; no original torus-hit premise is supplied. -/
theorem thirdCoreTrack_exact_consumer :
  ∀ (T : LevelTree) (w : Vertex T 2),
    ∃ z₀ : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)),
      ∀ (t : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)))
        (u : Circle × Circle),
        thirdCoreTrack T w t z =
          TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 u ↔
        (t : ℝ) = 1 / 8 ∧ z = z₀ ∧
          u = crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) :=
  thirdCoreTrackTarget_holds

end Poincare4D.ActualThirdCoreTrack
#print axioms Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget_holds
#print axioms Poincare4D.ActualThirdCoreTrack.thirdCoreTrack_exact_consumer
