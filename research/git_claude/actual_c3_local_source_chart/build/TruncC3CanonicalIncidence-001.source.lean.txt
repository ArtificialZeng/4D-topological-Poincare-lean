import TruncC3CanonicalTarget

/-! # Same-map interface (integration `e38a03ae7`): proof

`truncC3Map_single_torus_incidence` is `OriginalSingleTorusIncidence` for the LITERAL `truncC3Map T w` (`t₁ = 1/4`),
at the original crossing source and phases. This is the incidence that the body of `truncatedExtendedC3IncidenceTarget_holds`
(`5f3988c1a`) proves but hides behind its existential.

No geometry is reproved. The ingredients are the same suppliers as in that body:
- root's track incidence `thirdCoreTrackTarget_holds` (`724f370fc`);
- the marked chart unit `incoming_marked_chart_unit`;
- the interior torus `innerChart_holds` and `chart_not_boundary`;
- `child_ne_parent`.
The existential crossing source is identified with the literal `crossingSource` by root's `thirdCoreTrack_at_crossing`.
The old module, its target and its olean are unchanged.

`truncatedExtendedC3IncidenceTarget_of_canonical` re-derives the old existential target from this lemma, with the
canonical witnesses. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualTruncatedThirdCoreIncidence
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily ieMarkedChart fVal)

/-- **The same-map incidence**: the literal `truncC3Map`, the original crossing source and the original phases. -/
theorem truncC3Map_single_torus_incidence (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) :
    letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
    ActualPhaseLiftCompression.OriginalSingleTorusIncidence
      (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
      (ActualThirdCoreTrack.crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1
      (betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2))
      (truncC3Map T w)
      (Sum.inr ⟨(⟨1 / 8, by norm_num, by norm_num⟩,
        ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)),
        t₁_gt.le⟩) := by
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨z₀, hiff⟩ := ActualThirdCoreTrack.thirdCoreTrackTarget_holds T w
  -- the existential source of root's track incidence IS the literal crossing source
  have hcross : ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w)
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) = z₀ :=
    ((hiff _ _ _).mp (ActualThirdCoreTrack.thirdCoreTrack_at_crossing T w)).2.1
  subst hcross
  let s := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  have hval : ∀ {a b : ieSet T (T.children 1 w).1}, fVal T _ a = fVal T _ b → a = b := fun h =>
    Subtype.ext (Subtype.ext h)
  -- the marked unit torus is the interior torus, never a depth-two point
  have hunit : ∀ (Z1 Z2 : Circle), fVal T _ (c.toPartialEquiv ((Z1 : ℂ), (Z2 : ℂ))) =
      TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 (Z1, Z2) := fun Z1 Z2 =>
    ActualIncomingNativeCutNextSpec.incoming_marked_chart_unit T hT (T.children 1 w).1 (T.children 1 w).2 Z1 Z2
  have hdisk : ∀ (Z : Circle × Circle) (x : FiniteKinkCore.SourceDisk (T.kinkCount 2 w)),
      blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w) x) ≠
        TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 Z := by
    intro Z x
    rw [← (TorusNeighborhood.innerChart_holds T hT (T.children 1 w).1 (T.children 1 w).2).2.2.2.2.1 Z,
      TorusNeighborhood.innerOpenPoint_eq]
    exact ThreeStageSmoothAtlas.child_ne_parent T w rfl _ _
      (TorusNeighborhood.chart_not_boundary T _ _ _)
  refine ⟨?_, ?_⟩
  · apply hval
    rw [truncC3Map_inr, neg_betaPt, hunit]
    exact (hiff ⟨1 / 8, by norm_num, by norm_num⟩ _ _).mpr ⟨rfl, rfl, rfl⟩
  · intro z h1 h2 y hy
    let Z1 := unitPt z.1 h1
    let Z2 := unitPt z.2 h2
    have hz : z = ((Z1 : ℂ), (Z2 : ℂ)) := rfl
    have hfv := congrArg (fVal T (T.children 1 w).1) hy
    rw [hz, hunit] at hfv
    rcases y with x | p
    · exact ((hdisk (Z1, Z2) x) hfv.symm).elim
    · rw [truncC3Map_inr] at hfv
      obtain ⟨ht, hz₀, hZ⟩ := (hiff p.1.1 p.1.2 (Z1, Z2)).mp hfv.symm
      refine ⟨?_, ?_⟩
      · rw [hz, neg_betaPt]
        exact Prod.ext (congrArg (fun q : Circle × Circle => ((q.1 : Circle) : ℂ)) hZ)
          (congrArg (fun q : Circle × Circle => ((q.2 : Circle) : ℂ)) hZ)
      · congr 1
        exact Subtype.ext (Prod.ext (Subtype.ext ht) hz₀)

/-- **The frozen same-map target holds.** -/
theorem truncC3MapSingleTorusIncidenceTarget_holds : truncC3MapSingleTorusIncidenceTarget :=
  truncC3Map_single_torus_incidence

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem truncC3MapSingleTorusIncidence_exact : truncC3MapSingleTorusIncidenceTarget :=
  truncC3MapSingleTorusIncidenceExactRaw truncC3MapSingleTorusIncidenceTarget_holds

/-- Cross-check: the old existential target, re-derived with the CANONICAL witnesses `t₁`, `crossingSource`,
`crossingAngles.1`, `betaPt` and `truncC3Map` from the same-map lemma. -/
theorem truncatedExtendedC3IncidenceTarget_of_canonical : truncatedExtendedC3IncidenceTarget := by
  intro T hT w
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  exact ⟨t₁, t₁_gt, t₁_lt,
    ActualThirdCoreTrack.crossingSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
    (ActualThirdCoreTrack.crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1,
    betaPt (T.sign 1 (T.children 1 w).1 (T.children 1 w).2), truncC3Map T w, compactSpace_source T w,
    continuous_truncC3Map T w, truncC3Map_inl T w, truncC3Map_inr T w, track_zero_seam T w,
    Prod.ext rfl (neg_betaPt _), truncC3Map_single_torus_incidence T hT w⟩

end Poincare4D.ActualTruncatedThirdCoreIncidence

#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence
#print axioms Poincare4D.ActualTruncatedThirdCoreIncidence.truncatedExtendedC3IncidenceTarget_of_canonical
