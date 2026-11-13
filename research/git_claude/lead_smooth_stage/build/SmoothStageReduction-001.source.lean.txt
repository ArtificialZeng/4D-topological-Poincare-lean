import SmoothStageTargets

/-!
# LEAD-CL-SMOOTH-STAGE: the reduction `smoothStage_of_seams` (proved)

`smoothStage_of_seams : smoothStageOfSeamsTarget`: an off-seam structure `B : StageBase T m` together with a
rounded patch at every seam gives the frozen revision-3 `SmoothStage T m`.

The atlas is the union of the canonical block charts, the charts of `B` and the charts of every rounded seam.
Compatibility of two charts from different sources is obtained by locality through a chart of `B`
(`compat_of_local`): a point of the overlap of two different rounded seams, or of a rounded seam and a canonical
chart, lies on no closed seam, hence in a chart of `B`.

`smoothStage_of_targets`: the two open targets `stageBaseTarget` and `singleSeamRoundingTarget` imply
`smoothStageTarget`.  This is CONDITIONAL; neither hypothesis is proved.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Ambient normalRadius)
open PlacementContractR3 (Stage blockIn physicalBoundary blockBoundary SmoothStage)
open ThreeStageSmoothAtlas (blockSrc blockMap)

variable {T : LevelTree} {m : ℕ}

theorem closedSeam_subset_blockBoundary (s : SeamIndex T m) : closedSeam T m s ⊆ blockBoundary T m := by
  rintro _ ⟨a, rfl⟩
  exact mem_iUnion.mpr ⟨⟨s.d + 1, by have := s.hd; omega⟩, mem_iUnion.mpr ⟨s.w, _,
    correctedMark_mem_boundary _ a, rfl⟩⟩

/-- No block-interior point lies on a closed seam. -/
theorem interiorRegion_not_seamLocus {x : Stage T m} (hx : x ∈ interiorRegion T m) : x ∉ seamLocus T m := by
  intro hs
  obtain ⟨s, hs⟩ := mem_iUnion.mp hs
  obtain ⟨d, hx⟩ := mem_iUnion.mp hx
  obtain ⟨v, hx⟩ := mem_iUnion.mp hx
  exact interiorImage_not_blockBoundary T m d.val (by omega) v hx (closedSeam_subset_blockBoundary s hs)

/-- The index of a canonical chart. -/
abbrev CanonIndex (T : LevelTree) (m : ℕ) : Type :=
  Σ d : Fin (m + 1), Σ v : Vertex T d.val, Option (FiniteKinkPorts.Label (T.kinkCount d.val v))

/-- The index of the assembled atlas. -/
abbrev AtlasIndex (B : StageBase T m) (R : ∀ s : SeamIndex T m, RoundedSeam B s) : Type :=
  CanonIndex T m ⊕ (B.ι ⊕ Σ s : SeamIndex T m, (R s).ι)

/-- The assembled chart family. -/
def atlasChart (B : StageBase T m) (R : ∀ s : SeamIndex T m, RoundedSeam B s) :
    AtlasIndex B R → OpenPartialHomeomorph (Stage T m) H4
  | Sum.inl c => canonChart T m c.1.val (by have := c.1.isLt; omega) c.2.1 c.2.2
  | Sum.inr (Sum.inl j) => B.chart j
  | Sum.inr (Sum.inr k) => (R k.1).chart k.2

variable (B : StageBase T m) (R : ∀ s : SeamIndex T m, RoundedSeam B s)

theorem seam_canon_compat (s : SeamIndex T m) (i : (R s).ι) (c : CanonIndex T m) :
    Compat ((R s).chart i) (canonChart T m c.1.val (by have := c.1.isLt; omega) c.2.1 c.2.2) := by
  refine compat_of_local fun x hx => ?_
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
  have hz : ((R s).chart i).symm x ∈ interiorRegion T m :=
    mem_iUnion.mpr ⟨c.1, mem_iUnion.mpr ⟨c.2.1, canonChart_source_subset T m _ _ _ _ hx.2⟩⟩
  obtain ⟨j, hj⟩ := B.cover _ (interiorRegion_not_seamLocus hz)
  exact ⟨B.chart j, hj, (R s).base i j, B.canon j _ _ _ _⟩

theorem seam_seam_compat (s s' : SeamIndex T m) (i : (R s).ι) (i' : (R s').ι) :
    Compat ((R s).chart i) ((R s').chart i') := by
  by_cases h : s = s'
  · subst h
    exact (R s).compat i i'
  · refine compat_of_local fun x hx => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    have h1 : ((R s).chart i).symm x ∈ ((R s).chart i).source := ((R s).chart i).map_target hx.1
    have hz : ((R s).chart i).symm x ∉ seamLocus T m := by
      intro hs
      obtain ⟨t, ht⟩ := mem_iUnion.mp hs
      by_cases hts : t = s
      · subst hts
        exact disjoint_left.mp ((R s').off_others i' t h) hx.2 ht
      · exact disjoint_left.mp ((R s).off_others i t hts) h1 ht
    obtain ⟨j, hj⟩ := B.cover _ hz
    exact ⟨B.chart j, hj, (R s).base i j, ((R s').base i' j).symm⟩

theorem atlas_compat (a b : AtlasIndex B R) : Compat (atlasChart B R a) (atlasChart B R b) := by
  rcases a with c | j | k <;> rcases b with c' | j' | k'
  · exact canon_compat T m _ _ _ _ _ _ _ _
  · exact (B.canon j' _ _ _ _).symm
  · exact (seam_canon_compat B R k'.1 k'.2 c).symm
  · exact B.canon j _ _ _ _
  · exact B.compat j j'
  · exact ((R k'.1).base k'.2 j).symm
  · exact seam_canon_compat B R k.1 k.2 c'
  · exact (R k.1).base k.2 j'
  · exact seam_seam_compat B R k.1 k'.1 k.2 k'.2

theorem atlas_cover (x : Stage T m) : ∃ a, x ∈ (atlasChart B R a).source := by
  by_cases hx : x ∈ seamLocus T m
  · obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((R s).cover hs)
    exact ⟨Sum.inr (Sum.inr ⟨s, i⟩), hi⟩
  · obtain ⟨j, hj⟩ := B.cover x hx
    exact ⟨Sum.inr (Sum.inl j), hj⟩

theorem atlas_reads (a : AtlasIndex B R) (x : Stage T m) (hx : x ∈ (atlasChart B R a).source) :
    (x ∈ physicalBoundary T m ↔ ((atlasChart B R a) x).val 0 = 0) := by
  rcases a with c | j | k
  · exact canon_reads T m _ _ _ _ x hx
  · exact B.reads j x hx
  · exact (R k.1).reads k.2 x hx

/-- **The smooth Stage of a base and rounded seams.** -/
def smoothStageOf : SmoothStage T m where
  charts := chartedOf (atlasChart B R) (atlas_cover B R)
  manifold := isManifoldOf (atlasChart B R) (atlas_cover B R) (atlas_compat B R)
  boundary_eq := boundaryOf (atlasChart B R) (atlas_cover B R) (physicalBoundary T m) (atlas_reads B R)
  block_charts := fun d hd v i =>
    ⟨(canonPatch T m d hd v i).diffeoOf (atlasChart B R) (atlas_cover B R) (atlas_compat B R)
        (Sum.inl ⟨⟨d, by omega⟩, v, i⟩) rfl,
      (canonPatch T m d hd v i).diffeoOf_source (atlasChart B R) (atlas_cover B R) (atlas_compat B R)
        (Sum.inl ⟨⟨d, by omega⟩, v, i⟩) rfl,
      fun p hp => (canonPatch T m d hd v i).diffeoOf_apply (atlasChart B R) (atlas_cover B R)
        (atlas_compat B R) (Sum.inl ⟨⟨d, by omega⟩, v, i⟩) rfl p hp⟩

/-- **The reduction, at its exact frozen type.** -/
theorem smoothStage_of_seams : smoothStageOfSeamsTarget := by
  intro T m B hR
  exact ⟨smoothStageOf B fun s => (hR s).some⟩

/-- Every chart of the base and of every rounded seam is a chart of the constructed smooth Stage. -/
theorem smoothStageOf_atlas (a : AtlasIndex B R) :
    atlasChart B R a ∈ (smoothStageOf B R).charts.atlas :=
  mem_range_self a

/-- CONDITIONAL: the two open targets imply the existence of the smooth Stage for every tree and stage. -/
theorem smoothStage_of_targets (hB : stageBaseTarget) (hS : singleSeamRoundingTarget) : smoothStageTarget := by
  intro T m
  obtain ⟨B, hC⟩ := hB T m
  exact smoothStage_of_seams T m B fun s => hS T m B s (hC s).some

/-- Stage zero has no seam: a base alone gives the smooth Stage. -/
theorem smoothStage_zero_of_base (B : StageBase T 0) : Nonempty (SmoothStage T 0) :=
  smoothStage_of_seams T 0 B fun s => absurd s.hd (Nat.not_lt_zero _)

end Poincare4D.SmoothStageLead
