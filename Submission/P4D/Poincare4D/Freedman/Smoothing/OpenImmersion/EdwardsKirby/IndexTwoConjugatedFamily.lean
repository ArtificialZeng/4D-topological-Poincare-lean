import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexTwoModel

noncomputable section

/-! Original general Emb2 inputs produce the actual relative cylinder map.
Every range, uniform-height and central-image condition is an open
neighborhood actually obtained from the original inclusion2. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyMultiHandle
open Set Topology Function EdwardsKirbyPeriodization EdwardsKirbyRelativeHandle
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
local instance : CompactSpace (Metric.closedBall (0 : Spatial2) 2) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Spatial2) 2)

abbrev IndexTwoCylinder := Cylinder (TwoSideTorusBase 1)

private theorem cylinder_first_mem (q : IndexTwoCylinder) : (q.1 : ℝ) ∈ alphaInterval := by
  change -6 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 6
  constructor <;> linarith [q.1.property.1, q.1.property.2]

def indexTwoCylinderSource : C(IndexTwoCylinder, SidePair × AlphaTwoSource) :=
  ⟨fun q => (q.2.1, (⟨q.1, cylinder_first_mem q⟩, q.2.2 0)),
    (continuous_fst.comp continuous_snd).prodMk
      (((continuous_subtype_val.comp continuous_fst).subtype_mk cylinder_first_mem).prodMk
        ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)))⟩

def indexTwoCylinderCube : C(IndexTwoCylinder, Source2) :=
  ⟨fun q => (q.2.1, ⟨alphaTwo (indexTwoCylinderSource q).2, alphaTwo_mem_cube _⟩),
    (continuous_fst.comp continuous_snd).prodMk
      ((alphaTwo.continuous.comp (continuous_snd.comp indexTwoCylinderSource.continuous)).subtype_mk _)⟩

theorem injective_indexTwoCylinderCube : Injective indexTwoCylinderCube := by
  intro q r he
  have hb : q.2.1 = r.2.1 := congrArg (fun p : Source2 => p.1) he
  have ha := injective_alphaTwo (congrArg (fun p : Source2 => p.2.1) he)
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun p : AlphaTwoSource => (p.1 : ℝ)) ha)
  · apply Prod.ext hb
    funext i
    fin_cases i
    exact congrArg (fun p : AlphaTwoSource => p.2) ha

def indexTwoAlphaImageInverse : C(range sideAlphaTwo, SidePair × AlphaTwoSource) :=
  ⟨isOpenEmbedding_sideAlphaTwo.isEmbedding.toHomeomorph.symm,
    isOpenEmbedding_sideAlphaTwo.isEmbedding.toHomeomorph.symm.continuous⟩

private theorem imageInverse_apply (y : range sideAlphaTwo) :
    sideAlphaTwo (indexTwoAlphaImageInverse y) = y.1 :=
  congrArg Subtype.val (isOpenEmbedding_sideAlphaTwo.isEmbedding.toHomeomorph.apply_symm_apply y)

def indexTwoRangeNeighborhood : TopologicalSpace.Opens Emb2 :=
  ⟨{e | MapsTo e.1 (range indexTwoCylinderCube) (range sideAlphaTwo)},
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range indexTwoCylinderCube.continuous)
      isOpenEmbedding_sideAlphaTwo.isOpen_range).preimage continuous_subtype_val⟩

theorem inclusion_mem_indexTwoRangeNeighborhood : inclusionEmbedding2 ∈ indexTwoRangeNeighborhood := by
  rintro _ ⟨q, rfl⟩
  exact ⟨indexTwoCylinderSource q, rfl⟩

private def rangeInclusion : indexTwoRangeNeighborhood :=
  ⟨inclusionEmbedding2, inclusion_mem_indexTwoRangeNeighborhood⟩

private def cylinderEval : C(indexTwoRangeNeighborhood × IndexTwoCylinder, Space2) :=
  ⟨fun p => p.1.1.1 (indexTwoCylinderCube p.2),
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (indexTwoCylinderCube.continuous.comp continuous_snd))⟩

private def conjugatedRaw : C(indexTwoRangeNeighborhood × IndexTwoCylinder, SidePair × AlphaTwoSource) :=
  indexTwoAlphaImageInverse.comp
    ⟨fun p => ⟨cylinderEval p, p.1.property ⟨p.2, rfl⟩⟩,
      cylinderEval.continuous.subtype_mk _⟩

private theorem conjugatedRaw_formula (e : indexTwoRangeNeighborhood) (q : IndexTwoCylinder) :
    sideAlphaTwo (conjugatedRaw (e, q)) = e.1.1 (indexTwoCylinderCube q) :=
  imageInverse_apply _

private theorem conjugatedRaw_inclusion (q : IndexTwoCylinder) :
    conjugatedRaw (rangeInclusion, q) = indexTwoCylinderSource q := by
  apply injective_sideAlphaTwo
  rw [conjugatedRaw_formula]
  rfl

private def heightError : C(indexTwoRangeNeighborhood × IndexTwoCylinder, ℝ) :=
  ⟨fun p => ((conjugatedRaw p).2.1 : ℝ) - (p.2.1 : ℝ), by fun_prop⟩

private def smallHeightSet : Set indexTwoRangeNeighborhood :=
  {e | MapsTo (heightError.curry e) univ (Ioo (-(1 / 100 : ℝ)) (1 / 100))}

private theorem isOpen_smallHeightSet : IsOpen smallHeightSet :=
  (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioo).preimage
    heightError.curry.continuous

private theorem inclusion_mem_smallHeightSet : rangeInclusion ∈ smallHeightSet := by
  intro q _
  change -(1 / 100 : ℝ) < ((conjugatedRaw (rangeInclusion, q)).2.1 : ℝ) - q.1 ∧
    ((conjugatedRaw (rangeInclusion, q)).2.1 : ℝ) - q.1 < 1 / 100
  rw [conjugatedRaw_inclusion]
  change -(1 / 100 : ℝ) < (q.1 : ℝ) - q.1 ∧ (q.1 : ℝ) - q.1 < 1 / 100
  constructor <;> norm_num

private theorem indexTwoCubeTwoInFour_mem (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    p.2.1 ∈ SpatialCube2 := by
  have hn : ‖p.2.1‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

/-- The original smaller indexTwo, with the same spatial and side coordinates. -/
def indexTwoCubeTwoInFour : C(SidePair × Metric.closedBall (0 : Spatial2) 2, Source2) :=
  ⟨fun p => (p.1, ⟨p.2, indexTwoCubeTwoInFour_mem p⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk
      indexTwoCubeTwoInFour_mem)⟩

private def centralNeighborhood : TopologicalSpace.Opens Emb2 :=
  ⟨{e | MapsTo e.1 (range indexTwoCubeTwoInFour) {y | ‖y.2‖ < 3}},
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range indexTwoCubeTwoInFour.continuous)
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).preimage
      continuous_subtype_val⟩

/-- A real open neighborhood in the original Emb2 space, not an assumed
range/height/central-image certificate. -/
def indexTwoEmbeddingNeighborhood : TopologicalSpace.Opens Emb2 :=
  ⟨(Subtype.val '' smallHeightSet) ∩ (centralNeighborhood : Set Emb2),
    (indexTwoRangeNeighborhood.isOpen.isOpenMap_subtype_val _ isOpen_smallHeightSet).inter
      centralNeighborhood.isOpen⟩

theorem inclusion_mem_indexTwoEmbeddingNeighborhood :
    inclusionEmbedding2 ∈ indexTwoEmbeddingNeighborhood := by
  refine ⟨⟨rangeInclusion, inclusion_mem_smallHeightSet, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hn : ‖p.2.1‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  change ‖p.2.1‖ < 3
  linarith

def indexTwoInclusionParameter : indexTwoEmbeddingNeighborhood :=
  ⟨inclusionEmbedding2, inclusion_mem_indexTwoEmbeddingNeighborhood⟩

private theorem neighborhood_mem_range (e : indexTwoEmbeddingNeighborhood) :
    e.1 ∈ indexTwoRangeNeighborhood := by
  obtain ⟨e₀, _, he⟩ := e.property.1
  exact he ▸ e₀.property

private def toRange : C(indexTwoEmbeddingNeighborhood, indexTwoRangeNeighborhood) :=
  ⟨fun e => ⟨e.1, neighborhood_mem_range e⟩,
    continuous_subtype_val.subtype_mk neighborhood_mem_range⟩

private theorem toRange_mem_small (e : indexTwoEmbeddingNeighborhood) : toRange e ∈ smallHeightSet := by
  obtain ⟨e₀, hh₀, he⟩ := e.property.1
  have he' : e₀ = toRange e := Subtype.ext he
  exact he' ▸ hh₀

def indexTwoConjugatedSource :
    C(indexTwoEmbeddingNeighborhood × IndexTwoCylinder, SidePair × AlphaTwoSource) :=
  conjugatedRaw.comp
    ⟨fun p => (toRange p.1, p.2),
      (toRange.continuous.comp continuous_fst).prodMk continuous_snd⟩

def indexTwoConjugatedFamily :
    C(indexTwoEmbeddingNeighborhood × IndexTwoCylinder, ℝ × TwoSideTorusBase 1) :=
  ⟨fun p => (((indexTwoConjugatedSource p).2.1 : ℝ),
    ((indexTwoConjugatedSource p).1, fun _ : Fin 1 => (indexTwoConjugatedSource p).2.2)), by fun_prop⟩

theorem indexTwoConjugatedSource_formula (e : indexTwoEmbeddingNeighborhood) (q : IndexTwoCylinder) :
    sideAlphaTwo (indexTwoConjugatedSource (e, q)) = e.1.1 (indexTwoCylinderCube q) :=
  conjugatedRaw_formula (toRange e) q

theorem injective_indexTwoConjugatedFamily (e : indexTwoEmbeddingNeighborhood) :
    Injective (fun q => indexTwoConjugatedFamily (e, q)) := by
  intro q r he
  have hs : indexTwoConjugatedSource (e, q) = indexTwoConjugatedSource (e, r) := by
    apply Prod.ext
    · exact congrArg (fun p : ℝ × TwoSideTorusBase 1 => p.2.1) he
    · apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst he)
      · exact congrFun (congrArg (fun p : ℝ × TwoSideTorusBase 1 => p.2.2) he) 0
  apply injective_indexTwoCylinderCube
  apply e.1.property.1
  rw [← indexTwoConjugatedSource_formula, ← indexTwoConjugatedSource_formula, hs]

theorem indexTwoConjugatedFamily_fixes_sides (e : indexTwoEmbeddingNeighborhood) (q : IndexTwoCylinder)
    (hq : sideBoundary q.2.1) : indexTwoConjugatedFamily (e, q) = ((q.1 : ℝ), q.2) := by
  have hs : indexTwoConjugatedSource (e, q) = indexTwoCylinderSource q := by
    apply injective_sideAlphaTwo
    rw [indexTwoConjugatedSource_formula, e.1.property.2.2 _ hq]
    rfl
  change (((indexTwoConjugatedSource (e, q)).2.1 : ℝ),
    ((indexTwoConjugatedSource (e, q)).1, fun _ : Fin 1 => (indexTwoConjugatedSource (e, q)).2.2)) = _
  rw [hs]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      rfl

theorem indexTwoConjugatedFamily_boundary_iff (e : indexTwoEmbeddingNeighborhood) (q : IndexTwoCylinder) :
    sideBoundary (indexTwoConjugatedFamily (e, q)).2.1 ↔ sideBoundary q.2.1 := by
  have hs := congrArg Prod.fst (indexTwoConjugatedSource_formula e q)
  change (indexTwoConjugatedSource (e, q)).1 = (e.1.1 (indexTwoCylinderCube q)).1 at hs
  change sideBoundary (indexTwoConjugatedSource (e, q)).1 ↔ _
  rw [hs]
  exact e.1.property.2.1 (indexTwoCylinderCube q)

theorem indexTwoConjugatedFamily_height_bound (e : indexTwoEmbeddingNeighborhood) (q : IndexTwoCylinder) :
    |(indexTwoConjugatedFamily (e, q)).1 - (q.1 : ℝ)| ≤ 1 / 100 := by
  have hb : heightError.curry (toRange e) q ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) :=
    toRange_mem_small e (mem_univ q)
  exact (abs_lt.mpr hb).le

theorem indexTwoConjugatedFamily_inclusion (q : IndexTwoCylinder) :
    indexTwoConjugatedFamily (indexTwoInclusionParameter, q) = ((q.1 : ℝ), q.2) := by
  have he : toRange indexTwoInclusionParameter = rangeInclusion := rfl
  change (((conjugatedRaw (toRange indexTwoInclusionParameter, q)).2.1 : ℝ),
    ((conjugatedRaw (toRange indexTwoInclusionParameter, q)).1,
      fun _ : Fin 1 => (conjugatedRaw (toRange indexTwoInclusionParameter, q)).2.2)) = _
  rw [he, conjugatedRaw_inclusion]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      rfl

theorem indexTwoEmbeddingNeighborhood_central_image (e : indexTwoEmbeddingNeighborhood)
    (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    ‖(e.1.1 (indexTwoCubeTwoInFour p)).2‖ < 3 := e.property.2 ⟨p, rfl⟩

end EdwardsKirbyMultiHandle
