import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleAlphaThree
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RelativeCylinderTorus

noncomputable section

/-! Original general Emb1 inputs produce the actual relative cylinder map.
Every range, uniform-height and central-image condition is an open
neighborhood actually obtained from the original inclusion. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
local instance : CompactSpace (Metric.closedBall (0 : Spatial) 2) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Spatial) 2)

abbrev HandleCylinder := Cylinder (SideTorusBase 2)

private theorem cylinder_first_mem (q : HandleCylinder) : (q.1 : ℝ) ∈ alphaInterval := by
  change -6 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 6
  constructor <;> linarith [q.1.property.1, q.1.property.2]

def handleCylinderSource : C(HandleCylinder, Side × AlphaThreeSource) :=
  ⟨fun q => (q.2.1, (⟨q.1, cylinder_first_mem q⟩, q.2.2)),
    (continuous_fst.comp continuous_snd).prodMk
      (((continuous_subtype_val.comp continuous_fst).subtype_mk cylinder_first_mem).prodMk
        (continuous_snd.comp continuous_snd))⟩

def handleCylinderCube : C(HandleCylinder, HandleSource) :=
  ⟨fun q => (q.2.1, ⟨alphaThree (handleCylinderSource q).2, alphaThree_mem_cube _⟩),
    (continuous_fst.comp continuous_snd).prodMk
      ((alphaThree.continuous.comp (continuous_snd.comp handleCylinderSource.continuous)).subtype_mk _)⟩

theorem injective_handleCylinderCube : Injective handleCylinderCube := by
  intro q r he
  have hb : q.2.1 = r.2.1 := congrArg (fun p : HandleSource => p.1) he
  have ha := injective_alphaThree (congrArg (fun p : HandleSource => p.2.1) he)
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun p : AlphaThreeSource => (p.1 : ℝ)) ha)
  · exact Prod.ext hb (congrArg (fun p : AlphaThreeSource => p.2) ha)

def handleAlphaImageInverse : C(range sideAlpha, Side × AlphaThreeSource) :=
  ⟨isOpenEmbedding_sideAlpha.isEmbedding.toHomeomorph.symm,
    isOpenEmbedding_sideAlpha.isEmbedding.toHomeomorph.symm.continuous⟩

private theorem imageInverse_apply (y : range sideAlpha) :
    sideAlpha (handleAlphaImageInverse y) = y.1 :=
  congrArg Subtype.val (isOpenEmbedding_sideAlpha.isEmbedding.toHomeomorph.apply_symm_apply y)

def handleRangeNeighborhood : TopologicalSpace.Opens Emb1 :=
  ⟨{e | MapsTo e.1 (range handleCylinderCube) (range sideAlpha)},
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range handleCylinderCube.continuous)
      isOpenEmbedding_sideAlpha.isOpen_range).preimage continuous_subtype_val⟩

theorem inclusion_mem_handleRangeNeighborhood : inclusionEmbedding ∈ handleRangeNeighborhood := by
  rintro _ ⟨q, rfl⟩
  exact ⟨handleCylinderSource q, rfl⟩

private def rangeInclusion : handleRangeNeighborhood :=
  ⟨inclusionEmbedding, inclusion_mem_handleRangeNeighborhood⟩

private def cylinderEval : C(handleRangeNeighborhood × HandleCylinder, HandleSpace) :=
  ⟨fun p => p.1.1.1 (handleCylinderCube p.2),
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (handleCylinderCube.continuous.comp continuous_snd))⟩

private def conjugatedRaw : C(handleRangeNeighborhood × HandleCylinder, Side × AlphaThreeSource) :=
  handleAlphaImageInverse.comp
    ⟨fun p => ⟨cylinderEval p, p.1.property ⟨p.2, rfl⟩⟩,
      cylinderEval.continuous.subtype_mk _⟩

private theorem conjugatedRaw_formula (e : handleRangeNeighborhood) (q : HandleCylinder) :
    sideAlpha (conjugatedRaw (e, q)) = e.1.1 (handleCylinderCube q) :=
  imageInverse_apply _

private theorem conjugatedRaw_inclusion (q : HandleCylinder) :
    conjugatedRaw (rangeInclusion, q) = handleCylinderSource q := by
  apply injective_sideAlpha
  rw [conjugatedRaw_formula]
  rfl

private def heightError : C(handleRangeNeighborhood × HandleCylinder, ℝ) :=
  ⟨fun p => ((conjugatedRaw p).2.1 : ℝ) - (p.2.1 : ℝ), by fun_prop⟩

private def smallHeightSet : Set handleRangeNeighborhood :=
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

private theorem handleCubeTwoInFour_mem (p : Side × Metric.closedBall (0 : Spatial) 2) :
    p.2.1 ∈ SpatialCube := by
  have hn : ‖p.2.1‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

/-- The original smaller handle, with the same spatial and side coordinates. -/
def handleCubeTwoInFour : C(Side × Metric.closedBall (0 : Spatial) 2, HandleSource) :=
  ⟨fun p => (p.1, ⟨p.2, handleCubeTwoInFour_mem p⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk
      handleCubeTwoInFour_mem)⟩

private def centralNeighborhood : TopologicalSpace.Opens Emb1 :=
  ⟨{e | MapsTo e.1 (range handleCubeTwoInFour) {y | ‖y.2‖ < 3}},
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range handleCubeTwoInFour.continuous)
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)).preimage
      continuous_subtype_val⟩

/-- A real open neighborhood in the original Emb1 space, not an assumed
range/height/central-image certificate. -/
def handleEmbeddingNeighborhood : TopologicalSpace.Opens Emb1 :=
  ⟨(Subtype.val '' smallHeightSet) ∩ (centralNeighborhood : Set Emb1),
    (handleRangeNeighborhood.isOpen.isOpenMap_subtype_val _ isOpen_smallHeightSet).inter
      centralNeighborhood.isOpen⟩

theorem inclusion_mem_handleEmbeddingNeighborhood :
    inclusionEmbedding ∈ handleEmbeddingNeighborhood := by
  refine ⟨⟨rangeInclusion, inclusion_mem_smallHeightSet, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hn : ‖p.2.1‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  change ‖p.2.1‖ < 3
  linarith

def handleInclusionParameter : handleEmbeddingNeighborhood :=
  ⟨inclusionEmbedding, inclusion_mem_handleEmbeddingNeighborhood⟩

private theorem neighborhood_mem_range (e : handleEmbeddingNeighborhood) :
    e.1 ∈ handleRangeNeighborhood := by
  obtain ⟨e₀, _, he⟩ := e.property.1
  exact he ▸ e₀.property

private def toRange : C(handleEmbeddingNeighborhood, handleRangeNeighborhood) :=
  ⟨fun e => ⟨e.1, neighborhood_mem_range e⟩,
    continuous_subtype_val.subtype_mk neighborhood_mem_range⟩

private theorem toRange_mem_small (e : handleEmbeddingNeighborhood) : toRange e ∈ smallHeightSet := by
  obtain ⟨e₀, hh₀, he⟩ := e.property.1
  have he' : e₀ = toRange e := Subtype.ext he
  exact he' ▸ hh₀

def handleConjugatedSource :
    C(handleEmbeddingNeighborhood × HandleCylinder, Side × AlphaThreeSource) :=
  conjugatedRaw.comp
    ⟨fun p => (toRange p.1, p.2),
      (toRange.continuous.comp continuous_fst).prodMk continuous_snd⟩

def handleConjugatedFamily :
    C(handleEmbeddingNeighborhood × HandleCylinder, ℝ × SideTorusBase 2) :=
  ⟨fun p => (((handleConjugatedSource p).2.1 : ℝ),
    ((handleConjugatedSource p).1, (handleConjugatedSource p).2.2)), by fun_prop⟩

theorem handleConjugatedSource_formula (e : handleEmbeddingNeighborhood) (q : HandleCylinder) :
    sideAlpha (handleConjugatedSource (e, q)) = e.1.1 (handleCylinderCube q) :=
  conjugatedRaw_formula (toRange e) q

theorem injective_handleConjugatedFamily (e : handleEmbeddingNeighborhood) :
    Injective (fun q => handleConjugatedFamily (e, q)) := by
  intro q r he
  have hs : handleConjugatedSource (e, q) = handleConjugatedSource (e, r) := by
    apply Prod.ext
    · exact congrArg (fun p : ℝ × SideTorusBase 2 => p.2.1) he
    · apply Prod.ext
      · exact Subtype.ext (congrArg Prod.fst he)
      · exact congrArg (fun p : ℝ × SideTorusBase 2 => p.2.2) he
  apply injective_handleCylinderCube
  apply e.1.property.1
  rw [← handleConjugatedSource_formula, ← handleConjugatedSource_formula, hs]

theorem handleConjugatedFamily_fixes_sides (e : handleEmbeddingNeighborhood) (q : HandleCylinder)
    (hq : |(q.2.1 : ℝ)| = 1) : handleConjugatedFamily (e, q) = ((q.1 : ℝ), q.2) := by
  have hs : handleConjugatedSource (e, q) = handleCylinderSource q := by
    apply injective_sideAlpha
    rw [handleConjugatedSource_formula, e.1.property.2.2 _ hq]
    rfl
  change (((handleConjugatedSource (e, q)).2.1 : ℝ),
    ((handleConjugatedSource (e, q)).1, (handleConjugatedSource (e, q)).2.2)) = _
  rw [hs]
  rfl

theorem handleConjugatedFamily_boundary_iff (e : handleEmbeddingNeighborhood) (q : HandleCylinder) :
    |((handleConjugatedFamily (e, q)).2.1 : ℝ)| = 1 ↔ |(q.2.1 : ℝ)| = 1 := by
  have hs := congrArg Prod.fst (handleConjugatedSource_formula e q)
  change (handleConjugatedSource (e, q)).1 = (e.1.1 (handleCylinderCube q)).1 at hs
  change |((handleConjugatedSource (e, q)).1 : ℝ)| = 1 ↔ _
  rw [hs]
  exact e.1.property.2.1 (handleCylinderCube q)

theorem handleConjugatedFamily_height_bound (e : handleEmbeddingNeighborhood) (q : HandleCylinder) :
    |(handleConjugatedFamily (e, q)).1 - (q.1 : ℝ)| ≤ 1 / 100 := by
  have hb : heightError.curry (toRange e) q ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) :=
    toRange_mem_small e (mem_univ q)
  exact (abs_lt.mpr hb).le

theorem handleConjugatedFamily_inclusion (q : HandleCylinder) :
    handleConjugatedFamily (handleInclusionParameter, q) = ((q.1 : ℝ), q.2) := by
  have he : toRange handleInclusionParameter = rangeInclusion := rfl
  change (((conjugatedRaw (toRange handleInclusionParameter, q)).2.1 : ℝ),
    ((conjugatedRaw (toRange handleInclusionParameter, q)).1,
      (conjugatedRaw (toRange handleInclusionParameter, q)).2.2)) = _
  rw [he, conjugatedRaw_inclusion]
  rfl

theorem handleEmbeddingNeighborhood_central_image (e : handleEmbeddingNeighborhood)
    (p : Side × Metric.closedBall (0 : Spatial) 2) :
    ‖(e.1.1 (handleCubeTwoInFour p)).2‖ < 3 := e.property.2 ⟨p, rfl⟩

end EdwardsKirbyRelativeHandle
