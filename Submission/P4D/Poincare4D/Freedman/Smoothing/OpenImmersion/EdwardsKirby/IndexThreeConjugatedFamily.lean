import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexThreeModel
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RelativeThreeSideTorus

noncomputable section

/-! Actual original Emb3 inputs produce the relative cylinder map. Uniform
range, height and central-image conditions are open neighbourhoods derived
at the actual inclusion; the transverse compression is used literally. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyIndexThree
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
local instance : CompactSpace (Metric.closedBall (0 : ℝ) 2) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℝ) 2)

abbrev IndexThreeCylinder := Cylinder (ThreeSideTorusBase 0)

private theorem cylinder_first_mem (q : IndexThreeCylinder) : (q.1 : ℝ) ∈ alphaInterval := by
  change -6 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 6
  constructor <;> linarith [q.1.property.1, q.1.property.2]

def indexThreeCylinderSource : C(IndexThreeCylinder, SideTriple × AlphaInterval) :=
  ⟨fun q => (q.2.1, ⟨q.1, cylinder_first_mem q⟩),
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).subtype_mk cylinder_first_mem)⟩

def indexThreeCylinderCube : C(IndexThreeCylinder, K3) :=
  ⟨fun q => (q.2.1, ⟨alphaOne (indexThreeCylinderSource q).2, alphaOne_mem_cube _⟩),
    (continuous_fst.comp continuous_snd).prodMk
      ((alphaOne.continuous.comp (continuous_snd.comp indexThreeCylinderSource.continuous)).subtype_mk _)⟩

theorem injective_indexThreeCylinderCube : Injective indexThreeCylinderCube := by
  intro q r he
  have hb : q.2.1 = r.2.1 := congrArg (fun p : K3 => p.1) he
  have ha := injective_alphaOne (congrArg (fun p : K3 => p.2.val) he)
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun p : AlphaInterval => p.val) ha)
  · exact Prod.ext hb (Subsingleton.elim _ _)

def indexThreeAlphaImageInverse : C(range indexThreeAlpha, SideTriple × AlphaInterval) :=
  ⟨isOpenEmbedding_indexThreeAlpha.isEmbedding.toHomeomorph.symm,
    isOpenEmbedding_indexThreeAlpha.isEmbedding.toHomeomorph.symm.continuous⟩
private theorem imageInverse_apply (y : range indexThreeAlpha) :
    indexThreeAlpha (indexThreeAlphaImageInverse y) = y.val :=
  congrArg Subtype.val (isOpenEmbedding_indexThreeAlpha.isEmbedding.toHomeomorph.apply_symm_apply y)

def rangeNeighborhood3 : TopologicalSpace.Opens Emb3 :=
  ⟨{e | MapsTo e.val (range indexThreeCylinderCube) (range indexThreeAlpha)},
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range indexThreeCylinderCube.continuous)
      isOpenEmbedding_indexThreeAlpha.isOpen_range).preimage continuous_subtype_val⟩

theorem inclusion_mem_rangeNeighborhood3 : inclusionEmbedding3 ∈ rangeNeighborhood3 := by
  rintro _ ⟨q, rfl⟩
  exact ⟨indexThreeCylinderSource q, rfl⟩
private def rangeInclusion : rangeNeighborhood3 :=
  ⟨inclusionEmbedding3, inclusion_mem_rangeNeighborhood3⟩
private def cylinderEval : C(rangeNeighborhood3 × IndexThreeCylinder, M3) :=
  ⟨fun p => p.1.val.val (indexThreeCylinderCube p.2),
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (indexThreeCylinderCube.continuous.comp continuous_snd))⟩
private def conjugatedRaw : C(rangeNeighborhood3 × IndexThreeCylinder, SideTriple × AlphaInterval) :=
  indexThreeAlphaImageInverse.comp
    ⟨fun p => ⟨cylinderEval p, p.1.property ⟨p.2, rfl⟩⟩,
      cylinderEval.continuous.subtype_mk _⟩
private theorem conjugatedRaw_formula (e : rangeNeighborhood3) (q : IndexThreeCylinder) :
    indexThreeAlpha (conjugatedRaw (e, q)) = e.val.val (indexThreeCylinderCube q) := imageInverse_apply _
private theorem conjugatedRaw_inclusion (q : IndexThreeCylinder) :
    conjugatedRaw (rangeInclusion, q) = indexThreeCylinderSource q := by
  apply injective_indexThreeAlpha
  rw [conjugatedRaw_formula]
  rfl
private def heightError : C(rangeNeighborhood3 × IndexThreeCylinder, ℝ) :=
  ⟨fun p => ((conjugatedRaw p).2 : ℝ) - (p.2.1 : ℝ), by fun_prop⟩
private def smallHeightSet : Set rangeNeighborhood3 :=
  {e | MapsTo (heightError.curry e) univ (Ioo (-(1 / 100 : ℝ)) (1 / 100))}
private theorem isOpen_smallHeightSet : IsOpen smallHeightSet :=
  (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioo).preimage
    heightError.curry.continuous
private theorem inclusion_mem_smallHeightSet : rangeInclusion ∈ smallHeightSet := by
  intro q _
  change -(1 / 100 : ℝ) < ((conjugatedRaw (rangeInclusion, q)).2 : ℝ) - q.1 ∧
    ((conjugatedRaw (rangeInclusion, q)).2 : ℝ) - q.1 < 1 / 100
  rw [conjugatedRaw_inclusion]
  change -(1 / 100 : ℝ) < (q.1 : ℝ) - q.1 ∧ (q.1 : ℝ) - q.1 < 1 / 100
  constructor <;> norm_num

private theorem cubeTwoInFour_mem (p : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    p.2.val ∈ Metric.closedBall (0 : ℝ) 4 :=
  Metric.closedBall_subset_closedBall (by norm_num) p.2.property

def cubeTwoInFour3 : C(SideTriple × Metric.closedBall (0 : ℝ) 2, K3) :=
  ⟨fun p => (p.1, ⟨p.2, cubeTwoInFour_mem p⟩),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk cubeTwoInFour_mem)⟩
private def centralNeighborhood : TopologicalSpace.Opens Emb3 :=
  ⟨{e | MapsTo e.val (range cubeTwoInFour3) {y | |y.2| < 3}},
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_range cubeTwoInFour3.continuous)
      (isOpen_lt continuous_snd.abs continuous_const)).preimage continuous_subtype_val⟩

def embeddingNeighborhood3 : TopologicalSpace.Opens Emb3 :=
  ⟨(Subtype.val '' smallHeightSet) ∩ (centralNeighborhood : Set Emb3),
    (rangeNeighborhood3.isOpen.isOpenMap_subtype_val _ isOpen_smallHeightSet).inter
      centralNeighborhood.isOpen⟩

theorem inclusion_mem_embeddingNeighborhood3 : inclusionEmbedding3 ∈ embeddingNeighborhood3 := by
  refine ⟨⟨rangeInclusion, inclusion_mem_smallHeightSet, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hn : |p.2.val| ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using p.2.property
  change |p.2.val| < 3
  linarith

def inclusionParameter3 : embeddingNeighborhood3 :=
  ⟨inclusionEmbedding3, inclusion_mem_embeddingNeighborhood3⟩
private theorem neighborhood_mem_range (e : embeddingNeighborhood3) : e.val ∈ rangeNeighborhood3 := by
  obtain ⟨e₀, _, he⟩ := e.property.1
  exact he ▸ e₀.property
private def toRange : C(embeddingNeighborhood3, rangeNeighborhood3) :=
  ⟨fun e => ⟨e.val, neighborhood_mem_range e⟩,
    continuous_subtype_val.subtype_mk neighborhood_mem_range⟩
private theorem toRange_mem_small (e : embeddingNeighborhood3) : toRange e ∈ smallHeightSet := by
  obtain ⟨e₀, hh₀, he⟩ := e.property.1
  have he' : e₀ = toRange e := Subtype.ext he
  exact he' ▸ hh₀

def conjugatedSource3 : C(embeddingNeighborhood3 × IndexThreeCylinder, SideTriple × AlphaInterval) :=
  conjugatedRaw.comp ⟨fun p => (toRange p.1, p.2),
    (toRange.continuous.comp continuous_fst).prodMk continuous_snd⟩

def conjugatedFamily3 :
    C(embeddingNeighborhood3 × IndexThreeCylinder, ℝ × ThreeSideTorusBase 0) :=
  ⟨fun p => (((conjugatedSource3 p).2 : ℝ),
    ((conjugatedSource3 p).1, fun i : Fin 0 => Fin.elim0 i)), by fun_prop⟩

theorem conjugatedSource3_formula (e : embeddingNeighborhood3) (q : IndexThreeCylinder) :
    indexThreeAlpha (conjugatedSource3 (e, q)) = e.val.val (indexThreeCylinderCube q) :=
  conjugatedRaw_formula (toRange e) q

theorem injective_conjugatedFamily3 (e : embeddingNeighborhood3) :
    Injective (fun q => conjugatedFamily3 (e, q)) := by
  intro q r he
  have hs : conjugatedSource3 (e, q) = conjugatedSource3 (e, r) := by
    apply Prod.ext
    · exact congrArg (fun p : ℝ × ThreeSideTorusBase 0 => p.2.1) he
    · exact Subtype.ext (congrArg Prod.fst he)
  apply injective_indexThreeCylinderCube
  apply e.val.property.1
  rw [← conjugatedSource3_formula, ← conjugatedSource3_formula, hs]

theorem conjugatedFamily3_fixes_sides (e : embeddingNeighborhood3) (q : IndexThreeCylinder)
    (hq : attachingBoundary q.2.1) : conjugatedFamily3 (e, q) = ((q.1 : ℝ), q.2) := by
  have hs : conjugatedSource3 (e, q) = indexThreeCylinderSource q := by
    apply injective_indexThreeAlpha
    rw [conjugatedSource3_formula, e.val.property.2.2 _ hq]
    rfl
  change (((conjugatedSource3 (e, q)).2 : ℝ),
    ((conjugatedSource3 (e, q)).1, fun i : Fin 0 => Fin.elim0 i)) = _
  rw [hs]
  exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

theorem conjugatedFamily3_boundary_iff (e : embeddingNeighborhood3) (q : IndexThreeCylinder) :
    attachingBoundary (conjugatedFamily3 (e, q)).2.1 ↔ attachingBoundary q.2.1 := by
  have hs := congrArg Prod.fst (conjugatedSource3_formula e q)
  change (conjugatedSource3 (e, q)).1 = (e.val.val (indexThreeCylinderCube q)).1 at hs
  change attachingBoundary (conjugatedSource3 (e, q)).1 ↔ _
  rw [hs]
  exact e.val.property.2.1 (indexThreeCylinderCube q)

theorem conjugatedFamily3_height_bound (e : embeddingNeighborhood3) (q : IndexThreeCylinder) :
    |(conjugatedFamily3 (e, q)).1 - (q.1 : ℝ)| ≤ 1 / 100 := by
  have hb : heightError.curry (toRange e) q ∈ Ioo (-(1 / 100 : ℝ)) (1 / 100) :=
    toRange_mem_small e (mem_univ q)
  exact (abs_lt.mpr hb).le

theorem conjugatedFamily3_inclusion (q : IndexThreeCylinder) :
    conjugatedFamily3 (inclusionParameter3, q) = ((q.1 : ℝ), q.2) := by
  have he : toRange inclusionParameter3 = rangeInclusion := rfl
  change (((conjugatedRaw (toRange inclusionParameter3, q)).2 : ℝ),
    ((conjugatedRaw (toRange inclusionParameter3, q)).1, fun i : Fin 0 => Fin.elim0 i)) = _
  rw [he, conjugatedRaw_inclusion]
  exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

theorem embeddingNeighborhood3_central_image (e : embeddingNeighborhood3)
    (p : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    |(e.val.val (cubeTwoInFour3 p)).2| < 3 := e.property.2 ⟨p, rfl⟩

end EdwardsKirbyIndexThree
