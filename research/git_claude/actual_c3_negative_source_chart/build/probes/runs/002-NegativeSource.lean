import NegativeSourceTarget

/-! # CL-RESUME-C3-NEGATIVE-SOURCE: the proof

- **Reused as is from root's positive source chart** (`SourceChartCore`, `fe95b2a77`): the sign-independent
  `cornerRadial = (0, 1/4)`, `boxCoords`, `boxCoords_source` and `boxCoords_val`.
- **Sign adaptation (`false → true`).** The circle factor `radialInclNeg = radialSource m true` is an open embedding,
  by the same argument as before: the affine `halfTime true` (my `halfTimeHomeo true`), then the open quotient map,
  then `circleCoordinate.symm`. Its injectivity uses `halfTime true ∈ [0, 1/2] ⊆ [0, 1)` on ALL of `0 < r < 1/4`, from
  my negative bound `radialLocalTime_mem_neg` (`93279dcb0`), not the old `r > 1/8`-only lemma.
- **Descent.** Positive time gives singleton fibers in the WHOLE original gluing domain (root's `diskGluing_cross` /
  `diskGluing_inr_injective`). Root's `quotient_chart_of_singleton_fibers` then descends the chart through the ORIGINAL
  quotient `originalDiskGluing`, and `f` is root's `originalDiskSourceTarget_holds` map. The quotient is not reproved. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeSourceChart
open Set Metric Function Filter Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualC3LocalSourceChart (timeOpen timeOpen_nonempty timeIncl timeOpen_le
  timeIncl_isOpenEmbedding isOpenEmbedding_of_val halfTime halfTimeHomeo halfTimeHomeo_apply)
open ActualC3CornerSourceChart (cornerRadial cornerRadial_nonempty boxCoords boxCoords_source boxCoords_val)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (ThirdCircle TruncatedC3Source truncC3Map t₁)

/-- Negative sign: the half local time lies in `[0, 1)` on the WHOLE interval `0 < r < 1/4`. -/
lemma halfTime_negative_mem (r : cornerRadial) : halfTime true r ∈ Ico (0:ℝ) (0+1) := by
  have hr : 0 < (r:ℝ) ∧ (r:ℝ) < 1/4 := r.2
  have hm := ActualC3NegativeCornerFormula.radialLocalTime_mem_neg r hr.1 hr.2
  rw [halfTime]
  constructor <;> linarith [hm.1, hm.2]

def radialInclNeg (T : LevelTree) (w : Vertex T 2) (r : cornerRadial) : ThirdCircle T w :=
  radialSource (T.kinkCount 2 w) true r

lemma radialInclNeg_openEmbedding (T : LevelTree) (w : Vertex T 2) :
    IsOpenEmbedding (radialInclNeg T w) := by
  have hq : IsOpenMap (fun x : ℝ => (x : DifferentialGeometry.Topology.loopCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have hφ : IsOpenMap (halfTime true) := by
    rw [show halfTime true = halfTimeHomeo true from (funext (halfTimeHomeo_apply true)).symm]
    exact (halfTimeHomeo true).isOpenMap
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.continuous.comp
      (continuous_quotient_mk'.comp
        (((funext (halfTimeHomeo_apply true)) ▸ (halfTimeHomeo true).continuous).comp continuous_subtype_val))
  · intro b b' h
    have h1 := (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.injective h
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (halfTime_negative_mem b) (halfTime_negative_mem b')).1 h1
    rw [← halfTimeHomeo_apply, ← halfTimeHomeo_apply] at h2
    exact Subtype.ext ((halfTimeHomeo true).injective h2)
  · exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.isOpenMap.comp
      (hq.comp (hφ.comp cornerRadial.2.isOpenMap_subtype_val))

def trackInclNeg (T : LevelTree) (w : Vertex T 2) (q : timeOpen × cornerRadial) :
    {p : I × ThirdCircle T w // (p.1:ℝ)≤t₁} :=
  ⟨(timeIncl q.1, radialInclNeg T w q.2), timeOpen_le q.1⟩

lemma trackInclNeg_openEmbedding (T : LevelTree) (w : Vertex T 2) : IsOpenEmbedding (trackInclNeg T w) := by
  have hρ := radialInclNeg_openEmbedding T w
  refine isOpenEmbedding_of_val _ ?_ ?_ ?_
  · exact ((timeIncl_isOpenEmbedding.continuous.comp continuous_fst).prodMk
      (hρ.continuous.comp continuous_snd)).subtype_mk _
  · exact timeIncl_isOpenEmbedding.injective.prodMap hρ.injective
  · exact timeIncl_isOpenEmbedding.isOpenMap.prodMap hρ.isOpenMap

def sourceInclNeg (T : LevelTree) (w : Vertex T 2) (q : timeOpen × cornerRadial) : TruncatedC3Source T w t₁ :=
  Sum.inr (trackInclNeg T w q)

lemma sourceInclNeg_openEmbedding (T : LevelTree) (w : Vertex T 2) : IsOpenEmbedding (sourceInclNeg T w) :=
  IsOpenEmbedding.inr.comp (trackInclNeg_openEmbedding T w)

/-- The negative chart of the compact `Sum` source, through the corner. -/
def negCornerChart (T : LevelTree) (w : Vertex T 2) : OpenPartialHomeomorph (ℝ×ℝ) (TruncatedC3Source T w t₁) :=
  haveI : Nonempty timeOpen := timeOpen_nonempty
  haveI : Nonempty cornerRadial := cornerRadial_nonempty
  boxCoords.trans ((sourceInclNeg_openEmbedding T w).toOpenPartialHomeomorph (sourceInclNeg T w))

lemma negCornerChart_source (T : LevelTree) (w : Vertex T 2) :
    (negCornerChart T w).source = ActualC3CornerRadiusHomeomorph.radiusSource := by
  simp [negCornerChart, boxCoords_source]

lemma negCornerChart_form (T : LevelTree) (w : Vertex T 2) (x : ℝ×ℝ) (hx : x ∈ (negCornerChart T w).source) :
    ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1,h0⟩:I):ℝ) ≤ t₁),
      negCornerChart T w x = Sum.inr ⟨(⟨x.1,h0⟩, radialSource (T.kinkCount 2 w) true x.2), h1⟩ := by
  have hb := boxCoords_val (boxCoords_source.symm ▸ negCornerChart_source T w ▸ hx)
  rw [negCornerChart_source] at hx
  refine ⟨⟨hx.1.le, hx.2.1.le.trans (by norm_num)⟩, hx.2.1.le, ?_⟩
  change Sum.inr (trackInclNeg T w (boxCoords x)) = _
  apply congrArg Sum.inr
  apply Subtype.ext
  exact Prod.ext (Subtype.ext hb.1) (congrArg (radialSource (T.kinkCount 2 w) true) hb.2)

/-- Positive time gives singleton fibers in the WHOLE original gluing domain. -/
lemma neg_singleton_fibers (T : LevelTree) (w : Vertex T 2) :
    ∀ y ∈ (negCornerChart T w).target, ∀ a, originalDiskGluing T w a = originalDiskGluing T w y → a = y := by
  intro y hy a he
  obtain ⟨x, hx, rfl⟩ := (negCornerChart T w).surjOn hy
  obtain ⟨h0, h1, hχ⟩ := negCornerChart_form T w x hx
  have ht : 0 < x.1 := (negCornerChart_source T w ▸ hx).1
  rw [hχ] at he ⊢
  rcases a with a | a
  · exact False.elim ((ne_of_gt ht) (diskGluing_cross T w a _ he).1)
  · exact congrArg Sum.inr (diskGluing_inr_injective T w he)

/-- **The frozen target holds.** -/
theorem negativeSourceChartTarget_holds : negativeSourceChartTarget := by
  intro T w _hsign
  obtain ⟨_, _, _, f, hcont, hf, _⟩ := originalDiskSourceTarget_holds T w
  obtain ⟨ψ, hsrc, hψ⟩ := quotient_chart_of_singleton_fibers
    (originalDiskGluing T w) (diskGluing_quotient T w) (negCornerChart T w) (neg_singleton_fibers T w)
  have hsrc' : ψ.source = ActualC3CornerRadiusHomeomorph.radiusSource := hsrc.trans (negCornerChart_source T w)
  have hset : ActualC3CornerRadiusHomeomorph.radiusSource =
      {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < 1/4 ∧ 0 < x.2 ∧ x.2 < 1/4} := by
    ext x
    simp [ActualC3CornerRadiusHomeomorph.radiusSource, and_assoc]
  have hmem : ∀ x ∈ ψ.source, x ∈ (negCornerChart T w).source := fun x hx => hsrc ▸ hx
  refine ⟨f, ψ, hcont, hf, hsrc'.trans hset, ?_, ?_, ?_⟩
  · rw [hsrc'.trans hset]
    norm_num
  · intro x hx
    obtain ⟨h0, h1, hχ⟩ := negCornerChart_form T w x (hmem x hx)
    rw [hψ, hχ]
    rfl
  · intro x hx
    obtain ⟨h0, h1, hχ⟩ := negCornerChart_form T w x (hmem x hx)
    exact ⟨h0, h1, by rw [hψ, hχ], by rw [hψ, hf, hχ]⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem negativeSourceChart_exact : negativeSourceChartTarget :=
  negativeSourceChartExactRaw negativeSourceChartTarget_holds

end Poincare4D.ActualC3NegativeSourceChart
#print axioms Poincare4D.ActualC3NegativeSourceChart.negativeSourceChartTarget_holds
