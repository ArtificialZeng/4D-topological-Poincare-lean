import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexTwoConjugatedFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderCentralAgreement

noncomputable section

/-! The actual relative whole-torus family from original Emb1 inputs.
No relative torus map, inverse, or spatial-side certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyMultiHandle
open Set Topology Function EdwardsKirbyPeriodization EdwardsKirbyRelativeHandle
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

def indexTwoTorusHomeomorph (e : indexTwoEmbeddingNeighborhood) :
    TwoSideFullTorus 1 ≃ₜ TwoSideFullTorus 1 :=
  relativeTwoSideCylinderTorusHomeomorph 1 indexTwoConjugatedFamily injective_indexTwoConjugatedFamily
    indexTwoConjugatedFamily_fixes_sides indexTwoConjugatedFamily_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    indexTwoConjugatedFamily_height_bound e

theorem continuous_indexTwoTorusHomeomorph : Continuous
    (fun p : indexTwoEmbeddingNeighborhood × TwoSideFullTorus 1 => indexTwoTorusHomeomorph p.1 p.2) :=
  continuous_relativeTwoSideCylinderTorusHomeomorph 1 indexTwoConjugatedFamily
    injective_indexTwoConjugatedFamily indexTwoConjugatedFamily_fixes_sides
    indexTwoConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    indexTwoConjugatedFamily_height_bound

theorem continuous_indexTwoTorusHomeomorph_symm : Continuous
    (fun p : indexTwoEmbeddingNeighborhood × TwoSideFullTorus 1 =>
      (indexTwoTorusHomeomorph p.1).symm p.2) :=
  continuous_relativeTwoSideCylinderTorusHomeomorph_symm 1 indexTwoConjugatedFamily
    injective_indexTwoConjugatedFamily indexTwoConjugatedFamily_fixes_sides
    indexTwoConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    indexTwoConjugatedFamily_height_bound

theorem indexTwoTorusHomeomorph_fixes_sides (e : indexTwoEmbeddingNeighborhood) (y : TwoSideFullTorus 1)
    (hy : sideBoundary y.2.1) : indexTwoTorusHomeomorph e y = y :=
  relativeTwoSideCylinderTorusHomeomorph_fixes_sides 1 indexTwoConjugatedFamily
    injective_indexTwoConjugatedFamily indexTwoConjugatedFamily_fixes_sides
    indexTwoConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    indexTwoConjugatedFamily_height_bound e y hy

theorem indexTwoTorusHomeomorph_inclusion :
    indexTwoTorusHomeomorph indexTwoInclusionParameter = Homeomorph.refl (TwoSideFullTorus 1) :=
  relativeTwoSideCylinderTorusHomeomorph_eq_refl_at 1 indexTwoConjugatedFamily
    injective_indexTwoConjugatedFamily indexTwoConjugatedFamily_fixes_sides
    indexTwoConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    indexTwoConjugatedFamily_height_bound indexTwoInclusionParameter indexTwoConjugatedFamily_inclusion

/-- Literal cover, keeping the side coordinate real and unquotiented. -/
def indexTwoProductCover : C(Space2, TwoSideFullTorus 1) :=
  ⟨fun p => ((p.2 0 : PeriodCircle), (p.1, fun i => (p.2 i.succ : PeriodCircle))), by
    exact ((AddCircle.continuous_mk' (8 : ℝ)).comp
      ((continuous_apply 0).comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_pi fun i =>
          (AddCircle.continuous_mk' (8 : ℝ)).comp ((continuous_apply i.succ).comp continuous_snd)))⟩

private theorem central_coordinate (p : SidePair × Metric.closedBall (0 : Spatial2) 2) (i : Fin 2) :
    |p.2.1 i| ≤ 2 := by
  have hn : ‖p.2.1‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  have hi := norm_le_pi_norm p.2.1 i
  rw [Real.norm_eq_abs] at hi
  exact hi.trans hn

private def centralInThree (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    SidePair × Metric.closedBall (0 : Spatial2) 3 :=
  (p.1, ⟨p.2, by
    have hn : ‖p.2.1‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith⟩)

private def centralShort (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    CylinderOrbitFibers.Short × TwoSideTorusBase 1 :=
  (⟨p.2.1 0, by
    have hx := abs_le.mp (central_coordinate p 0)
    constructor <;> linarith [hx.1, hx.2]⟩,
    (p.1, fun i => (p.2.1 i.succ : PeriodCircle)))

private theorem centralCylinder_eq (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    indexTwoCylinderCube (CylinderOrbitFibers.toLong (centralShort p)) = indexTwoCubeTwoInFour p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change alphaTwo (alphaTwoCentralInput (centralInThree p).2) = p.2.1
    exact alphaTwo_central (centralInThree p).2

private def centralImage (e : indexTwoEmbeddingNeighborhood)
    (p : SidePair × Metric.closedBall (0 : Spatial2) 2) : SidePair × Metric.closedBall (0 : Spatial2) 3 :=
  ((e.1.1 (indexTwoCubeTwoInFour p)).1,
    ⟨(e.1.1 (indexTwoCubeTwoInFour p)).2, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (indexTwoEmbeddingNeighborhood_central_image e p).le⟩)

private theorem conjugated_central (e : indexTwoEmbeddingNeighborhood)
    (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    indexTwoConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p)) =
      ((centralImage e p).1, alphaTwoCentralInput (centralImage e p).2) := by
  apply injective_sideAlphaTwo
  rw [indexTwoConjugatedSource_formula, centralCylinder_eq]
  apply Prod.ext
  · rfl
  · exact (alphaTwo_central (centralImage e p).2).symm

/-- Whole closed central indexTwo agreement through the actual spatial cover;
the original side is retained literally, not reduced modulo a lattice. -/
theorem indexTwoTorusHomeomorph_central (e : indexTwoEmbeddingNeighborhood)
    (p : SidePair × Metric.closedBall (0 : Spatial2) 2) :
    indexTwoTorusHomeomorph e (indexTwoProductCover (inclusion2 (indexTwoCubeTwoInFour p))) =
      indexTwoProductCover (e.1.1 (indexTwoCubeTwoInFour p)) := by
  have hq : -2 ≤ ((centralShort p).1 : ℝ) := (abs_le.mp (central_coordinate p 0)).1
  change indexTwoTorusHomeomorph e (shortProjection (centralShort p)) = _
  rw [indexTwoTorusHomeomorph, relativeTwoSideCylinderTorusHomeomorph_on_cylinder,
    cylinderPasted_central indexTwoConjugatedFamily injective_indexTwoConjugatedFamily
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 12) indexTwoConjugatedFamily_height_bound e _ hq]
  change circleProjection
    (((indexTwoConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p))).2.1 : ℝ),
      ((indexTwoConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p))).1,
        fun _ : Fin 1 => (indexTwoConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p))).2.2)) = _
  rw [conjugated_central]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext i
      fin_cases i
      rfl

end EdwardsKirbyMultiHandle
