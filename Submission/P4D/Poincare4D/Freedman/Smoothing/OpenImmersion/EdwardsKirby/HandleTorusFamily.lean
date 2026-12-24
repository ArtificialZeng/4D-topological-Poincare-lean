import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleConjugatedFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderCentralAgreement

noncomputable section

/-! The actual relative whole-torus family from original Emb1 inputs.
No relative torus map, inverse, or spatial-side certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

def handleTorusHomeomorph (e : handleEmbeddingNeighborhood) :
    SideFullTorus 2 ≃ₜ SideFullTorus 2 :=
  relativeCylinderTorusHomeomorph 2 handleConjugatedFamily injective_handleConjugatedFamily
    handleConjugatedFamily_fixes_sides handleConjugatedFamily_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    handleConjugatedFamily_height_bound e

theorem continuous_handleTorusHomeomorph : Continuous
    (fun p : handleEmbeddingNeighborhood × SideFullTorus 2 => handleTorusHomeomorph p.1 p.2) :=
  continuous_relativeCylinderTorusHomeomorph 2 handleConjugatedFamily
    injective_handleConjugatedFamily handleConjugatedFamily_fixes_sides
    handleConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    handleConjugatedFamily_height_bound

theorem continuous_handleTorusHomeomorph_symm : Continuous
    (fun p : handleEmbeddingNeighborhood × SideFullTorus 2 =>
      (handleTorusHomeomorph p.1).symm p.2) :=
  continuous_relativeCylinderTorusHomeomorph_symm 2 handleConjugatedFamily
    injective_handleConjugatedFamily handleConjugatedFamily_fixes_sides
    handleConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    handleConjugatedFamily_height_bound

theorem handleTorusHomeomorph_fixes_sides (e : handleEmbeddingNeighborhood) (y : SideFullTorus 2)
    (hy : |(y.2.1 : ℝ)| = 1) : handleTorusHomeomorph e y = y :=
  relativeCylinderTorusHomeomorph_fixes_sides 2 handleConjugatedFamily
    injective_handleConjugatedFamily handleConjugatedFamily_fixes_sides
    handleConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    handleConjugatedFamily_height_bound e y hy

theorem handleTorusHomeomorph_inclusion :
    handleTorusHomeomorph handleInclusionParameter = Homeomorph.refl (SideFullTorus 2) :=
  relativeCylinderTorusHomeomorph_eq_refl_at 2 handleConjugatedFamily
    injective_handleConjugatedFamily handleConjugatedFamily_fixes_sides
    handleConjugatedFamily_boundary_iff (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    handleConjugatedFamily_height_bound handleInclusionParameter handleConjugatedFamily_inclusion

/-- Literal cover, keeping the side coordinate real and unquotiented. -/
def handleProductCover : C(HandleSpace, SideFullTorus 2) :=
  ⟨fun p => ((p.2 0 : PeriodCircle), (p.1, fun i => (p.2 i.succ : PeriodCircle))), by
    exact ((AddCircle.continuous_mk' (8 : ℝ)).comp
      ((continuous_apply 0).comp continuous_snd)).prodMk
        (continuous_fst.prodMk (continuous_pi fun i =>
          (AddCircle.continuous_mk' (8 : ℝ)).comp ((continuous_apply i.succ).comp continuous_snd)))⟩

private theorem central_coordinate (p : Side × Metric.closedBall (0 : Spatial) 2) (i : Fin 3) :
    |p.2.1 i| ≤ 2 := by
  have hn : ‖p.2.1‖ ≤ 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
  have hi := norm_le_pi_norm p.2.1 i
  rw [Real.norm_eq_abs] at hi
  exact hi.trans hn

private def centralInThree (p : Side × Metric.closedBall (0 : Spatial) 2) :
    Side × Metric.closedBall (0 : Spatial) 3 :=
  (p.1, ⟨p.2, by
    have hn : ‖p.2.1‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using p.2.property
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith⟩)

private def centralShort (p : Side × Metric.closedBall (0 : Spatial) 2) :
    CylinderOrbitFibers.Short × SideTorusBase 2 :=
  (⟨p.2.1 0, by
    have hx := abs_le.mp (central_coordinate p 0)
    constructor <;> linarith [hx.1, hx.2]⟩,
    (p.1, fun i => (p.2.1 i.succ : PeriodCircle)))

private theorem centralCylinder_eq (p : Side × Metric.closedBall (0 : Spatial) 2) :
    handleCylinderCube (CylinderOrbitFibers.toLong (centralShort p)) = handleCubeTwoInFour p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change alphaThree (alphaThreeCentralInput (centralInThree p).2) = p.2.1
    exact alphaThree_central (centralInThree p).2

private def centralImage (e : handleEmbeddingNeighborhood)
    (p : Side × Metric.closedBall (0 : Spatial) 2) : Side × Metric.closedBall (0 : Spatial) 3 :=
  ((e.1.1 (handleCubeTwoInFour p)).1,
    ⟨(e.1.1 (handleCubeTwoInFour p)).2, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (handleEmbeddingNeighborhood_central_image e p).le⟩)

private theorem conjugated_central (e : handleEmbeddingNeighborhood)
    (p : Side × Metric.closedBall (0 : Spatial) 2) :
    handleConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p)) =
      ((centralImage e p).1, alphaThreeCentralInput (centralImage e p).2) := by
  apply injective_sideAlpha
  rw [handleConjugatedSource_formula, centralCylinder_eq]
  apply Prod.ext
  · rfl
  · exact (alphaThree_central (centralImage e p).2).symm

/-- Whole closed central handle agreement through the actual spatial cover;
the original side is retained literally, not reduced modulo a lattice. -/
theorem handleTorusHomeomorph_central (e : handleEmbeddingNeighborhood)
    (p : Side × Metric.closedBall (0 : Spatial) 2) :
    handleTorusHomeomorph e (handleProductCover (inclusion (handleCubeTwoInFour p))) =
      handleProductCover (e.1.1 (handleCubeTwoInFour p)) := by
  have hq : -2 ≤ ((centralShort p).1 : ℝ) := (abs_le.mp (central_coordinate p 0)).1
  change handleTorusHomeomorph e (shortProjection (centralShort p)) = _
  rw [handleTorusHomeomorph, relativeCylinderTorusHomeomorph_on_cylinder,
    cylinderPasted_central handleConjugatedFamily injective_handleConjugatedFamily
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 12) handleConjugatedFamily_height_bound e _ hq]
  change circleProjection
    (((handleConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p))).2.1 : ℝ),
      ((handleConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p))).1,
        (handleConjugatedSource (e, CylinderOrbitFibers.toLong (centralShort p))).2.2)) = _
  rw [conjugated_central]
  rfl

end EdwardsKirbyRelativeHandle
