import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.IndexThreeConjugatedFamily
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderCentralAgreement

noncomputable section

/-! Actual relative circle descent of the cylinder produced from original
Emb3. The remaining torus base has dimension zero. All three real attaching
coordinates remain spatial outputs and may move in the interior. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyIndexThree
open Set Topology Function EdwardsKirbyPeriodization
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

def torusHomeomorph3 (e : embeddingNeighborhood3) :
    ThreeSideFullTorus 0 ≃ₜ ThreeSideFullTorus 0 :=
  relativeThreeSideCylinderTorusHomeomorph 0 conjugatedFamily3 injective_conjugatedFamily3
    conjugatedFamily3_fixes_sides conjugatedFamily3_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) conjugatedFamily3_height_bound e

theorem continuous_torusHomeomorph3 : Continuous
    (fun p : embeddingNeighborhood3 × ThreeSideFullTorus 0 => torusHomeomorph3 p.1 p.2) :=
  continuous_relativeThreeSideCylinderTorusHomeomorph 0 conjugatedFamily3
    injective_conjugatedFamily3 conjugatedFamily3_fixes_sides conjugatedFamily3_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) conjugatedFamily3_height_bound

theorem continuous_torusHomeomorph3_symm : Continuous
    (fun p : embeddingNeighborhood3 × ThreeSideFullTorus 0 => (torusHomeomorph3 p.1).symm p.2) :=
  continuous_relativeThreeSideCylinderTorusHomeomorph_symm 0 conjugatedFamily3
    injective_conjugatedFamily3 conjugatedFamily3_fixes_sides conjugatedFamily3_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) conjugatedFamily3_height_bound

theorem torusHomeomorph3_fixes_sides (e : embeddingNeighborhood3) (y : ThreeSideFullTorus 0)
    (hy : attachingBoundary y.2.1) : torusHomeomorph3 e y = y :=
  relativeThreeSideCylinderTorusHomeomorph_fixes_sides 0 conjugatedFamily3
    injective_conjugatedFamily3 conjugatedFamily3_fixes_sides conjugatedFamily3_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) conjugatedFamily3_height_bound e y hy

theorem torusHomeomorph3_inclusion :
    torusHomeomorph3 inclusionParameter3 = Homeomorph.refl (ThreeSideFullTorus 0) :=
  relativeThreeSideCylinderTorusHomeomorph_eq_refl_at 0 conjugatedFamily3
    injective_conjugatedFamily3 conjugatedFamily3_fixes_sides conjugatedFamily3_boundary_iff
    (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) conjugatedFamily3_height_bound
    inclusionParameter3 conjugatedFamily3_inclusion

def productCover3 : C(M3, ThreeSideFullTorus 0) :=
  ⟨fun p => ((p.2 : PeriodCircle), (p.1, fun i : Fin 0 => Fin.elim0 i)), by fun_prop⟩

private theorem central_abs (p : SideTriple × Metric.closedBall (0 : ℝ) 2) : |p.2.val| ≤ 2 := by
  simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using p.2.property

private def centralShort (p : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    CylinderOrbitFibers.Short × ThreeSideTorusBase 0 :=
  (⟨p.2.val, by
    have hx := abs_le.mp (central_abs p)
    constructor <;> linarith [hx.1, hx.2]⟩,
    (p.1, fun i : Fin 0 => Fin.elim0 i))

private theorem centralCylinder_eq (p : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    indexThreeCylinderCube (CylinderOrbitFibers.toLong (centralShort p)) = cubeTwoInFour3 p := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change compression p.2.val = p.2.val
    exact compression_central _ ((central_abs p).trans (by norm_num))

private def centralImage (e : embeddingNeighborhood3)
    (p : SideTriple × Metric.closedBall (0 : ℝ) 2) : SideTriple × Metric.closedBall (0 : ℝ) 3 :=
  ((e.val.val (cubeTwoInFour3 p)).1,
    ⟨(e.val.val (cubeTwoInFour3 p)).2, by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        (embeddingNeighborhood3_central_image e p).le⟩)

private theorem conjugated_central (e : embeddingNeighborhood3)
    (p : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    conjugatedSource3 (e, CylinderOrbitFibers.toLong (centralShort p)) =
      ((centralImage e p).1, alphaOneCentralInput (centralImage e p).2) := by
  apply injective_indexThreeAlpha
  rw [conjugatedSource3_formula, centralCylinder_eq]
  apply Prod.ext
  · rfl
  · exact (alphaOne_central (centralImage e p).2).symm

/-- Literal agreement on all three sides times the whole closed transverse
radius-two interval, with the same original embedding. -/
theorem torusHomeomorph3_central (e : embeddingNeighborhood3)
    (p : SideTriple × Metric.closedBall (0 : ℝ) 2) :
    torusHomeomorph3 e (productCover3 (inclusion3 (cubeTwoInFour3 p))) =
      productCover3 (e.val.val (cubeTwoInFour3 p)) := by
  have hq : -2 ≤ ((centralShort p).1 : ℝ) := (abs_le.mp (central_abs p)).1
  change torusHomeomorph3 e (shortProjection (centralShort p)) = _
  rw [torusHomeomorph3, relativeThreeSideCylinderTorusHomeomorph_on_cylinder,
    cylinderPasted_central conjugatedFamily3 injective_conjugatedFamily3
      (by norm_num : (1 / 100 : ℝ) ≤ 1 / 12) conjugatedFamily3_height_bound e _ hq]
  change circleProjection (((conjugatedSource3 (e, CylinderOrbitFibers.toLong (centralShort p))).2 : ℝ),
    ((conjugatedSource3 (e, CylinderOrbitFibers.toLong (centralShort p))).1,
      fun i : Fin 0 => Fin.elim0 i)) = _
  rw [conjugated_central]
  rfl

end EdwardsKirbyIndexThree
