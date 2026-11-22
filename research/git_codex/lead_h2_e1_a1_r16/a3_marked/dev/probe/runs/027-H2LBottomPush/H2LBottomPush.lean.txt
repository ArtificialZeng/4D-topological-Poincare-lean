import H2LCanonicalA2
import DifferentialGeometry.Topology.Manifold.InteriorChart

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport
open DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem extChart_first (x y : W U) :
    (extChartAt nativeModel x y).1 = chartAt Euclidean4 x.val.1 y.val.1 := by
  change (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) x.val y.val).1 = _
  rw [extChartAt_prod]
  rfl

theorem extChart_left_depth (x y : W U) (hx : level U x < 1) :
    shellNormal (extChartAt nativeModel x y) = level U y := by
  change (extChartAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) x.val y.val).2 0 = _
  rw [extChartAt_prod]
  change extChartAt (𝓡∂ 1) x.val.2 y.val.2 0 = _
  rw [extChartAt,Icc_chartedSpaceChartAt_of_le_top hx]
  change (y.val.2 : ℝ) - 0 = (y.val.2 : ℝ)
  exact sub_zero _

theorem extChart_left_source (x y : W U) (hx : level U x < 1) :
    y ∈ (extChartAt nativeModel x).source ↔
      y.val.1 ∈ (chartAt Euclidean4 x.val.1).source ∧ level U y < 1 := by
  rw [extChartAt_source]
  change y ∈ ((chartAt (ModelProd Euclidean4 (EuclideanHalfSpace 1)) x.val).subtypeRestr
    (show Nonempty (CappedBoundary.cappedOpen U) from ⟨x⟩)).source ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  change y.val ∈ ((chartAt Euclidean4 x.val.1).prod (chartAt (EuclideanHalfSpace 1) x.val.2)).source ↔ _
  rw [Icc_chartedSpaceChartAt_of_le_top hx]
  rfl

private theorem one_coord_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  exact h

/-- The exact affine bottom formula and its smooth inverse in the
ambient chart. Applied only in the lower branch of the fitted squeeze. -/
def bottomAffine (b : ℝ) : Diffeomorph shellEuclidean shellEuclidean ShellE ShellE ∞ where
  toFun z := (z.1,shellOne ((shellNormal z+b)/2))
  invFun z := (z.1,shellOne (2*shellNormal z-b))
  left_inv z := by
    refine Prod.ext rfl ?_
    apply one_coord_ext
    simp only [shellNormal_apply,shellOne_coord]
    ring
  right_inv z := by
    refine Prod.ext rfl ?_
    apply one_coord_ext
    simp only [shellNormal_apply,shellOne_coord]
    ring
  contMDiff_toFun := by
    exact (contDiff_fst.prodMk (shellOne.contDiff.comp
      ((shellNormal.contDiff.add contDiff_const).div_const _))).contMDiff
  contMDiff_invFun := by
    exact (contDiff_fst.prodMk (shellOne.contDiff.comp
      ((contDiff_const.mul shellNormal.contDiff).sub contDiff_const))).contMDiff

@[simp] theorem bottomAffine_normal (b : ℝ) (z : ShellE) :
    shellNormal (bottomAffine b z) = (shellNormal z+b)/2 := by
  change shellOne ((shellNormal z+b)/2) 0 = _
  simp

@[simp] theorem bottomAffine_symm_normal (b : ℝ) (z : ShellE) :
    shellNormal ((bottomAffine b).symm z) = 2*shellNormal z-b := by
  change shellOne (2*shellNormal z-b) 0 = _
  simp

theorem squeeze_bottom_branch {b t : ℝ} (hb : b ≤ 1/4) (ht : t ≤ b) :
    squeeze b (1-b) t = (t+b)/2 := by
  unfold squeeze
  rw [max_eq_right (by linarith : t ≤ (t+b)/2), min_eq_left (by linarith : (t+b)/2 ≤ ((t+b)/2+(1-b))/2)]

theorem bottom_image_depth {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
    (D : FittedPatches w i) (hfm : w.first i ≤ w.middle i)
    (x : w.Q i) (hx : level U x.val ≤ D.b) :
    level U (D.Qimage hfm x) = (level U x.val+D.b)/2 := by
  change level U (D.track (1,⟨x.val,forward_Q_in_whole i hfm x.property⟩)) = _
  rw [show D.track = compactTrack D.b_pos D.b_le D.cutoff_lo D.cutoff_lt from rfl,
    compactTrack_level]
  change (1-1)*level U x.val + (1:ℝ)*squeeze D.b (1-D.b) (level U x.val) = _
  rw [squeeze_bottom_branch D.b_le hx]
  ring

theorem bottom_image_depth_inverse {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
    (D : FittedPatches w i) (hfm : w.first i ≤ w.middle i)
    (x : w.Q i) (hx : level U (D.Qimage hfm x) < D.b) :
    level U x.val < D.b := by
  by_contra! h
  have hL := (squeeze_strict D.b (1-D.b)).monotone h
  have hfix : squeeze D.b (1-D.b) D.b = D.b := by
    rw [squeeze_bottom_branch D.b_le le_rfl]
    ring
  have he : level U (D.Qimage hfm x) = squeeze D.b (1-D.b) (level U x.val) := by
    change (1-1)*level U x.val + (1:ℝ)*squeeze D.b (1-D.b) (level U x.val) = _
    ring
  rw [hfix,← he] at hL
  exact (not_lt_of_ge hL) hx

theorem nativeInterior_of_strict_level (x : W U) (hx : level U x ∈ Ioo (0 : ℝ) 1) :
    nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).2
  intro hb
  have hb' : x ∈ cylinderBoundary U := by
    rw [cylinderBoundary,bottomFace,topFace,← CappedBoundary.boundary_eq_ends (E := Euclidean4)]
    exact hb
  have hd : 0 < physicalDepth x := mul_pos hx.1 (sub_pos.mpr hx.2)
  exact hd.ne' ((physicalDepth_zero_iff x).2 hb')

end Poincare4D.H2L
