import B2SLocalStatements
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.B2S.DiskHalfSpace

abbrev Coordinates := EuclideanSpace ℝ (Fin 4)
abbrev Half := EuclideanHalfSpace 4
abbrev J := 𝓡∂ 4

private def coordinates : E4 ≃L[ℝ] Coordinates :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin])

private def changeDepth (f : ℝ → ℝ) (z : Coordinates) : Coordinates :=
  z + (f (z 0) - z 0) • EuclideanSpace.single 0 1

@[simp] private theorem changeDepth_zero (f : ℝ → ℝ) (z : Coordinates) :
    changeDepth f z 0 = f (z 0) := by
  simp [changeDepth]

private theorem changeDepth_other (f : ℝ → ℝ) (z : Coordinates) {i : Fin 4} (hi : i ≠ 0) :
    changeDepth f z i = z i := by
  simp [changeDepth,hi]

private theorem changeDepth_smoothAt {f : ℝ → ℝ} {z : Coordinates}
    (hf : ContDiffAt ℝ ∞ f (z 0)) : ContDiffAt ℝ ∞ (changeDepth f) z := by
  have h0 : ContDiffAt ℝ ∞ (fun x : Coordinates => x 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
  exact contDiffAt_id.add (((hf.comp z h0).sub h0).smul contDiffAt_const)

/-- Positive depth in the very half-space used by the controlled theorem. -/
def positiveDepth : Set Half := {p | 0 < J p 0}

theorem positiveDepth_open : IsOpen positiveDepth := by
  exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp J.continuous)

theorem positiveDepth_interior {p : Half} (hp : p ∈ positiveDepth) : J.IsInteriorPoint p := by
  have h : 0 < J p 0 := hp
  simpa [ModelWithCorners.IsInteriorPoint, extChartAt, chartAt_self_eq,
    interior_range_modelWithCornersEuclideanHalfSpace] using h

private theorem exp_depth_in_range (z : E4) :
    changeDepth Real.exp (coordinates z) ∈ range J := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  change 0 ≤ changeDepth Real.exp (coordinates z) 0
  rw [changeDepth_zero]
  exact (Real.exp_pos _).le

/-- Global exponential push from the Euclidean disk target into positive depth. -/
def push (z : E4) : Half := J.symm (changeDepth Real.exp (coordinates z))

/-- The inverse on positive depth, defined on the whole half-space. -/
def pull (p : Half) : E4 := coordinates.symm (changeDepth Real.log (J p))

private theorem push_coordinates (z : E4) : J (push z) = changeDepth Real.exp (coordinates z) :=
  J.right_inv (exp_depth_in_range z)

theorem push_positive (z : E4) : push z ∈ positiveDepth := by
  change 0 < J (push z) 0
  rw [push_coordinates,changeDepth_zero]
  exact Real.exp_pos _

theorem pull_push (z : E4) : pull (push z) = z := by
  unfold pull
  rw [push_coordinates, ← coordinates.symm_apply_apply z]
  congr 1
  ext i
  by_cases hi : i = 0
  · subst i
    simp only [changeDepth_zero,Real.log_exp,ContinuousLinearEquiv.apply_symm_apply]
  · rw [changeDepth_other _ _ hi, changeDepth_other _ _ hi]
    simp

theorem push_pull {p : Half} (hp : p ∈ positiveDepth) : push (pull p) = p := by
  have h : 0 < J p 0 := hp
  apply J.injective
  rw [push_coordinates]
  unfold pull
  rw [coordinates.apply_symm_apply]
  ext i
  by_cases hi : i = 0
  · subst i
    simp only [changeDepth_zero, Real.exp_log h]
  · rw [changeDepth_other _ _ hi, changeDepth_other _ _ hi]

theorem push_smooth : ContMDiff 𝓘(ℝ,E4) J ∞ push := by
  have hdepth : ContDiff ℝ ∞ (changeDepth Real.exp) :=
    contDiff_iff_contDiffAt.mpr (fun z => changeDepth_smoothAt (z := z) Real.contDiff_exp.contDiffAt)
  have hmap : ContMDiff 𝓘(ℝ,E4) 𝓘(ℝ,Coordinates) ∞ (changeDepth Real.exp ∘ coordinates) :=
    (hdepth.comp coordinates.contDiff).contMDiff
  exact contMDiffOn_univ.mp (J.contMDiffOn_symm.comp hmap.contMDiffOn
    (fun z _ => exp_depth_in_range z))

theorem pull_smoothAt {p : Half} (hp : p ∈ positiveDepth) :
    ContMDiffAt J 𝓘(ℝ,E4) ∞ pull p := by
  have h : 0 < J p 0 := hp
  have hlog : ContDiffAt ℝ ∞ (changeDepth Real.log) (J p) :=
    changeDepth_smoothAt (Real.contDiffAt_log.mpr h.ne')
  have houter : ContDiffAt ℝ ∞ (coordinates.symm ∘ changeDepth Real.log) (J p) :=
    coordinates.symm.contDiff.contDiffAt.comp _ hlog
  exact houter.contMDiffAt.comp p J.contMDiff.contMDiffAt

end Poincare4D.B2S.DiskHalfSpace
