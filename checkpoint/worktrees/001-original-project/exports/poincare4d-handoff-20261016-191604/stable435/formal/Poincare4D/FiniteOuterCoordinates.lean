import Poincare4D.SolidTorusCoordinates
import Poincare4D.FiniteKinkCore

/-! Actual outer marking coordinates and closed-cell core fillings for every
finite kink count, including zero. No framing convention is asserted. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteOuterCoordinates
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteKinkPorts (outerRadius outerRadius_pos)
open BoundaryPhaseCoordinates

def circleCoordinate (n : ℕ) : sphere (0 : Plane) (outerRadius n) ≃ₜ loopCircle :=
  (((sphereScale (outerRadius n) (outerRadius_pos n)).symm.trans phaseCircleHomeomorph).trans
    (AddCircle.homeomorphCircle one_ne_zero).symm)

theorem circleCoordinate_symm_coe (n : ℕ) (z : loopCircle) :
    ((circleCoordinate n).symm z : Plane) =
      outerRadius n • ((AddCircle.homeomorphCircle one_ne_zero z : Circle) : Plane) := rfl

def torusCoordinates (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    FiniteKinkPorts.OuterTorus n ≃ₜ loopCircle × closedBall (0 : Plane) δ :=
  (circleCoordinate n).prodCongr (BoundaryTubeMarking.diskScale normalRadius δ (by norm_num) hδ)

theorem torusCoordinates_core (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (z : sphere (0 : Plane) (outerRadius n)) :
    torusCoordinates n δ hδ (z,GlobalPlumbingCore.normalZero) =
      (circleCoordinate n z,⟨0,by simp [hδ.le]⟩) := by
  refine Prod.ext rfl ?_
  exact BoundaryTubeMarking.diskScale_zero normalRadius δ (by norm_num) hδ

def sourceCell (n : ℕ) : ClosedCell 2 ≃ₜ FiniteKinkCore.SourceDisk n where
  toFun x := ⟨outerRadius n • Complex.orthonormalBasisOneI.repr.symm x.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (outerRadius_pos n), LinearIsometryEquiv.norm_map]
    exact (mul_le_mul_of_nonneg_left x.2 (outerRadius_pos n).le).trans_eq (mul_one _)⟩
  invFun x := ⟨Complex.orthonormalBasisOneI.repr ((outerRadius n)⁻¹ • (x : Plane)), by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (outerRadius_pos n))]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.2)
      (inv_pos.mpr (outerRadius_pos n)).le).trans_eq (inv_mul_cancel₀ (outerRadius_pos n).ne')⟩
  left_inv x := by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr
      ((outerRadius n)⁻¹ • (outerRadius n • Complex.orthonormalBasisOneI.repr.symm x.1)) = x.1
    rw [smul_smul, inv_mul_cancel₀ (outerRadius_pos n).ne', one_smul,
      LinearIsometryEquiv.apply_symm_apply]
  right_inv x := by
    apply Subtype.ext
    change outerRadius n • Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr ((outerRadius n)⁻¹ • (x : Plane))) = x
    rw [LinearIsometryEquiv.symm_apply_apply, smul_smul,
      mul_inv_cancel₀ (outerRadius_pos n).ne', one_smul]
  continuous_toFun :=
    ((Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val).const_smul (outerRadius n)).subtype_mk _
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp
      (continuous_subtype_val.const_smul (outerRadius n)⁻¹)).subtype_mk _

def boundaryParameter (n : ℕ) : C(CellBoundary 2,sphere (0 : Plane) (outerRadius n)) :=
  ⟨fun s => ⟨outerRadius n • Complex.orthonormalBasisOneI.repr.symm s.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (outerRadius_pos n), LinearIsometryEquiv.norm_map, s.2, mul_one]⟩,
    ((Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val).const_smul (outerRadius n)).subtype_mk _⟩

def attachingCoreParameter (n : ℕ) : C(CellBoundary 2,FiniteKinkPorts.OuterTorus n) :=
  ⟨fun s => (boundaryParameter n s,GlobalPlumbingCore.normalZero),
    (boundaryParameter n).continuous.prodMk continuous_const⟩

theorem boundaryCircleHomeomorph_apply (n : ℕ) (s : CellBoundary 2) :
    BoundaryTubeMarking.boundaryCircleHomeomorph s = circleCoordinate n (boundaryParameter n s) := by
  apply (circleCoordinate n).symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  rw [circleCoordinate_symm_coe]
  change outerRadius n • ((AddCircle.homeomorphCircle one_ne_zero
    ((ActualKinkLoop.complexCircleBoundary.symm.trans
      (AddCircle.homeomorphCircle one_ne_zero).symm) s) : Circle) : Plane) = _
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rfl

def coreDisk {n : ℕ} (sign : Fin n → Bool) : C(ClosedCell 2,FiniteKinkPlumbing.Space sign) :=
  (FiniteKinkCore.coreDisk sign).comp (sourceCell n)

theorem coreDisk_boundary {n : ℕ} (sign : Fin n → Bool) (s : CellBoundary 2) :
    coreDisk sign (cellBoundaryInclusion 2 s) =
      FiniteKinkPlumbing.outerMark sign (attachingCoreParameter n s) :=
  FiniteKinkCore.core_outerCircle sign (boundaryParameter n s)

end Poincare4D.FiniteOuterCoordinates
