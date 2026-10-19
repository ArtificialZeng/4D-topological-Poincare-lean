import Poincare4D.GlobalPlumbingCore
import Poincare4D.KinkyGeneratorFilling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
The actual global singular disk, with its exact outer marking, supplies a
child core filling in any actual adjunction of the marked compact space.
The disk parametrization and boundary identity are constructed here; no
filling, nullhomotopy or framing condition is an input.
-/

noncomputable section

namespace Poincare4D.GlobalPlumbingFilling

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingCore

/-- The actual radius-three complex disk in ordinary closed-cell coordinates. -/
def sourceCell : ClosedCell 2 ≃ₜ SourceDisk where
  toFun x := ⟨(3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm x.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      LinearIsometryEquiv.norm_map]
    have hx := x.2
    linarith⟩
  invFun x := ⟨Complex.orthonormalBasisOneI.repr ((1 / 3 : ℝ) • (x : Plane)), by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have hx := mem_closedBall_zero_iff.mp x.2
    linarith⟩
  left_inv x := by
    apply Subtype.ext
    change Complex.orthonormalBasisOneI.repr
      ((1 / 3 : ℝ) • ((3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm x.1)) = x.1
    rw [smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul,
      LinearIsometryEquiv.apply_symm_apply]
  right_inv x := by
    apply Subtype.ext
    change (3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm
      (Complex.orthonormalBasisOneI.repr ((1 / 3 : ℝ) • (x : Plane))) = x
    rw [LinearIsometryEquiv.symm_apply_apply, smul_smul]
    norm_num
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      continuous_subtype_val).const_smul (3 : ℝ)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Complex.orthonormalBasisOneI.repr.continuous.comp
      (continuous_subtype_val.const_smul (1 / 3 : ℝ))

def boundaryParameter : C(CellBoundary 2, sphere (0 : Plane) 3) :=
  ⟨fun s => ⟨(3 : ℝ) • Complex.orthonormalBasisOneI.repr.symm s.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), LinearIsometryEquiv.norm_map, s.2]
    norm_num⟩,
    by
      apply Continuous.subtype_mk
      exact (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
        continuous_subtype_val).const_smul (3 : ℝ)⟩

def attachingCoreParameter : C(CellBoundary 2, OuterTorus) :=
  ⟨fun s => (boundaryParameter s, normalZero),
    boundaryParameter.continuous.prodMk continuous_const⟩

/-- The core is the actual global disk, rather than an ordinary embedded disk. -/
def coreDisk (negative : Bool) : C(ClosedCell 2, Space negative) :=
  ⟨core negative ∘ sourceCell, (continuous_core negative).comp sourceCell.continuous⟩

theorem coreDisk_boundary (negative : Bool) (s : CellBoundary 2) :
    coreDisk negative (cellBoundaryInclusion 2 s) =
      outerMark negative (attachingCoreParameter s) :=
  core_outerCircle negative (boundaryParameter s)

/-- Actual composition of the global child core with the actual quotient map. -/
def attachedCoreFilling {X : Type*} [TopologicalSpace X] (negative : Bool)
    (φ : C(OuterTorus, X)) :
    C(ClosedCell 2, AdjunctionSpace (outerMark negative) φ) :=
  KinkyGeneratorFilling.adjunctionCoreFilling (outerMark negative) φ (coreDisk negative)

theorem attachedCoreFilling_boundary {X : Type*} [TopologicalSpace X]
    (negative : Bool) (φ : C(OuterTorus, X)) (s : CellBoundary 2) :
    attachedCoreFilling negative φ (cellBoundaryInclusion 2 s) =
      adjunctionLower φ (φ (attachingCoreParameter s)) :=
  KinkyGeneratorFilling.adjunctionCoreFilling_boundary (outerMark negative) φ
    (coreDisk negative) attachingCoreParameter (coreDisk_boundary negative) s

theorem attachedCore_nullhomotopic {X : Type*} [TopologicalSpace X]
    (negative : Bool) (φ : C(OuterTorus, X)) :
    (KinkyGeneratorFilling.attachedBoundary (outerMark negative) φ
      attachingCoreParameter).Nullhomotopic :=
  KinkyGeneratorFilling.attachedBoundary_nullhomotopic (outerMark negative) φ
    (coreDisk negative) attachingCoreParameter (coreDisk_boundary negative)

theorem attachment_kills_core_classes {X : Type*} [TopologicalSpace X]
    (negative : Bool) (φ : C(OuterTorus, X)) (s : CellBoundary 2)
    (g : FundamentalGroup (CellBoundary 2) s) :
    FundamentalGroup.map
      (⟨adjunctionLower (i := outerMark negative) φ,
        continuous_adjunctionLower (outerMark negative) φ⟩ :
        C(X, AdjunctionSpace (outerMark negative) φ)) (φ (attachingCoreParameter s))
      (FundamentalGroup.map (φ.comp attachingCoreParameter) s g) = 1 :=
  KinkyGeneratorFilling.adjunction_kills_attaching_core_class (outerMark negative) φ
    (coreDisk negative) attachingCoreParameter (coreDisk_boundary negative) s g

end Poincare4D.GlobalPlumbingFilling
