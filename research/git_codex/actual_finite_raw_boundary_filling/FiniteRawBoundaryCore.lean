import RawBoundaryCoreFilling

/-! Original finite-kink boundary cores, with the actual outer marking for
every finite kink count, including zero. CP1 is reused only as local geometry. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFiniteRawBoundaryFilling
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval FramingInvariant
open ActualRawCorrectedTraceBridge (rawOuter_mem_boundary)

abbrev RawSpace {n : ℕ} (s : Fin n → Bool) := FiniteKinkPlumbing.Space s
abbrev RawBoundary {n : ℕ} (s : Fin n → Bool) := FiniteKinkBoundary.BoundarySpace s

def diskBoundary (n : ℕ) : C(loopCircle,FiniteKinkCore.SourceDisk n) :=
  ⟨fun θ => ⟨((FiniteOuterCoordinates.circleCoordinate n).symm θ : Plane),
      sphere_subset_closedBall ((FiniteOuterCoordinates.circleCoordinate n).symm θ).property⟩,
    (continuous_subtype_val.comp (FiniteOuterCoordinates.circleCoordinate n).symm.continuous).subtype_mk _⟩

/-- This is exactly the original zero-normal outer marking, for all n. -/
def boundaryCore {n : ℕ} (s : Fin n → Bool) : C(loopCircle,RawBoundary s) :=
  ⟨fun θ => ⟨FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ,GlobalPlumbingCore.normalZero),
    rawOuter_mem_boundary _ _⟩,
    ((FiniteKinkPlumbing.isClosedEmbedding_outerMark s).continuous.comp
      ((FiniteOuterCoordinates.circleCoordinate n).symm.continuous.prodMk continuous_const)).subtype_mk _⟩

theorem boundaryCore_original {n : ℕ} (s : Fin n → Bool) (θ : loopCircle) :
    (boundaryCore s θ : RawSpace s) = FiniteKinkPlumbing.outerMark s
      ((FiniteOuterCoordinates.circleCoordinate n).symm θ,GlobalPlumbingCore.normalZero) := rfl

def boundaryCoreClass {n : ℕ} (s : Fin n → Bool) :
    FundamentalGroup (RawBoundary s) (boundaryCore s 0) :=
  FundamentalGroup.fromPath ⟦baseCircleLoop.map (boundaryCore s).continuous⟧

def BoundaryCoreNullHomologous {n : ℕ} (s : Fin n → Bool) : Prop :=
  Abelianization.of (boundaryCoreClass s) = 1

def diskLoop (n : ℕ) : Path (diskBoundary n 0) (diskBoundary n 0) :=
  baseCircleLoop.map (diskBoundary n).continuous

/-- Actual based straight-line contraction in the original source disk. -/
def diskLoopContraction (n : ℕ) : (diskLoop n).Homotopy (Path.refl (diskBoundary n 0)) where
  toFun p := ⟨(1-(p.1:ℝ)) • (diskLoop n p.2 : Plane) +
    (p.1:ℝ) • (diskBoundary n 0 : Plane),by
    rw [mem_closedBall_zero_iff]
    have hy := mem_closedBall_zero_iff.mp (diskLoop n p.2).property
    have hz := mem_closedBall_zero_iff.mp (diskBoundary n 0).property
    have ht := p.1.property
    calc
      _ ≤ ‖(1-(p.1:ℝ)) • (diskLoop n p.2 : Plane)‖ +
          ‖(p.1:ℝ) • (diskBoundary n 0 : Plane)‖ := norm_add_le _ _
      _ = (1-(p.1:ℝ))*‖(diskLoop n p.2 : Plane)‖ +
          (p.1:ℝ)*‖(diskBoundary n 0 : Plane)‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _ ≤ (1-(p.1:ℝ))*FiniteKinkPorts.outerRadius n +
          (p.1:ℝ)*FiniteKinkPorts.outerRadius n :=
        add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hz ht.1)
      _ = _ := by ring⟩
  continuous_toFun := by fun_prop
  map_zero_left _ := by apply Subtype.ext; simp
  map_one_left _ := by apply Subtype.ext; simp
  prop' t u hu := by
    rcases hu with rfl | rfl
    · apply Subtype.ext
      change (1-(t:ℝ)) • (diskLoop n 0 : Plane) + (t:ℝ) • (diskBoundary n 0 : Plane) =
        (diskLoop n 0 : Plane)
      rw [(diskLoop n).source,←add_smul]
      simp
    · apply Subtype.ext
      change (1-(t:ℝ)) • (diskLoop n 1 : Plane) + (t:ℝ) • (diskBoundary n 0 : Plane) =
        (diskLoop n 1 : Plane)
      rw [(diskLoop n).target,←add_smul]
      simp

end Poincare4D.ActualFiniteRawBoundaryFilling
