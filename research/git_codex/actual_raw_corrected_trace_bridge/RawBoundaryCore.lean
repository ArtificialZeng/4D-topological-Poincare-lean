import RawCorrectedOneKinkCalculation
import Poincare4D.FiniteKinkBoundaryAtlas
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Abelianization.Defs

/-! Actual original boundary core and its actual disk filling in the raw
quotient. The unresolved boundary homology goal is kept separate. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualRawCorrectedTraceBridge
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FramingInvariant
open unitInterval

abbrev OneSign (s : Bool) := fun _ : Fin 1 => s
abbrev RawSpace (s : Bool) := FiniteKinkPlumbing.Space (OneSign s)
abbrev RawBoundary (s : Bool) := FiniteKinkBoundary.BoundarySpace (OneSign s)

theorem rawOuter_mem_boundary {n : ℕ} (s : Fin n → Bool)
    (a : FiniteKinkPorts.OuterTorus n) :
    FiniteKinkPlumbing.outerMark s a ∈ FiniteKinkBoundary.boundarySet s := by
  change FiniteKinkPlumbing.outsideInclusion s (FiniteKinkPorts.outerMark a) ∈ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
  exact Or.inl (mem_sphere_zero_iff_norm.mp a.1.property)

def diskBoundary : C(loopCircle, FiniteKinkCore.SourceDisk 1) :=
  ⟨fun θ => ⟨((FiniteOuterCoordinates.circleCoordinate 1).symm θ : Plane),
      sphere_subset_closedBall ((FiniteOuterCoordinates.circleCoordinate 1).symm θ).property⟩,
    (continuous_subtype_val.comp (FiniteOuterCoordinates.circleCoordinate 1).symm.continuous).subtype_mk _⟩

/-- This is the ORIGINAL outer zero-normal attaching core, not a new spine. -/
def boundaryCore (s : Bool) : C(loopCircle, RawBoundary s) :=
  ⟨fun θ => ⟨FiniteKinkCore.coreDisk (OneSign s) (diskBoundary θ), by
      dsimp only [diskBoundary, ContinuousMap.coe_mk]
      rw [FiniteKinkCore.core_outerCircle]
      exact rawOuter_mem_boundary _ _⟩,
    ((FiniteKinkCore.coreDisk (OneSign s)).continuous.comp diskBoundary.continuous).subtype_mk _⟩

theorem boundaryCore_original (s : Bool) (θ : loopCircle) :
    (boundaryCore s θ : RawSpace s) = FiniteKinkPlumbing.outerMark (OneSign s)
      ((FiniteOuterCoordinates.circleCoordinate 1).symm θ, GlobalPlumbingCore.normalZero) :=
  FiniteKinkCore.core_outerCircle _ _

def boundaryInclusion (s : Bool) : C(RawBoundary s, RawSpace s) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def diskLoop : Path (diskBoundary 0) (diskBoundary 0) := baseCircleLoop.map diskBoundary.continuous

/-- Explicit contraction in the original closed source disk, fixing its basepoint. -/
def diskLoopContraction : diskLoop.Homotopy (Path.refl (diskBoundary 0)) where
  toFun p := ⟨(1-(p.1 : ℝ)) • (diskLoop p.2 : Plane) +
    (p.1 : ℝ) • (diskBoundary 0 : Plane), by
    rw [mem_closedBall_zero_iff]
    have hy := mem_closedBall_zero_iff.mp (diskLoop p.2).property
    have hz := mem_closedBall_zero_iff.mp (diskBoundary 0).property
    have ht := p.1.property
    calc
      _ ≤ ‖(1-(p.1 : ℝ)) • (diskLoop p.2 : Plane)‖ +
          ‖(p.1 : ℝ) • (diskBoundary 0 : Plane)‖ := norm_add_le _ _
      _ = (1-(p.1 : ℝ)) * ‖(diskLoop p.2 : Plane)‖ +
          (p.1 : ℝ) * ‖(diskBoundary 0 : Plane)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ ≤ (1-(p.1 : ℝ)) * FiniteKinkPorts.outerRadius 1 +
          (p.1 : ℝ) * FiniteKinkPorts.outerRadius 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hz ht.1)
      _ = _ := by ring⟩
  continuous_toFun := by fun_prop
  map_zero_left _ := by apply Subtype.ext; simp
  map_one_left _ := by apply Subtype.ext; simp
  prop' t u hu := by
    rcases hu with rfl | rfl
    · apply Subtype.ext
      change (1-(t : ℝ)) • (diskLoop 0 : Plane) + (t : ℝ) • (diskBoundary 0 : Plane) =
        (diskLoop 0 : Plane)
      rw [diskLoop.source]
      rw [← add_smul]
      simp
    · apply Subtype.ext
      change (1-(t : ℝ)) • (diskLoop 1 : Plane) + (t : ℝ) • (diskBoundary 0 : Plane) =
        (diskLoop 1 : Plane)
      rw [diskLoop.target]
      rw [← add_smul]
      simp

/-- The same ORIGINAL attaching core loop is nullhomotopic in the raw W. -/
theorem boundaryCore_null_in_raw (s : Bool) :
    ((baseCircleLoop.map (boundaryCore s).continuous).map (boundaryInclusion s).continuous).Homotopic
      (Path.refl (boundaryInclusion s (boundaryCore s 0))) :=
  ⟨diskLoopContraction.map (FiniteKinkCore.coreDisk (OneSign s))⟩

def boundaryCoreClass (s : Bool) : FundamentalGroup (RawBoundary s) (boundaryCore s 0) :=
  FundamentalGroup.fromPath ⟦baseCircleLoop.map (boundaryCore s).continuous⟧

theorem boundaryCoreClass_image (s : Bool) :
    FundamentalGroup.map (boundaryInclusion s) (boundaryCore s 0) (boundaryCoreClass s) = 1 := by
  change FundamentalGroup.fromPath
    ⟦(baseCircleLoop.map (boundaryCore s).continuous).map (boundaryInclusion s).continuous⟧ =
      FundamentalGroup.fromPath ⟦Path.refl (boundaryInclusion s (boundaryCore s 0))⟧
  exact congrArg FundamentalGroup.fromPath (Quotient.sound (boundaryCore_null_in_raw s))

/-- EXACT remaining local homology goal: this actual boundary longitude class
is zero in H1=pi1 abelianization. No instance/proof is supplied here. -/
def BoundaryCoreNullHomologous (s : Bool) : Prop :=
  Abelianization.of (boundaryCoreClass s) = 1

/-- A sufficient stronger actual boundary-inclusion goal; no assertion of it. -/
def BoundaryAbelianizationInjective (s : Bool) : Prop :=
  Function.Injective (Abelianization.map
    (FundamentalGroup.map (boundaryInclusion s) (boundaryCore s 0)))

theorem boundaryCoreNullHomologous_of_injective (s : Bool)
    (hi : BoundaryAbelianizationInjective s) : BoundaryCoreNullHomologous s := by
  apply hi
  rw [Abelianization.map_of, boundaryCoreClass_image, map_one, map_one]

end Poincare4D.ActualRawCorrectedTraceBridge
