/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The based circle generator proof is a scoped copy of the corresponding
declarations in CircleLoopGenerator, whose object is absent from the pinned environment.
-/
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
open scoped ContinuousMap
namespace Poincare4D.B7RoofCover

open DifferentialGeometry.Topology (loopCircle)

open AddSubgroup Set

noncomputable def circleGeneratorPath : Path (0 : loopCircle) (0 : loopCircle) where
  toFun t := ((t : ℝ) : loopCircle)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := rfl
  target' := AddCircle.coe_period (1 : ℝ)

theorem circleGeneratorPath_apply (t : unitInterval) :
    circleGeneratorPath t = ((t : ℝ) : loopCircle) := rfl

noncomputable def unitRealPath : Path (0 : ℝ) (1 : ℝ) where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

theorem circleQuotientCovering :
    IsAddQuotientCoveringMap ((↑) : ℝ → loopCircle) (zmultiples (1 : ℝ)) :=
  AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)

def circleFiberZero : ((↑) : ℝ → loopCircle) ⁻¹' {(0 : loopCircle)} := ⟨0, rfl⟩

def circleFiberOne : ((↑) : ℝ → loopCircle) ⁻¹' {(0 : loopCircle)} :=
  ⟨1, AddCircle.coe_period (1 : ℝ)⟩

theorem monodromy_circleGeneratorPath :
    circleQuotientCovering.isCoveringMap.monodromy
        (Path.Homotopic.Quotient.mk circleGeneratorPath) circleFiberZero = circleFiberOne := by
  refine circleQuotientCovering.isCoveringMap.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk unitRealPath) ?_
  rfl

theorem fundamentalGroupToMulOpposite_circleGeneratorPath :
    circleQuotientCovering.fundamentalGroupToMulOpposite circleFiberZero
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath)) =
      MulOpposite.op (Multiplicative.ofAdd (⟨1, mem_zmultiples (1 : ℝ)⟩ : zmultiples (1 : ℝ))) := by
  rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_iff,
    monodromy_circleGeneratorPath]
  simp only [MulOpposite.unop_op, circleFiberZero, circleFiberOne]
  exact add_zero (1 : ℝ)

theorem exists_zpow_fundamentalGroup_loopCircle (a : FundamentalGroup loopCircle 0) :
    ∃ k : ℤ,
      a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath) ^ k := by
  set s : FundamentalGroup loopCircle 0 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath) with hs
  set φ := circleQuotientCovering.fundamentalGroupToMulOpposite circleFiberZero with hφ
  obtain ⟨x, hx⟩ := (φ a).unop.toAdd.2
  refine ⟨x, circleQuotientCovering.fundamentalGroupToMulOpposite_injective circleFiberZero ?_⟩
  rw [map_zpow, hs, fundamentalGroupToMulOpposite_circleGeneratorPath, ← MulOpposite.op_zpow,
    ← ofAdd_zsmul]
  refine MulOpposite.unop_injective (Subtype.ext ?_)
  change ((Multiplicative.toAdd (MulOpposite.unop (φ a)) : zmultiples (1 : ℝ)) : ℝ) =
    ((x • (⟨1, mem_zmultiples (1 : ℝ)⟩ : zmultiples (1 : ℝ)) : zmultiples (1 : ℝ)) : ℝ)
  rw [← hx]
  simp

end Poincare4D.B7RoofCover
