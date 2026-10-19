/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the differential-geometry LICENSE.
Adapted from DifferentialGeometry/Topology/FundamentalGroup/CircleLoopGenerator.lean
and CircleDegree.lean in the isolated official-4.35 reference snapshot.
The exact source provenance and hashes are recorded in this directory's README.
-/
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle

/-! The explicit unit-speed circle loop has index one. This uses the
actual real covering and avoids any separate loop-power library premise. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkFundamentalGroup
open Set Topology ContinuousMap AddSubgroup
open DifferentialGeometry.Topology

def standardCircleLoop : Path (0 : loopCircle) 0 where
  toFun t:=((t:ℝ):loopCircle)
  continuous_toFun:=(AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val
  source':=rfl
  target':=AddCircle.coe_period (1:ℝ)

def realUnitPath : Path (0:ℝ) 1 where
  toFun t:=(t:ℝ)
  continuous_toFun:=continuous_subtype_val
  source':=rfl
  target':=rfl

theorem circleCovering : IsAddQuotientCoveringMap ((↑):ℝ→loopCircle) (zmultiples (1:ℝ)) := AddCircle.isAddQuotientCoveringMap_coe (1:ℝ)
def fiberZero : ((↑):ℝ→loopCircle) ⁻¹' {(0:loopCircle)} := ⟨0,rfl⟩
def fiberOne : ((↑):ℝ→loopCircle) ⁻¹' {(0:loopCircle)} := ⟨1,AddCircle.coe_period (1:ℝ)⟩

theorem monodromy_standardCircleLoop :
    circleCovering.isCoveringMap.monodromy ⟦standardCircleLoop⟧ fiberZero=fiberOne :=
  circleCovering.isCoveringMap.monodromy_eq_of_map_eq ⟦realUnitPath⟧ rfl

theorem standardCircleLoop_deck :
    circleCovering.fundamentalGroupToMulOpposite fiberZero
      (FundamentalGroup.fromPath ⟦standardCircleLoop⟧)=
      MulOpposite.op (Multiplicative.ofAdd (⟨1,mem_zmultiples (1:ℝ)⟩ : zmultiples (1:ℝ))) := by
  rw [IsAddQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_iff,
    monodromy_standardCircleLoop]
  simp only [MulOpposite.unop_op,fiberZero,fiberOne]
  exact add_zero (1:ℝ)

theorem standardCircleLoop_index :
    fundamentalGroupUnitAddCircleEquivInt (FundamentalGroup.fromPath ⟦standardCircleLoop⟧)=
      Multiplicative.ofAdd (1:ℤ) := by
  apply intEquivZMultiplesOne.toMultiplicative.injective
  change intEquivZMultiplesOne.toMultiplicative
    (intEquivZMultiplesOne.toMultiplicative.symm
      (circleCovering.fundamentalGroupToMulOpposite fiberZero
        (FundamentalGroup.fromPath ⟦standardCircleLoop⟧)).unop)=_
  rw [MulEquiv.apply_symm_apply,standardCircleLoop_deck]
  change Multiplicative.ofAdd (⟨1,mem_zmultiples (1:ℝ)⟩ : zmultiples (1:ℝ))=
    Multiplicative.ofAdd (intEquivZMultiplesOne (1:ℤ))
  exact congrArg Multiplicative.ofAdd (Subtype.ext (by change (1:ℝ)=((1:ℤ):ℝ); norm_num))
end Poincare4D.TwoKinkFundamentalGroup
