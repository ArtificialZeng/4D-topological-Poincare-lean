import Poincare4D.CircleGeneratorIndex
import Poincare4D.PuncturedNormalWinding
import DifferentialGeometry.Topology.LocalDegree.FiniteHomotopy
import DifferentialGeometry.Topology.LocalDegree.Determinant

/-! Small executable normalization probes. These do not assert a
ball-degree/winding theorem or a preferred-longitude comparison. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.NormalDegreeWindingProbe
open DifferentialGeometry.Topology TwoKinkFundamentalGroup

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem native_winding_standardCircleLoop :
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦standardCircleLoop⟧) = 1 := by
  have he : standardCircleLoop = AddCircle.zsmulLoop (1 : ℝ) 0 1 := by
    ext t
    change ((t : ℝ) : loopCircle) =
      (((1 : ℤ) • ((t : ℝ) * 1) + 0 : ℝ) : loopCircle)
    simp
  rw [he]
  exact AddCircle.windingNumber_zsmulLoop 0 1

theorem nativeWinding_eq_legacy (a : FundamentalGroup loopCircle 0) :
    AddCircle.windingNumber a = (fundamentalGroupUnitAddCircleEquivInt a).toAdd := by
  let g := FundamentalGroup.fromPath ⟦standardCircleLoop⟧
  let k := (fundamentalGroupUnitAddCircleEquivInt a).toAdd
  have hg : fundamentalGroupUnitAddCircleEquivInt g = Multiplicative.ofAdd (1 : ℤ) :=
    standardCircleLoop_index
  have ha : a = g ^ k := by
    apply fundamentalGroupUnitAddCircleEquivInt.injective
    rw [map_zpow, hg, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    rfl
  have hn : AddCircle.windingNumberIso (0 : loopCircle) g = Multiplicative.ofAdd (1 : ℤ) := by
    apply Multiplicative.toAdd.injective
    exact native_winding_standardCircleLoop
  rw [ha]
  change (AddCircle.windingNumberIso (0 : loopCircle) (g ^ k)).toAdd =
    (fundamentalGroupUnitAddCircleEquivInt (g ^ k)).toAdd
  have he : AddCircle.windingNumberIso (0 : loopCircle) (g ^ k) =
      fundamentalGroupUnitAddCircleEquivInt (g ^ k) := by
    rw [map_zpow, map_zpow, hn, hg]
  exact congrArg Multiplicative.toAdd he

#check AddCircle.windingNumber_eq_div
#check DifferentialGeometry.Homology.closedBallBoundaryHomologyIso
#check DifferentialGeometry.Homology.relativeReducedConnectingIso_naturality
#check DifferentialGeometry.LocalDegree.euclideanBallDegree
#check DifferentialGeometry.LocalDegree.euclideanBallDegree_eq_finsum_localDegrees
#check FramingInvariant.normalWinding
#check FramingInvariant.normalWinding_rotation

#print axioms native_winding_standardCircleLoop
#print axioms nativeWinding_eq_legacy

end Poincare4D.NormalDegreeWindingProbe
