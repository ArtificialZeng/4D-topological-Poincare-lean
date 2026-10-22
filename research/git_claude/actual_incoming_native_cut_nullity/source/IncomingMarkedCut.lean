import IncomingWGenerator
import IncomingNativeCutReduction

/-!
# CL-ACTUAL-INCOMING-NATIVE-CUT-NULLITY, part C: the ORIGINAL pure marked cut contracts in `ieSet`

On the whole ORIGINAL inner torus `ieTor` in `ieSet`:
- the signed child line `(-ε, 1)` is null (actual `interiorChildLineNullity_holds`, old `saSet` included in
  `ieSet`);
- the w-line `(0, 1)` is null (`ieWLoop_null_base`, translated along the same torus);
- so the `(1, 0)` line is null (`zLoop_null_of_line`, Bool-derived `ε = epsZ`, `epsZ_mul_self`).
The literal complex `Circle` parameter is reached through the true `phaseCoordinate` homeomorphism; `β` and both
original angles are kept pointwise. This proves `actualIncomingMarkedCutNullityTarget`; the checked reduction
`native_cut_of_marked_cut` then gives `actualIncomingNativeCutNullityTarget`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualIncomingNativeCutNextSpec

open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteOuterTorusTwist (phaseCoordinate)
open ThreeStageMeridian
open ThreeStageSmoothAtlas (saSet saVal)
open ThreeStageSmoothAtlas.Incoming (ieSet fVal)

section Cut

variable (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1)
  (j : Fin (T.kinkCount 1 v))

include hT in
/-- The w-lines of the ORIGINAL inner torus are null in `ieSet`, at every base. -/
theorem ieWLoop_null (α β : Circle) : (lineLoop (ieTor T v j) α β 0 1).Nullhomotopic :=
  nullhomotopic_of_homotopic (lineLoop_homotopic _ α β DistinguishedTorus.iCirc 1 0 1)
    (ieWLoop_null_base T v j hT)

include hT in
/-- The actual signed child line `(-ε, 1)` of the ORIGINAL inner torus, included in `ieSet`. -/
theorem ieChildLine_null (α β : Circle) :
    (lineLoop (ieTor T v j) α β (-epsZ (T.sign 1 v j)) 1).Nullhomotopic := by
  obtain ⟨H, h0, h1⟩ :=
    ActualCassonMarkedNullityNextSpec.interiorChildLineNullity_holds T hT v j α β 1 (Or.inl rfl)
  let H' := (saIncl T v).comp H
  refine ⟨H' (1, 0), ⟨{ toContinuousMap := H', map_zero_left := fun θ => ?_, map_one_left := fun θ => ?_ }⟩⟩
  · apply Subtype.ext; apply Subtype.ext
    change saVal T v (H (0, θ)) =
      fVal T v (ieTor T v j (α * phaseCoordinate θ ^ (-epsZ (T.sign 1 v j)), β * phaseCoordinate θ ^ (1 : ℤ)))
    rw [h0, ieTor_val, mul_one]
  · exact congrArg (saIncl T v) (h1 θ)

include hT in
/-- The `(1, 0)` lines of the ORIGINAL inner torus are null in `ieSet`. -/
theorem ieZLoop_null (α β : Circle) : (lineLoop (ieTor T v j) α β 1 0).Nullhomotopic :=
  DistinguishedTorus.zLoop_null_of_line (ieTor T v j) α β (epsZ (T.sign 1 v j)) (epsZ_mul_self _)
    (ieChildLine_null T hT v j α β) (ieWLoop_null T hT v j α β)

end Cut

/-- **Target 1.** The ORIGINAL pure marked cut contracts in the SAME `ieSet`, with literal quotient values. -/
theorem actualIncomingMarkedCutNullity_holds : actualIncomingMarkedCutNullityTarget := by
  intro T hT v j β
  obtain ⟨y, ⟨H⟩⟩ := (ieZLoop_null T hT v j 1 β).comp_left
    (⟨phaseCoordinate.symm, phaseCoordinate.symm.continuous⟩ : C(Circle, loopCircle))
  refine ⟨H.toContinuousMap, fun z => ?_, fun z => ?_⟩
  · change fVal T v (H (0, z)) = _
    rw [ContinuousMap.Homotopy.apply_zero]
    change fVal T v (ieTor T v j (1 * phaseCoordinate (phaseCoordinate.symm z) ^ (1 : ℤ),
      β * phaseCoordinate (phaseCoordinate.symm z) ^ (0 : ℤ))) = _
    rw [Homeomorph.apply_symm_apply, zpow_one, one_mul, zpow_zero, mul_one, ieTor_val]
  · change H (1, z) = H (1, 1)
    rw [ContinuousMap.Homotopy.apply_one, ContinuousMap.Homotopy.apply_one]
    rfl

/-- **Target 2.** The native cut on the SAME `ieFamily` atlas and `ieMarkedChart`, by the checked reduction. -/
theorem actualIncomingNativeCutNullity_holds : actualIncomingNativeCutNullityTarget :=
  native_cut_of_marked_cut actualIncomingMarkedCutNullity_holds

#print axioms actualIncomingMarkedCutNullity_holds
#print axioms actualIncomingNativeCutNullity_holds

end Poincare4D.ActualIncomingNativeCutNextSpec
