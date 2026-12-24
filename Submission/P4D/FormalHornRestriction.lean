import Submission.P4D.Port436
import Submission.P4D.NativeFormalHornRestriction
import Submission.P4D.LocalGermRestrictionLifting

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The actual formal restriction lifting on the SAME coordinate simplices
and horns used by the regular/formal simplicial germ objects. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms
open LashofLocalGermRestriction

namespace LashofFormalHornRestriction

/-- The existing native-simplex/coordinate-simplex homeomorphism. -/
def simplexCoordinateHomeomorph (m : ℕ) :
    HornSpatial.Simplex (m+1) ≃ₜ LashofSimplexHornPair.Simplex m :=
  Convexity.StdSimplex.coordinateHomeomorph ℝ (Fin (m+2))

/-- Its literal restriction is a homeomorphism of the WHOLE actual horns. -/
def hornCoordinateHomeomorph (m : ℕ) (i : Fin (m+2)) :
    HornSpatial.horn i ≃ₜ LashofSimplexHornPair.horn m i where
  toFun z := ⟨simplexCoordinateHomeomorph m z.val,z.property⟩
  invFun z := ⟨(simplexCoordinateHomeomorph m).symm z.val,by
    have h : simplexCoordinateHomeomorph m ((simplexCoordinateHomeomorph m).symm z.val) ∈
        LashofSimplexHornPair.horn m i := by
      rw [Homeomorph.apply_symm_apply]
      exact z.property
    exact h⟩
  left_inv z := by apply Subtype.ext; exact (simplexCoordinateHomeomorph m).symm_apply_apply z.val
  right_inv z := by apply Subtype.ext; exact (simplexCoordinateHomeomorph m).apply_symm_apply z.val
  continuous_toFun := ((simplexCoordinateHomeomorph m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((simplexCoordinateHomeomorph m).symm.continuous.comp continuous_subtype_val).subtype_mk _

variable {E M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] [TopologicalSpace.MetrizableSpace M]
  {X K : Set M}

/-- Compatible whole-horn formal data near K and full-simplex formal data
near closed X extend simultaneously, in the original ambient tangent bundle.
K is arbitrary; no realization, desired filler or global representative is input. -/
theorem exists_horn_extension (m : ℕ) (i : Fin (m+2))
    (hXK : X ⊆ K) (hXclosed : IsClosed X)
    (G : FormalGerm (E := E) (LashofSimplexHornPair.horn m i) M Q K)
    (b : FormalGerm (E := E) (LashofSimplexHornPair.Simplex m) M Q X)
    (hcompat : restrict hXK G = reparam b (hornInclusion m i)) :
    ∃ F : FormalGerm (E := E) (LashofSimplexHornPair.Simplex m) M Q K,
      reparam F (hornInclusion m i) = G ∧ restrict hXK F = b := by
  let e := simplexCoordinateHomeomorph m
  let h := hornCoordinateHomeomorph m i
  let en : C(HornSpatial.Simplex (m+1),LashofSimplexHornPair.Simplex m) := ⟨e,e.continuous⟩
  let ei : C(LashofSimplexHornPair.Simplex m,HornSpatial.Simplex (m+1)) := ⟨e.symm,e.symm.continuous⟩
  let hn : C(HornSpatial.horn i,LashofSimplexHornPair.horn m i) := ⟨h,h.continuous⟩
  let hi : C(LashofSimplexHornPair.horn m i,HornSpatial.horn i) := ⟨h.symm,h.symm.continuous⟩
  have hsq : (hornInclusion m i).comp hn = en.comp (nativeHornInclusion m i) := by
    apply ContinuousMap.ext
    intro x
    rfl
  have hisq : ei.comp (hornInclusion m i) = (nativeHornInclusion m i).comp hi := by
    apply ContinuousMap.ext
    intro x
    rfl
  have hhi : hn.comp hi = ContinuousMap.id (LashofSimplexHornPair.horn m i) := by
    apply ContinuousMap.ext
    intro x
    exact h.apply_symm_apply x
  have hei : en.comp ei = ContinuousMap.id (LashofSimplexHornPair.Simplex m) := by
    apply ContinuousMap.ext
    intro x
    exact e.apply_symm_apply x
  have hcn : restrict hXK (reparam G hn) =
      reparam (reparam b en) (nativeHornInclusion m i) := by
    rw [restrict_reparam,hcompat,reparam_comp,reparam_comp,hsq]
  obtain ⟨F,hFG,hFb⟩ := exists_native_horn_extension hXclosed hXK m i
    (reparam G hn) (reparam b en) hcn
  refine ⟨reparam F ei,?_,?_⟩
  · rw [reparam_comp,hisq,← reparam_comp,hFG,reparam_comp,hhi,reparam_id]
  · rw [restrict_reparam,hFb,reparam_comp,hei,reparam_id]

#print axioms exists_horn_extension

end LashofFormalHornRestriction
