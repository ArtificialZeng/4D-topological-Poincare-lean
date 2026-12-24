import Submission.P4D.Port436
import Submission.P4D.FormalGermSSet
import Mathlib.Topology.Separation.Regular

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofFormalTotalOpen
variable {E P M : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M] [ChartedSpace E M]

/-- Coordinates retain the original parameter, base point and physical tangent point. -/
def coordinates (U : TopologicalSpace.Opens M) :
    FamilyTotal (E := E) P M U ≃ₜ ((P × U) × M) where
  toFun z := (z.val.1,z.val.2.2)
  invFun z := ⟨(z.1,(z.1.2.val,z.2)),rfl⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext z.property rfl)
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  continuous_invFun := (continuous_fst.prodMk
    (((continuous_subtype_val.comp continuous_snd).comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _

/-- Restriction of the spatial base embeds the true ambient total space openly. -/
theorem totalInclusion_open {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    IsOpenEmbedding (totalInclusion (E := E) (P := P) hVU) := by
  have hs : IsOpenEmbedding (fun x : V => (⟨x.val,hVU x.property⟩ : U)) :=
    IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal
      V.isOpen.isOpenEmbedding_subtypeVal
  have h := (((Homeomorph.refl P).isOpenEmbedding.prodMap hs).prodMap
    (Homeomorph.refl M).isOpenEmbedding).comp (coordinates (E := E) (P := P) V).isOpenEmbedding
  convert (coordinates (E := E) (P := P) U).symm.isOpenEmbedding.comp h using 1
  funext z
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext z.property.symm rfl)

end LashofFormalTotalOpen
#print axioms LashofFormalTotalOpen.coordinates
#print axioms LashofFormalTotalOpen.totalInclusion_open
