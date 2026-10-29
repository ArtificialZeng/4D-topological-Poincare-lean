import OriginalPlanarHolesCore
import CanonicalSubtubeMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalTubeWindows
open ActualOriginalJointPlumbing ActualOriginalJointResidual ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalCutOpposingSelfPlumbing
open ActualOriginalFiniteCollars ActualOriginalOpenNeighborhood ActualOriginalPatchGluing ActualOriginalSourceGraph

/-- BOTH actual original labeled hole families and physical/marked-patch strong
homotopies. No map, cell, original source parameter or old witness is reselected. -/
theorem originalCanonicalTubePairTarget_holds : originalCanonicalTubePairTarget := by
  intro X _ _ _ _ cap g r hr J D B H L N G R
  let Pc := originalCapHoles J
  let Pg := originalOpposingHoles J hr
  obtain ⟨Kc⟩ := canonicalSubtubeTarget_holds _ cap _ (capResidual J) _ D.capFamily
    L.capRef.tube 1 _ Pc (original_cap_source_eq J)
  obtain ⟨Kg⟩ := canonicalSubtubeTarget_holds _ g _ (opposingResidual J) _ D.opposingFamily
    L.opposingRef.tube r _ Pg (original_opposing_source_eq J hr)
  have hcU : canonicalImage Kc⊆openPlumbingUnion L := fun _ hx =>
    Or.inl (Or.inl (Kc.whole_image_old hx))
  have hgU : canonicalImage Kg⊆openPlumbingUnion L := fun _ hx =>
    Or.inl (Or.inr (Kg.whole_image_old hx))
  let cp : I × canonicalImage Kc → PatchQuotient L := fun p =>
    G.toPhysical.symm ⟨(Kc.physicalHomotopy p).val,hcU (Kc.physicalHomotopy p).property⟩
  let gp : I × canonicalImage Kg → PatchQuotient L := fun p =>
    G.toPhysical.symm ⟨(Kg.physicalHomotopy p).val,hgU (Kg.physicalHomotopy p).property⟩
  have hcc : Continuous cp := G.toPhysical.symm.continuous.comp
    ((continuous_subtype_val.comp Kc.physical_continuous).subtype_mk
      (fun p => hcU (Kc.physicalHomotopy p).property))
  have hgc : Continuous gp := G.toPhysical.symm.continuous.comp
    ((continuous_subtype_val.comp Kg.physical_continuous).subtype_mk
      (fun p => hgU (Kg.physicalHomotopy p).property))
  have hcv : ∀ p,(G.toPhysical (cp p)).val=(Kc.physicalHomotopy p).val := fun _ =>
    congrArg Subtype.val (G.toPhysical.apply_symm_apply _)
  have hgv : ∀ p,(G.toPhysical (gp p)).val=(Kg.physicalHomotopy p).val := fun _ =>
    congrArg Subtype.val (G.toPhysical.apply_symm_apply _)
  refine ⟨{
    capHoles := Pc
    opposingHoles := Pg
    cap_center := rfl
    cap_radius := rfl
    opposing_center := rfl
    opposing_radius := rfl
    cap_source_eq := original_cap_source_eq J
    opposing_source_eq := original_opposing_source_eq J hr
    capNormalized := Kc
    opposingNormalized := Kg
    capPatch := cp
    opposingPatch := gp
    capPatch_continuous := hcc
    opposingPatch_continuous := hgc
    capPatch_physical := hcv
    opposingPatch_physical := hgv
    capPatch_fixed := ?_
    opposingPatch_fixed := ?_
    capPatch_one := ?_
    opposingPatch_one := ?_
  }⟩
  · intro t z
    apply G.toPhysical.injective
    apply Subtype.ext
    rw [hcv]
    let x0 : canonicalImage Kc := ⟨cap z.val,Kc.zero_in_image ⟨z.val,z.property,rfl⟩⟩
    have hf : Kc.physicalHomotopy (t,x0)=x0 :=
      Kc.physical_fixed t x0 ⟨z.val,z.property,rfl⟩
    exact (congrArg Subtype.val hf).trans (R.physical_mk (capResidualSource J z)).symm
  · intro t z
    apply G.toPhysical.injective
    apply Subtype.ext
    rw [hgv]
    let x0 : canonicalImage Kg := ⟨g z.val,Kg.zero_in_image ⟨z.val,z.property,rfl⟩⟩
    have hf : Kg.physicalHomotopy (t,x0)=x0 :=
      Kg.physical_fixed t x0 ⟨z.val,z.property,rfl⟩
    exact (congrArg Subtype.val hf).trans (R.physical_mk (opposingResidualSource J z)).symm
  · intro x
    obtain ⟨z,hz,hval⟩ := Kc.physical_one x
    refine ⟨⟨z,hz⟩,?_⟩
    apply G.toPhysical.injective
    apply Subtype.ext
    rw [hcv]
    exact hval.symm.trans (R.physical_mk (capResidualSource J ⟨z,hz⟩)).symm
  · intro x
    obtain ⟨z,hz,hval⟩ := Kg.physical_one x
    refine ⟨⟨z,hz⟩,?_⟩
    apply G.toPhysical.injective
    apply Subtype.ext
    rw [hgv]
    exact hval.symm.trans (R.physical_mk (opposingResidualSource J ⟨z,hz⟩)).symm

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.originalCanonicalTubePairTarget_holds
