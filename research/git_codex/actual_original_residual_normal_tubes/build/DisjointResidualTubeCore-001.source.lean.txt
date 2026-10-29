import FullDiskFreeFamilyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualNormalTubes
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualOriginalJointPlumbing ActualOriginalJointResidual

/-- Original whole-disk contractibility supplies FREE families. Actual compact
residual embeddings and Hausdorff separation supply disjoint ambient tube images.
Neither residual contractibility nor already-successful normal tubes is an input. -/
theorem residualTubePairTarget_holds : residualTubePairTarget := by
  intro X _ _ _ _ cap g hcap hg S C hS hC _ _ hRankCap hRankG hIntCap hIntG J
  obtain ⟨Fc⟩ := full_disk_free_family cap hcap S hS hRankCap hIntCap
  obtain ⟨Fg⟩ := full_disk_free_family g hg C hC hRankG hIntG
  obtain ⟨hRc,hRg,_hEmbCap,_hEmbG,hDisj,_hBoundaryCap,_hBoundaryG⟩ :=
    residualEmbeddedTarget_holds X cap g hcap hg S C hS hC J
  obtain ⟨hInjCap,hInjG,_hDisj⟩ := residualInjectiveDisjointTarget_holds X cap g S C J
  have hIc : IsCompact (cap '' capResidual J) := hRc.image hcap.continuous
  have hIg : IsCompact (g '' opposingResidual J) := hRg.image hg.continuous
  obtain ⟨U,V,hU,hV,hCU,hGV,hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact_isClosed hIc hIg hIg.isClosed hDisj
  obtain ⟨Tc⟩ := sameFamilySubcoreTubeTarget_holds X cap S Fc (capResidual J)
    hRc (fun _ hz => hz.1) hInjCap U hU hCU
  obtain ⟨Tg⟩ := sameFamilySubcoreTubeTarget_holds X g C Fg (opposingResidual J)
    hRg (fun _ hz => hz.1) hInjG V hV hGV
  refine ⟨{
    capFamily := Fc
    opposingFamily := Fg
    capAmbient := U
    opposingAmbient := V
    capAmbient_open := hU
    opposingAmbient_open := hV
    ambient_disjoint := hUV
    capTube := Tc
    opposingTube := Tg
    tube_images_disjoint := ?_ }⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩
  apply Set.disjoint_left.mp hUV (Tc.image_in hp)
  rw [←heq]
  exact Tg.image_in hq

end Poincare4D.ActualOriginalResidualNormalTubes
#print axioms Poincare4D.ActualOriginalResidualNormalTubes.residualTubePairTarget_holds
