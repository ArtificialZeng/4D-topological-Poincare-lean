import InteriorImmersionBridge

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualEmbeddedCollarGenericDisk
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge ActualRelativeInteriorFilling
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Original input, actual relative interior push, then the strengthened
analytic consumer. The original homotopy is retained by concatenation. -/
theorem interiorImmersionTarget_holds : interiorImmersionTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N hNo hNf hNC hag
  obtain ⟨F',N',hN'o,hN'f,hN'N,hF'C,hF'I,H,hHend,hHfix⟩ :=
    actualRelativeInteriorFinal X r s O T Q S a b A C F N hNo hNf hNC hag
  obtain ⟨d,hd,hr,hi,V,hVo,hVf,hVN',hdC,G,hGend,hGfix⟩ :=
    interior_filling_immersion X r s O T Q S a b A C F' N'
      hN'o hN'f (hN'N.trans hNC) hF'C hF'I
  let D : C(Lens,X) := ⟨fun z=>d (planeCoordinates.symm z.val),
    hd.continuous.comp (planeCoordinates.symm.continuous.comp continuous_subtype_val)⟩
  let H₀ : ContinuousMap.Homotopy F F' :=
    { toContinuousMap:=H, map_zero_left:=fun z=>(hHend z).1, map_one_left:=fun z=>(hHend z).2 }
  let H₁ : ContinuousMap.Homotopy F' D :=
    { toContinuousMap:=G, map_zero_left:=fun z=>(hGend z).1, map_one_left:=fun z=>(hGend z).2 }
  refine ⟨d,hd,hr,hi,V,hVo,hVf,hVN'.trans hN'N,hdC,(H₀.trans H₁).toContinuousMap,?_,?_⟩
  · intro z
    exact ⟨(H₀.trans H₁).map_zero_left z,(H₀.trans H₁).map_one_left z⟩
  · intro t z hz
    change (H₀.trans H₁) (t,z)=F z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hHfix _ z (hVN' hz)
    · exact (hGfix _ z hz).trans (((hHend z).2).symm.trans (hHfix 1 z (hVN' hz)))

end Poincare4D.ActualEmbeddedCollarGenericDisk
