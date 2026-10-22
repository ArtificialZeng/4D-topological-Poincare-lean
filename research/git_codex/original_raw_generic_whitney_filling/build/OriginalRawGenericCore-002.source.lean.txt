import OriginalRawGenericTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open WholeWhitneyCollar ManifoldRelativeImmersion ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualEmbeddedCollarGenericDisk
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Execute BOTH actual producers on the original A/D. The produced collar,
comparison, inserted filling and open germ remain the SAME choices in every
conclusion of the resulting general-position filling. -/
theorem originalRawGenericWhitneyFillingTarget_holds : originalRawGenericWhitneyFillingTarget := by
  intro X _ _ _ _ r s O T Q S a b A D hD
  obtain ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree⟩ :=
    ActualMatchedWhitneyCollar.original_raw_whole_filling O T Q S a b A D hD
  obtain ⟨β,hβ,hβrank,hβint,hβtrans,hβpairs,hβswap,hβimages,K,hK,hKf,hKN,
    hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩ :=
    actualGenericDiskFinal X r s O T Q S a b A C F N hNo hNf hNC hagree
  exact ⟨C,E,hE,F,hFL,hFR,N,hNo,hNf,hNC,hagree,β,hβ,hβrank,hβint,hβtrans,
    hβpairs,hβswap,hβimages,K,hK,hKf,hKN,hKemb,hβC,hβleft,hβright,H,hHend,hHfix⟩

end Poincare4D.OriginalRawGenericWhitneyFilling
