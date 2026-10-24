import OpenHomotopyImmersion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open ManifoldRelativeImmersion

/-- Smooth the actual unsmoothed compact, then repair rank on the separate K.
The two constructed paths are concatenated and retain every external control. -/
theorem relativeImmersionOpenHomotopyTarget_holds : relativeImmersionOpenHomotopyTarget := by
  intro X _ _ _ _ δ hδ S K N U _hS hK hN hU hKS hNU hUS hsmooth himm hinterior
    ι _ A O hA hO hAO
  obtain ⟨a,ha,haint,harep⟩ := smoothing_controlled δ hδ S N U hN hU hNU hUS hsmooth
    hinterior A O hA hO hAO
  have haimm : ∀ z∈K, z∉U → Injective (mfderiv IPlane JFour a z) := by
    rcases harep with ⟨_,C,_,hCU,hfixed,_⟩
    intro z hz hn
    rw [(hfixed z (fun h=>hn (hCU h))).mfderiv_eq]
    exact himm z hz hn
  obtain ⟨d,hd,hdimm,hdint,hdrep⟩ := immersion_controlled a ha S K U hK hU hKS haimm
    haint A O hA hO (controlled_endpoint harep)
  refine ⟨d,hd,hdimm,hdint,?_⟩
  have hrep := controlled_trans hδ harep hdrep
  simpa only [union_self, ControlledReplacement] using hrep

end Poincare4D.ActualRelativeImmersionOpenHomotopy
#print axioms Poincare4D.ActualRelativeImmersionOpenHomotopy.relativeImmersionOpenHomotopyTarget_holds
