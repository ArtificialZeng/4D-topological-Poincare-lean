import FiniteManifoldImmersion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion
open ManifoldRelativeImmersion

/-- The IDENTICAL frozen full raw target, consuming actual finite smoothing
and immersion producers, with no output/chain/chart/Boundaryless hypothesis. -/
theorem rawTarget_holds : rawTarget := by
  intro X _ _ _ _ δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior
  obtain ⟨a,ha,haint,harep⟩ := finiteSmoothingTarget_holds X δ hδ S N U hS hN hU hNU hUS hsmooth hinterior
  have haimm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour a z) := by
    rcases harep with ⟨_,C,_,hCU,hfixed,_⟩
    intro z hz hn
    rw [(hfixed z (fun h=>hn (hCU h))).mfderiv_eq]
    exact himm z hz hn
  obtain ⟨d,hd,hdimm,hdrep⟩ := finiteImmersionTarget_holds X a ha S U hS hU hUS haimm haint
  refine ⟨d,hd,hdimm,?_⟩
  simpa only [union_self] using relativeReplacement_trans hδ harep hdrep

end Poincare4D.ManifoldRelativeCompletion
