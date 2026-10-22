import ContinuousSelfTransversalityTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ActualImmersionSelfPairs

/-- The actual earlier immersion/interiority construction is consumed on the
ORIGINAL continuous map. Genuine unchanged germs imply protected injectivity
for that same produced immersion; then the new raw genericity theorem applies.
The two actual relative homotopies and compact supports compose. -/
theorem continuousSelfTransversalityTarget_holds : continuousSelfTransversalityTarget := by
  intro X _ _ _ _ δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior hprotected
  obtain ⟨d,hd,hdimm,hdint,hrep,_hsep,_hcompact,_hconditional⟩ :=
    originalRawConsumerTarget_holds X δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior
  have hdprotected : InjOn d (S \ U) := by
    obtain ⟨_hd,C,_hC,hCU,hg,_H,_hend,_hfix⟩ := hrep
    intro x hx y hy heq
    have hx' : d x=δ x := (hg x (fun hc=>hx.2 (hCU hc))).self_of_nhds
    have hy' : d y=δ y := (hg y (fun hc=>hy.2 (hCU hc))).self_of_nhds
    exact hprotected hx hy (hx'.symm.trans (heq.trans hy'))
  obtain ⟨β,hβ,hβimm,hβint,hβrep,hβtrans,hβfinite,hβswap,hβimages⟩ :=
    finiteSelfTransversalityTarget_holds X d hd S U hS hU hdimm hdint hdprotected
  refine ⟨β,hβ,hβimm,hβint,?_,hβtrans,hβfinite,hβswap,hβimages⟩
  simpa only [union_self] using relativeReplacement_trans hδ hrep hβrep

#print axioms continuousSelfTransversalityTarget_holds
end Poincare4D.ActualFiniteSelfTransversality
