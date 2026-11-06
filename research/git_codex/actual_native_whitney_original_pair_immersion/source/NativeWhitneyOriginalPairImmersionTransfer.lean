import NativeWhitneyOriginalPairImmersionLiteral
import NativeWhitneyNullCircleImmersionCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyOriginalPairImmersion
open WholeWhitneyCollar (Plane Lens lens diam upper lensDiam lensUpper)
open ActualNativeWhitneyOriginalPairCollar (nativeWhitneyOriginalPairCollarTarget)
open ActualNativeWhitneyNullCircleImmersion (nativeWhitneyNullCircleImmersionTarget_holds)

open CollarFillingInsertion (lens_frontier_iff)

/-- The exact retained collar is used for the original null circle, including
both physical corner equalities and the old marked endpoint parameters. -/
theorem nativeWhitneyOriginalPairImmersion_of_collar
    (hCollar : nativeWhitneyOriginalPairCollarTarget) :
    nativeWhitneyOriginalPairImmersionTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hg hSRank hSInterior hgRank hgInterior hSS hgg hPair
  obtain ⟨Γ,Δ,e,c₀,c₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,heEmb,heNull,heRead,hη,hηMax,
    hV,hFront,hVCompact,hHSmooth,hHRegular,hHClosed,hHEmbed,hHEdge,hCorner0,hCorner1⟩ :=
    hCollar X ι S g R E i j hR hS hg hSRank hSInterior hgRank hgInterior hSS hgg hPair
  have hInterior (t : unitInterval) :
      ManifoldRelativeImmersion.JFour.IsInteriorPoint (S (Γ t)) ∧
      ManifoldRelativeImmersion.JFour.IsInteriorPoint (g (Δ t)) := by
    rw [←(hHEdge t t.property).1, ←(hHEdge t t.property).2]
    exact ⟨(hHRegular _ (hFront ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl)))).2,
      (hHRegular _ (hFront ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)))).2⟩
  obtain ⟨χ,D,F,F',hχ,hD,hF,hF'Interior,hF'Front,d,W,hd,hDInterior,hDRank,
    hW,hWFront,hWV,hdH,hdEmb,hdRead,K,hKEnd,hKInterior,hKFront⟩ :=
    nativeWhitneyNullCircleImmersionTarget_holds X (S ∘ Γ) (g ∘ Δ) e H V heNull
      (fun t => (heRead t).1) (fun t => (heRead t).2) hInterior hV hFront hHSmooth
      (fun z hz => (hHRegular z hz).1) hHEmbed hHEdge
  refine ⟨Γ,Δ,e,c₀,c₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,heEmb,heNull,heRead,hη,hηMax,
    hV,hFront,hVCompact,hHSmooth,hHRegular,hHClosed,hHEmbed,hHEdge,hCorner0,hCorner1,
    χ,D,F,F',hχ,hD,hF,hF'Interior,hF'Front,d,W,hd,hDInterior,hDRank,hW,hWFront,hWV,hdH,
    hdEmb,hdRead,?_,K,hKEnd,hKInterior,hKFront⟩
  intro t ht
  let q : unitInterval := ⟨t,ht⟩
  exact ⟨(hdRead q).1.trans (heRead q).1,(hdRead q).2.trans (heRead q).2⟩

end Poincare4D.ActualNativeWhitneyOriginalPairImmersion
#print axioms Poincare4D.ActualNativeWhitneyOriginalPairImmersion.nativeWhitneyOriginalPairImmersion_of_collar
