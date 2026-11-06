import NativeWhitneyNullCircleImmersionLiteral
import NativeWhitneyCollarToImmersionCore
import RetainedWhitneyLensFillingCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyNullCircleImmersion
open ManifoldRelativeImmersion (JFour)
open WholeWhitneyCollar (Plane Lens lens lensDiam lensUpper diam upper planeModel)
open ActualRetainedWhitneyLensFilling (retainedWhitneyLensFillingTarget_holds)
open ActualRetainedWhitneyInteriorFilling (retainedWhitneyInteriorFillingTarget_holds)
open ActualNativeWhitneyCollarToImmersion (nativeWhitneyCollarToImmersionTarget_holds)
open CollarFillingInsertion (frontier_lens_edges)

theorem nativeWhitneyNullCircleImmersionTarget_holds : nativeWhitneyNullCircleImmersionTarget := by
  intro X _ _ _ _ A B e C U hNull hFirst hSecond hInterior hU hFront hSmooth hRank hEmbed hEdge
  obtain ⟨E,D,F,hE,hD,hF,hFA,hFB⟩ :=
    retainedWhitneyLensFillingTarget_holds X A B e hNull hFirst hSecond
  obtain ⟨F',N,_,hNF,hF'int,hF'N,hF'A,hF'B,_,_,_⟩ :=
    retainedWhitneyInteriorFillingTarget_holds X A B F hFA hFB
      (fun t => (hInterior t).1) (fun t => (hInterior t).2)
  have hFrontEq (z : Lens) (hz : z.val ∈ frontier lens) : F' z = F z :=
    hF'N z (hNF hz)
  have hAgree (z : Lens) (hz : z.val ∈ frontier lens) : C z.val = F' z := by
    obtain ⟨t,ht|ht⟩ := frontier_lens_edges hz
    · have h := Subtype.ext ht
      change z = lensDiam t at h
      rw [h]
      exact (hEdge t t.property).1.trans (hF'A t).symm
    · have h := Subtype.ext ht
      change z = lensUpper t at h
      rw [h]
      exact (hEdge t t.property).2.trans (hF'B t).symm
  obtain ⟨d,W,hd,hdI,hdR,hW,hFW,hWU,hdC,hdE,hdA,hdB,H,hHEnd,hHI,hHFix⟩ :=
    nativeWhitneyCollarToImmersionTarget_holds X F' U C hU hFront hSmooth hRank hEmbed
      hF'int hAgree
  refine ⟨E,D,F,F',hE,hD,hF,hF'int,hFrontEq,d,W,hd,hdI,hdR,hW,hFW,hWU,hdC,hdE,?_,
    H,hHEnd,hHI,?_⟩
  · intro t
    exact ⟨(hdA t).trans ((hF'A t).trans (hFirst t).symm),
      (hdB t).trans ((hF'B t).trans (hSecond t).symm)⟩
  · intro t z hz
    exact (hHFix t z hz).trans (hFrontEq z hz)

end Poincare4D.ActualNativeWhitneyNullCircleImmersion
#print axioms Poincare4D.ActualNativeWhitneyNullCircleImmersion.nativeWhitneyNullCircleImmersionTarget_holds
