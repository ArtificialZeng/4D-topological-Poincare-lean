import NativeChartMixedNonsingularTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeChartMixedNonsingular
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualOriginalMixedTransversality ActualNativeChartMixedCoefficient

/-- The true old native sheet difference is carried through the actual chart
CLE at the actual common image. Equality-fiber transport is explicitly used. -/
theorem native_chart_difference_surjective
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (f g : ℂ → X) (hf : ContMDiff IPlane JFour ∞ f)
    (hg : ContMDiff IPlane JFour ∞ g)
    (x y : ℂ) (h : f x=g y) (hc : f x∈c.source)
    (htrans : PlaneMixedSurjectiveOn f g ({(x,y)} : Set (ℂ × ℂ))) :
    Surjective ((nativeChartPlaneFirst c f x).coprod
      (-nativeChartPlaneSecond c f g x y h)) := by
  let A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour f x
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour g y
  have hs := htrans (x,y) (by simp) h
  have hfst := mfderiv_comp (x,y) (hf.mdifferentiableAt (x:=x) (by simp))
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst (x,y))
  have hsnd := mfderiv_comp (x,y) (hg.mdifferentiableAt (x:=y) (by simp))
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd (x,y))
  rw [hfst,hsnd,mfderiv_fst,mfderiv_snd] at hs
  change Surjective (A.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) -
    B.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) at hs
  have ht : (ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap.comp B=B := by
    ext z
    exact ActualLocalPairTransversality.tangentTransport_apply_native h.symm (B z)
  obtain ⟨C,hC⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    c (by simp) hc
  intro w
  obtain ⟨q,hq⟩ := hs (C.symm w)
  change A q.1-B q.2=C.symm w at hq
  refine ⟨q,?_⟩
  change (mfderiv JFour ICoord c (f x)) (A q.1) -
    (mfderiv JFour ICoord c (f x))
      (((ActualImmersionSelfPairs.tangentTransport h.symm).toContinuousLinearMap.comp B) q.2)=w
  rw [ht,←hC]
  have hmap := C.map_sub (show TangentSpace JFour (f x) from A q.1)
    (show TangentSpace JFour (f x) from B q.2)
  have he := congrArg (fun z : TangentSpace JFour (f x) => C z) hq
  exact hmap.symm.trans (he.trans (C.apply_symm_apply w))

end Poincare4D.ActualNativeChartMixedNonsingular
#print axioms Poincare4D.ActualNativeChartMixedNonsingular.native_chart_difference_surjective
