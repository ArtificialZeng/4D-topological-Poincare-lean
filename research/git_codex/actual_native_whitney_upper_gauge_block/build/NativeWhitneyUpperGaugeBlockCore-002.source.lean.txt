import NativeWhitneyUpperGaugeBlockAlgebra
import NativeWhitneyUpperGaugeBlockGeometry
import NativeWhitneyUpperCornerTransitionCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperGaugeBlock
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyUpperCornerTransition (nativeWhitneyUpperCornerTransitionTarget_holds)

theorem nativeWhitneyUpperGaugeBlockTarget_holds : nativeWhitneyUpperGaugeBlockTarget := by
  refine ⟨upperGaugeTubeIdentity,fun z => ⟨rfl,upperGaugeTubeIdentity_derivative z⟩,?_⟩
  intro X _ _ _ _ oX S g R Γ Δ rev G Φ U s H y p hs hy hOverlap hRank c d W h T
  have hg := hOverlap.2.1
  have hTubeY := hOverlap.2.2.2.2.1
  have hKernel := hOverlap.2.2.2.2.2
  have hp : p = g y := (G.edges s hs).2
  have h0 : (0 : ℝ) ∈ ball 0 G.radius := mem_ball_self G.radius_pos
  have hpC : p ∈ G.chart.source := (G.read (0,s) ⟨h0,hs⟩).1
  have hyC : g y ∈ G.chart.source := hp ▸ hpC
  have hpT : p ∈ Φ.target := hp.symm ▸ hTubeY
  have hc : p ∈ c.source := by
    change p ∈ G.chart.source ∩ G.chart ⁻¹' univ
    exact ⟨hpC,mem_univ _⟩
  have hd : p ∈ d.source := by
    change p ∈ Φ.target ∩ Φ.symm ⁻¹' univ
    exact ⟨hpT,mem_univ _⟩
  let e := sphereComplexCoordinates.prodCongr sphereComplexCoordinates
  let Q := mfderiv CornerModel JFour G.chart.symm (G.chart p)
  have hCornerChain (z : ℂ × ℂ) : mfderiv ICoord JFour c.symm (c p) z = Q (e.symm z) := by
    have hBase : e.symm (c p) = G.chart p := e.symm_apply_apply (G.chart p)
    have hE : HasMFDerivAt ICoord CornerModel (e.symm : (ℂ × ℂ) → (E2 × E2)) (c p)
        e.symm.toContinuousLinearMap :=
      e.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    have hComp := mfderiv_comp_apply_of_eq (c p)
      (G.chart.symm.mdifferentiableAt (by simp) (G.chart.map_source hpC))
      hE.mdifferentiableAt hBase z
    change mfderiv ICoord JFour c.symm (c p) z =
      Q (mfderiv ICoord CornerModel (e.symm : (ℂ × ℂ) → (E2 × E2)) (c p) z) at hComp
    rw [hE.mfderiv] at hComp
    exact hComp
  have hTubeChain (w : TangentSpace JFour p) :
      mfderiv JFour ICoord d p w = mfderiv JFour TubeModel Φ.symm p w := by
    have hComp := mfderiv_comp_apply p
      ((upperGaugeTubeIdentity.contMDiff.contMDiffAt (x:=Φ.symm p)).mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiableAt (by simp) hpT) w
    change mfderiv JFour ICoord d p w = mfderiv TubeModel ICoord upperGaugeTubeIdentity
      (Φ.symm p) (mfderiv JFour TubeModel Φ.symm p w) at hComp
    rw [upperGaugeTubeIdentity_derivative] at hComp
    exact hComp
  have hW (z : ℂ × ℂ) :
      W z = mfderiv JFour TubeModel Φ.symm p (Q (e.symm z)) := by
    change mfderiv JFour ICoord d p (mfderiv ICoord JFour c.symm (c p) z) = _
    exact (hTubeChain _).trans
      (congrArg (fun w : TangentSpace JFour p => mfderiv JFour TubeModel Φ.symm p w)
        (hCornerChain z))
  have hVert (z : E2) : e.symm (0,sphereComplexCoordinates z) = (0,z) := by
    change (sphereComplexCoordinates.symm 0,sphereComplexCoordinates.symm (sphereComplexCoordinates z)) = _
    rw [map_zero,sphereComplexCoordinates.symm_apply_apply]
  have hHor (z : ℂ) : e.symm (z,0) = (sphereComplexCoordinates.symm z,0) := by
    change (sphereComplexCoordinates.symm z,sphereComplexCoordinates.symm 0) = _
    rw [map_zero]
  let oldNormal : E2 → ℂ := fun z => (mfderiv JFour TubeModel Φ.symm p (Q (0,z))).2
  have hRead (z : E2) : T (sphereComplexCoordinates z) = oldNormal z := by
    have hWz := hW (0,sphereComplexCoordinates z)
    rw [hVert z] at hWz
    exact congrArg Prod.snd hWz
  have hOld : Bijective oldNormal :=
    (nativeWhitneyUpperCornerTransitionTarget_holds X S g R Γ Δ rev G Φ U s hs hy hOverlap hRank).1
  have hTB : Bijective T := by
    constructor
    · intro u w he
      apply sphereComplexCoordinates.symm.injective
      apply hOld.1
      have hu : oldNormal (sphereComplexCoordinates.symm u) = T u := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hRead (sphereComplexCoordinates.symm u)).symm
      have hw : oldNormal (sphereComplexCoordinates.symm w) = T w := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hRead (sphereComplexCoordinates.symm w)).symm
      exact hu.trans (he.trans hw.symm)
    · intro w
      obtain ⟨z,hz⟩ := hOld.2 w
      exact ⟨sphereComplexCoordinates z,(hRead z).trans hz⟩
  have hGerm : (fun z => (G.chart (g z)).2) =ᶠ[𝓝 y] fun _ => (0 : E2) := by
    filter_upwards [isOpen_ball.mem_nhds hy,hg.continuous.continuousAt.preimage_mem_nhds
      (G.chart.open_source.mem_nhds hyC)] with z hz hSrc
    exact (G.axes (g z) hSrc).2.mp ⟨z,ball_subset_closedBall hz,rfl⟩
  have hHorizontal (z : ℂ) : (W (z,0)).2 = 0 := by
    have hWz := hW (z,0)
    rw [hHor z] at hWz
    have hK : (mfderiv JFour TubeModel Φ.symm p (Q (sphereComplexCoordinates.symm z,0))).2 = 0 := by
      change (mfderiv JFour TubeModel Φ.symm p
        (mfderiv CornerModel JFour G.chart.symm (G.chart p) (sphereComplexCoordinates.symm z,0))).2 = 0
      rw [hp]
      exact (hKernel _).mpr
        (original_corner_horizontal_in_disk_range G.chart g y hyC hg hRank hGerm (sphereComplexCoordinates.symm z))
    exact (congrArg Prod.snd hWz).trans hK
  have hH (z : ℂ) : W (z,0) = (h z,0) := Prod.ext rfl (hHorizontal z)
  have hCInv := (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    c.symm (by simp) (c.map_source hc)).bijective.injective
  have hTInv := (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    d (by simp) hd).bijective.injective
  have hWInj : Injective W := hTInv.comp hCInv
  have hHInj : Injective h := by
    intro u v huv
    exact congrArg Prod.fst (hWInj ((hH u).trans
      ((congrArg (fun z : ℂ => (z,(0 : ℂ))) huv).trans (hH v).symm)))
  have hHB : Bijective h :=
    ⟨hHInj,(LinearMap.injective_iff_surjective (f:=h.toLinearMap)).mp hHInj⟩
  exact ⟨hc,hd,hHorizontal,hHB,hTB,hRead,
    upper_gauge_sign_of_blocks oX c d p hc hd h T hHB hH (fun _ => rfl)⟩

end Poincare4D.ActualNativeWhitneyUpperGaugeBlock
#print axioms Poincare4D.ActualNativeWhitneyUpperGaugeBlock.nativeWhitneyUpperGaugeBlockTarget_holds
