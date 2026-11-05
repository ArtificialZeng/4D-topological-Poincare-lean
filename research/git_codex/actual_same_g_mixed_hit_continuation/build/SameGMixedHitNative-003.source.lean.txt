import SameGMixedHitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGMixedHitContinuation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Native transversality in a genuine shared chart. The normal projection is
the actual coordinate derivative of g, and every source point is in the
actual chart. No freely selected frame or desired native rank is a premise. -/
theorem plane_mixed_surjective_of_native_chart
    (d g : ℂ → X) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (A B : Set ℂ) (hA : IsOpen A) (hB : IsOpen B)
    (hd : ContMDiffOn IPlane JFour ∞ d A) (hg : ContMDiffOn IPlane JFour ∞ g B)
    (hdc : MapsTo d A c.source) (hgc : MapsTo g B c.source)
    (x v : ℂ) (haxis : ∀ z ∈ A, c (d z) = (z-x,v))
    (hnormal : ∀ t ∈ B, Surjective (fderiv ℝ (fun u : ℂ => (c (g u)).2) t)) :
    PlaneMixedSurjectiveOn d g (A ×ˢ B) := by
  rintro ⟨z,t⟩ ⟨hz,ht⟩ he
  have hda := hd.contMDiffAt (hA.mem_nhds hz)
  have hga := hg.contMDiffAt (hB.mem_nhds ht)
  have hcd := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hdc hz))
  have hcg := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hgc ht))
  have hds := hda.mdifferentiableAt (by simp)
  have hgs := hga.mdifferentiableAt (by simp)
  have hcds := hcd.mdifferentiableAt (by simp)
  have hcgs := hcg.mdifferentiableAt (by simp)
  have hdplane := mfderiv_comp (z,t) hds
    (mdifferentiableAt_fst : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.fst (z,t))
  have hgplane := mfderiv_comp (z,t) hgs
    (mdifferentiableAt_snd : MDifferentiableAt (IPlane.prod IPlane) IPlane Prod.snd (z,t))
  rw [hdplane,hgplane,mfderiv_fst,mfderiv_snd]
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour d z
  let R : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IPlane JFour g t
  obtain ⟨C,hC⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    c (by simp) (hdc hz)
  have hnL : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (c ∘ d) z) =
      fderiv ℝ (c ∘ d) z := by rw [mfderiv_eq_fderiv]; rfl
  have hnR : (show ℂ →L[ℝ] Ambient from mfderiv IPlane ICoord (c ∘ g) t) =
      fderiv ℝ (c ∘ g) t := by rw [mfderiv_eq_fderiv]; rfl
  have hCL : fderiv ℝ (c ∘ d) z = C.toContinuousLinearMap.comp L :=
    hnL.symm.trans ((mfderiv_comp z hcds hds).trans (congrArg
      (fun T : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient => T.comp L) hC.symm))
  have hpost : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord c (g t)) = C.toContinuousLinearMap := by
    rw [← he]
    exact hC.symm
  have hCR : fderiv ℝ (c ∘ g) t = C.toContinuousLinearMap.comp R :=
    hnR.symm.trans ((mfderiv_comp t hcgs hgs).trans (congrArg
      (fun T : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient => T.comp R) hpost))
  have heAxis : (c ∘ d) =ᶠ[𝓝 z] (fun u : ℂ => (u-x,v)) := by
    filter_upwards [hA.mem_nhds hz] with u hu
    exact haxis u hu
  have hInl : (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ) =
      ContinuousLinearMap.inl ℝ ℂ ℂ := by ext u <;> rfl
  have hAxisDer : HasFDerivAt (c ∘ d) (ContinuousLinearMap.inl ℝ ℂ ℂ) z := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).prodMk (hasFDerivAt_const v z)
    rw [hInl] at h
    exact h.congr_of_eventuallyEq heAxis
  have hL (u : ℂ) : C (L u) = (u,0) := by
    have hm : C.toContinuousLinearMap.comp L = ContinuousLinearMap.inl ℝ ℂ ℂ :=
      hCL.symm.trans hAxisDer.fderiv
    exact congrArg (fun T : ℂ →L[ℝ] Ambient => T u) hm
  have hnormalDer : fderiv ℝ (fun u : ℂ => (c (g u)).2) t =
      (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (C.toContinuousLinearMap.comp R) := by
    have hfd : HasFDerivAt (c ∘ g) (C.toContinuousLinearMap.comp R) t := by
      rw [← hCR]
      exact (((hcg.comp t hga).contDiffAt).differentiableAt (by simp)).hasFDerivAt
    simpa only [Function.comp_def] using hfd.snd.fderiv
  intro w
  obtain ⟨b,hb⟩ := hnormal t ht (-(C w).2)
  have hnb : (C (R b)).2 = -(C w).2 := by
    rw [hnormalDer] at hb
    exact hb
  let a : ℂ := (C w).1 + (C (R b)).1
  refine ⟨(a,b),?_⟩
  change L a - R b = w
  apply C.injective
  rw [map_sub,hL]
  apply Prod.ext
  · change a - (C (R b)).1 = (C w).1
    dsimp [a]
    abel
  · change 0 - (C (R b)).2 = (C w).2
    rw [hnb]
    simp

end Poincare4D.ActualSameGMixedHitContinuation
#print axioms Poincare4D.ActualSameGMixedHitContinuation.plane_mixed_surjective_of_native_chart
