import CircularMovingBand

/-! The stationary-band corner derivative is the genuine derivative of the
same nonlinear corner map as the moving band. The complete equality is
transported through the actual inverse radial chart, not just matched jets. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def radialBoundary (p : FourSpace) : FourSpace := (UpperArc.radial p.1,p.2)
def radialBoundaryDerivative (t : ℝ) : FourSpace →L[ℝ] FourSpace :=
  ((UpperArc.derivative t).comp (.fst ℝ Plane Plane)).prod (.snd ℝ Plane Plane)

theorem contDiff_radialBoundary : ContDiff ℝ ∞ radialBoundary :=
  (UpperArc.contDiff_radial.comp contDiff_fst).prodMk contDiff_snd

theorem hasFDerivAt_radialBoundary (t : ℝ) :
    HasFDerivAt radialBoundary (radialBoundaryDerivative t) (axis t) :=
  ((UpperArc.hasFDerivAt_radial t).comp (axis t) (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt).prodMk
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt

theorem contDiff_nativeCornerMap {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S) :
    ContDiff ℝ ∞ (nativeCornerMap δ χ S) := by
  have hρ : ContDiff ℝ ∞ (fun p : FourSpace => UpperArc.radial p.1) :=
    UpperArc.contDiff_radial.comp contDiff_fst
  have hm : ContDiff ℝ ∞ (fun p : FourSpace => (⟨(UpperArc.radial p.1).re,p.2.re⟩ : Plane)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((Complex.reCLM.contDiff.comp hρ).prodMk (Complex.reCLM.contDiff.comp contDiff_snd))
  have hmr : ContDiff ℝ ∞ (fun p : FourSpace => ((UpperArc.radial p.1).re : Plane)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hρ)
  have hs : ContDiff ℝ ∞ (fun p : FourSpace => (⟨p.1.re,p.2.im⟩ : Plane)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((Complex.reCLM.contDiff.comp contDiff_fst).prodMk (Complex.imCLM.contDiff.comp contDiff_snd))
  have hsr : ContDiff ℝ ∞ (fun p : FourSpace => (p.1.re : Plane)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_fst)
  exact ((((hδ.comp hρ).add (hχ.comp hm)).sub (hχ.comp hmr)).add (hS.comp hs)).sub (hS.comp hsr)

/-- Whole four-dimensional germ equality, including all transverse disk
parameters, on every actual source point of the radial base chart. -/
theorem nativeCornerMap_eventuallyEq
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (δ χ S : Plane → FourSpace) (t : ℝ) (ht : (t : Plane)∈E.source) :
    nativeCornerMap δ χ S=ᶠ[𝓝 (axis t)]
      circularCornerMap (inverseCircleRead E) δ χ S ∘ radialBoundary := by
  have hn : Prod.fst ⁻¹' E.source∈𝓝 (axis t) :=
    (E.open_source.preimage continuous_fst).mem_nhds ht
  filter_upwards [hn] with p hp
  exact (circularCornerMap_native E hE δ χ S p hp).symm

theorem hasFDerivAt_nativeCornerMap {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (E : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hE : (E : Plane → Plane)=UpperArc.radial)
    (t : ℝ) (ht : (t : Plane)∈E.source) :
    HasFDerivAt (nativeCornerMap δ χ S)
      (cornerDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ χ ((UpperArc.circle t).re : Plane)) (fderiv ℝ S (t : Plane))) (axis t) := by
  have he : E (t : Plane)=UpperArc.circle t := by rw [hE,UpperArc.radial_real]
  have htarget : UpperArc.circle t∈E.target := he ▸ E.map_source ht
  have hread : inverseCircleRead E (UpperArc.circle t)=t := by
    change (E.symm (UpperArc.circle t)).re=t
    rw [← he]
    exact congrArg Complex.re (E.left_inv ht)
  have hr : DifferentiableAt ℝ (inverseCircleRead E) (UpperArc.circle t) :=
    ((contDiffOn_inverseCircleRead E).contDiffAt (E.open_target.mem_nhds htarget)).differentiableAt (by simp)
  have hC := hasFDerivAt_circularCornerMap hδ hχ hS (UpperArc.circle t) hr
  rw [hread] at hC
  have hC' : HasFDerivAt (circularCornerMap (inverseCircleRead E) δ χ S)
      (cornerDerivative (fderiv ℝ δ (UpperArc.circle t))
        (fderiv ℝ χ ((UpperArc.circle t).re : Plane)) (fderiv ℝ S (t : Plane)))
      (radialBoundary (axis t)) := by
    simpa only [radialBoundary,axis,UpperArc.radial_real] using hC
  have hcomp := hC'.comp (axis t) (hasFDerivAt_radialBoundary t)
  have hn := nativeCornerMap_eventuallyEq E hE δ χ S t ht
  have hdδ := (hδ.differentiable (by simp) (UpperArc.circle t)).hasFDerivAt
  have hdδ' : HasFDerivAt δ (fderiv ℝ δ (UpperArc.circle t)) (UpperArc.radial (t : Plane)) := by
    simpa only [UpperArc.radial_real] using hdδ
  have hA := (hdδ'.comp (t : Plane) (UpperArc.hasFDerivAt_radial t)).fderiv
  have hL : (cornerDerivative (fderiv ℝ δ (UpperArc.circle t))
      (fderiv ℝ χ ((UpperArc.circle t).re : Plane)) (fderiv ℝ S (t : Plane))).comp
      (radialBoundaryDerivative t)=
      cornerDerivative (fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane))
        (fderiv ℝ χ ((UpperArc.circle t).re : Plane)) (fderiv ℝ S (t : Plane)) := by
    rw [hA]
    apply ContinuousLinearMap.ext
    intro p
    change cornerDerivative _ _ _ (radialBoundaryDerivative t p)=cornerDerivative _ _ _ p
    rw [cornerDerivative_formula,cornerDerivative_formula]
    rfl
  rw [hL] at hcomp
  exact hcomp.congr_of_eventuallyEq hn

end Poincare4D.WhitneyBoundaryRealization
