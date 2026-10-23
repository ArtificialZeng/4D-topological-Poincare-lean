import OriginalSourceDerivativeTransport
import NativeChartColumnsCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ActualOriginalStationarySourceChart CanonicalSphereArcNormal
open ManifoldRelativeImmersion CleanArcRealization ActualNativeColumnChartTransport

/-- Genuine chain rule in the fixed ambient chart, after cancellation of the
fixed source chart on its actual source. All derivatives are of the original
maps, rather than freely chosen tangent matrices. -/
theorem coordinate_source_derivative_transport
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f : CellBoundary 3 → X) (hf : ContMDiff 𝓘(ℝ,E2) JFour ∞ f)
    (γ : ℝ → CellBoundary 3) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hc : ∀ u ∈ Icc (-1:ℝ) 1, (u:ℂ) ∈ c.target ∧ c.symm (u:ℂ)=γ ((u+1)/2))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hΦ : f (γ t) ∈ Φ.target) (v : ℝ×ℝ) :
    fderiv ℝ (Φ.symm ∘ f ∘ c.symm) ((2*t-1:ℝ):ℂ)
      (fderiv ℝ (sourceTransition γ (nativeSourceChart c)) (t,0) v) =
    mfderiv JFour (IPlane.prod IPlane) Φ.symm (f (γ t))
      (mfderiv 𝓘(ℝ,E2) JFour f (γ t)
        (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) v)) := by
  obtain ⟨hsource,hclock⟩ := original_source_axis_data γ c hc
  let cn := nativeSourceChart c
  let e : ℂ := ((2*t-1:ℝ):ℂ)
  have hce : cn (γ t) = e := hclock t ht
  have hcne : e ∈ cn.target := by rw [←hce]; exact cn.map_source (hsource t ht)
  have hsym : cn.symm e = γ t := by rw [←hce]; exact cn.left_inv (hsource t ht)
  have hs : ContMDiffAt IPlane JFour ∞ (f ∘ cn.symm) e :=
    hf.contMDiffAt.comp e (cn.symm.contMDiffOn.contMDiffAt (cn.open_target.mem_nhds hcne))
  have hbase : (f ∘ cn.symm) e = f (γ t) := by simp only [comp_apply,hsym]
  have hP : MDifferentiableAt JFour (IPlane.prod IPlane) Φ.symm ((f ∘ cn.symm) e) := by
    rw [hbase]
    exact (Φ.symm.isLocalDiffeomorphAt JFour (IPlane.prod IPlane) ∞ hΦ).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp e hP (hs.mdifferentiableAt (by simp))
  rw [product_mfderiv_eq_fderiv,hbase] at hchain
  have hsourcechain := original_source_derivative_transport f hf γ hγ cn t (hsource t ht) v
  rw [hce] at hsourcechain
  change fderiv ℝ (Φ.symm ∘ (f ∘ cn.symm)) e
    (fderiv ℝ (sourceTransition γ cn) (t,0) v) = _
  rw [hchain]
  exact congrArg (mfderiv JFour (IPlane.prod IPlane) Φ.symm (f (γ t))) hsourcechain

/-- The clearing's actual source germ transports to the same coordinate
sheet germ. A global smoothness assumption on the cleared sphere is absent. -/
theorem coordinate_sheet_germ_of_source_germ
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f cleared : CellBoundary 3 → X)
    (c : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (e : ℂ) (he : e ∈ c.target) (hg : cleared =ᶠ[𝓝 (c.symm e)] f) :
    (Φ.symm ∘ cleared ∘ c.symm) =ᶠ[𝓝 e] (Φ.symm ∘ f ∘ c.symm) := by
  exact (hg.comp_tendsto ((c.symm.contMDiffOn.contMDiffAt (c.open_target.mem_nhds he)).continuousAt)).fun_comp Φ.symm

end Poincare4D.ActualOriginalSignedCornerCoordinates
