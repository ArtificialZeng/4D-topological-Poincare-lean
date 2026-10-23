import NativeAdaptedStationaryTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualNativeAdaptedStationaryChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- The normed product and literal product manifold models describe the same
smooth maps, with the charted-space instance equality made explicit. -/
theorem productModel_contMDiffOn_iff_contDiffOn (f : FourSpace → FourSpace) (U : Set FourSpace) :
    ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ f U ↔ ContDiffOn ℝ ∞ f U := by
  change ContMDiffOn (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane)) (𝓘(ℝ,Plane).prod 𝓘(ℝ,Plane)) ∞ f U ↔ _
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  exact contMDiffOn_iff_contDiffOn

/-- Both representatives and both domains are retained by the model conversion. -/
def productModelChart
    (E : PartialDiffeomorph 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) FourSpace FourSpace ∞) :
    PartialDiffeomorph (IPlane.prod IPlane) (IPlane.prod IPlane) FourSpace FourSpace ∞ where
  __ := E.toOpenPartialHomeomorph
  contMDiffOn_toFun := (productModel_contMDiffOn_iff_contDiffOn E E.source).mpr E.contMDiffOn.contDiffOn
  contMDiffOn_invFun := (productModel_contMDiffOn_iff_contDiffOn E.symm E.target).mpr E.symm.contMDiffOn.contDiffOn

/-- Ambient inverse coordinates are smooth only on the true input target domain. -/
theorem contDiffOn_inverse_coordinates
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (d : Plane → X) (U : Set Plane) (hd : ContMDiffOn IPlane JFour ∞ d U)
    (hmap : MapsTo d U Φ.target) : ContDiffOn ℝ ∞ (Φ.symm ∘ d) U := by
  have hc := Φ.symm.contMDiffOn.comp hd hmap
  have hs : ContMDiffOn IPlane 𝓘(ℝ,FourSpace) ∞ (Φ.symm ∘ d) U :=
    (contMDiffOn_prod_module_iff _).mpr ((contMDiffOn_prod_iff _).mp hc)
  exact hs.contDiffOn

end Poincare4D.ActualNativeAdaptedStationaryChart
