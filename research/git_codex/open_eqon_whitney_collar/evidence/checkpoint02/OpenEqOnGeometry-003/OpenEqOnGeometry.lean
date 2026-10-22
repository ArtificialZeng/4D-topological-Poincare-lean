import OpenEqOnEdge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.OpenEqOnWhitneyCollar
open ActualMatchedWhitneyCollar
open SmoothSignedWhitneyBoundaries
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

theorem edgeZeroOpen_isOpen (δ η : ℝ) : IsOpen (edgeZeroOpen δ η) :=
  (edgeRibbonDomain δ η).isOpen.inter (isOpen_Iio.preimage continuous_snd)
theorem edgeMiddleOpen_isOpen (δ η : ℝ) : IsOpen (edgeMiddleOpen δ η) :=
  (edgeRibbonDomain δ η).isOpen.inter (isOpen_Ioo.preimage continuous_snd)
theorem edgeOneOpen_isOpen (δ η : ℝ) : IsOpen (edgeOneOpen δ η) :=
  (edgeRibbonDomain δ η).isOpen.inter (isOpen_Ioi.preimage continuous_snd)

/-- Exact cover of the original positive-width edge domain. -/
theorem edgeOpen_cover {δ η : ℝ} (hη : 0<η) :
    (edgeRibbonDomain δ η : Set Plane) = (edgeZeroOpen δ η∪edgeMiddleOpen δ η)∪edgeOneOpen δ η := by
  apply Subset.antisymm
  · intro z hz
    by_cases h0 : z.2<3*η/4
    · exact Or.inl (Or.inl ⟨hz,h0⟩)
    by_cases h1 : 1-3*η/4<z.2
    · exact Or.inr ⟨hz,h1⟩
    exact Or.inl (Or.inr ⟨hz,⟨by linarith,by linarith⟩⟩)
  · rintro z ((hz|hz)|hz) <;> exact hz.1

/-- Actual local equality, hence native mfderiv equality, on an OPEN set. -/
theorem mfderiv_eq_of_open_eqOn {U : Set Plane} (hU : IsOpen U)
    {f g : Plane→X} (he : EqOn f g U) {z : Plane} (hz : z∈U) :
    mfderiv planeModel (𝓡∂ 4) f z=mfderiv planeModel (𝓡∂ 4) g z := by
  have hlocal : f =ᶠ[𝓝 z] g := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact he hy
  exact hlocal.mfderiv_eq

theorem EdgeOpenIdentities.mfderiv_zero {r η δ : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane}
    {E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁} {H₀ HM H₁ : Plane→X}
    (h : EdgeOpenIdentities E H₀ HM H₁) {z : Plane} (hz : z∈edgeZeroOpen δ η) :
    mfderiv planeModel (𝓡∂ 4) E.map z=mfderiv planeModel (𝓡∂ 4) H₀ z :=
  mfderiv_eq_of_open_eqOn (edgeZeroOpen_isOpen δ η) h.zero hz

theorem EdgeOpenIdentities.mfderiv_middle {r η δ : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane}
    {E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁} {H₀ HM H₁ : Plane→X}
    (h : EdgeOpenIdentities E H₀ HM H₁) {z : Plane} (hz : z∈edgeMiddleOpen δ η) :
    mfderiv planeModel (𝓡∂ 4) E.map z=mfderiv planeModel (𝓡∂ 4) HM z :=
  mfderiv_eq_of_open_eqOn (edgeMiddleOpen_isOpen δ η) h.middle hz

theorem EdgeOpenIdentities.mfderiv_one {r η δ : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {a : NormalBall r} {γ : ℝ→CellBoundary 3} {K₀ K₁ : Plane→X} {params₀ params₁ : Plane→Plane}
    {E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁} {H₀ HM H₁ : Plane→X}
    (h : EdgeOpenIdentities E H₀ HM H₁) {z : Plane} (hz : z∈edgeOneOpen δ η) :
    mfderiv planeModel (𝓡∂ 4) E.map z=mfderiv planeModel (𝓡∂ 4) H₁ z :=
  mfderiv_eq_of_open_eqOn (edgeOneOpen_isOpen δ η) h.one hz

end Poincare4D.OpenEqOnWhitneyCollar
