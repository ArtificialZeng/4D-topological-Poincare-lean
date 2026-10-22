import NativeSphereDifferential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming NormalTubeParallelTransversality TransverseSphereIntersections
open WholeWhitneyCollar ActualTransverseSphereCornerChart

def sphereChart (w : CellBoundary 3) : OpenPartialHomeomorph (CellBoundary 3) E2 where
  toPartialEquiv := extChartAt sphereModel w
  continuousOn_toFun := continuousOn_extChartAt w
  continuousOn_invFun := continuousOn_extChartAt_symm w
  open_source := isOpen_extChartAt_source w
  open_target := isOpen_extChartAt_target w

theorem exists_sphere_inverse (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) sphereModel ∞ γ)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) sphereModel γ (1/2))) :
    ∃ G : OpenPartialHomeomorph Plane (CellBoundary 3),
      ((1/2:ℝ),0)∈G.source ∧ EqOn G (gammaStrip γ) G.source ∧
      ContMDiffOn planeModel sphereModel ∞ G G.source ∧
      ContMDiffOn sphereModel planeModel ∞ G.symm G.target := by
  let p : Plane := (1/2,0)
  let H := gammaStrip γ
  let κ := sphereChart (H p)
  let ψ := κ ∘ H
  let U := H ⁻¹' κ.source
  have hH : ContMDiff planeModel sphereModel ∞ H := strip_smooth γ hγ
  have hU : IsOpen U := κ.open_source.preimage hH.continuous
  have hx : p∈U := mem_extChartAt_source (I:=sphereModel) (H p)
  have hψ : ContDiffOn ℝ ∞ ψ U := by
    intro z hz
    have hz' : H z∈(chartAt E2 (H p)).source := by simpa only [U,κ,sphereChart,mfld_simps] using hz
    have hκ := (contMDiffOn_extChartAt (I:=sphereModel) (n:=∞) (x:=H p) (H z) hz').contMDiffAt
      ((chartAt E2 (H p)).open_source.mem_nhds hz')
    exact ((hκ.comp z (hH.contMDiffAt)).contDiffAt).contDiffWithinAt
  have hD := strip_derivative_invertible γ hγ hr
  have hψD : (fderiv ℝ ψ p).IsInvertible := by
    have hd := represented_derivative_eq_written planeModel sphereModel H p
      (hH.mdifferentiableAt (by simp))
    have hi : (representDerivative (chartTangentEquiv planeModel p).symm
        (chartTangentEquiv sphereModel (H p))
        (mfderiv planeModel sphereModel H p)).IsInvertible :=
      (ContinuousLinearMap.isInvertible_equiv (f:=chartTangentEquiv sphereModel (H p))).comp
        (hD.comp (ContinuousLinearMap.isInvertible_equiv (f:=(chartTangentEquiv planeModel p).symm)))
    rw [hd] at hi
    simpa only [ψ,κ,sphereChart,writtenInExtChartAt,Function.comp_assoc,mfld_simps] using hi
  obtain ⟨J,hpJ,hJU,hJ,hJs,hJi⟩ := exists_smooth_ift_chart ψ hU hψ hx hψD
  let G := J.trans κ.symm
  have heq : EqOn G H G.source := by
    intro z hz
    change κ.symm (J z)=H z
    rw [hJ]
    exact κ.left_inv (hJU hz.1)
  refine ⟨G,⟨hpJ,?_⟩,heq,?_,?_⟩
  · change J p∈κ.target
    rw [hJ]
    exact κ.map_source hx
  · exact hH.contMDiffOn.congr heq
  · intro y hy
    have hκy : y∈κ.source := hy.1
    have hJy : κ y∈J.target := hy.2
    have hy' : y∈(chartAt E2 (H p)).source := by simpa only [κ,sphereChart,mfld_simps] using hκy
    have hc := (contMDiffOn_extChartAt (I:=sphereModel) (n:=∞) (x:=H p) y hy').contMDiffAt
      ((chartAt E2 (H p)).open_source.mem_nhds hy')
    have hj := (hJi (κ y) hJy).contDiffAt (J.open_target.mem_nhds hJy)
    exact (hj.contMDiffAt.comp y hc).contMDiffWithinAt
end Poincare4D.ActualNativeTwistRoom
