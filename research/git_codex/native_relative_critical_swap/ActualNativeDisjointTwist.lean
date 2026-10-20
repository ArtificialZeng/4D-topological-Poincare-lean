import NativeSardTwistedGradient
import NativeTwistedSphereDisjoint

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFlow NativeBoundaryFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual original-flow Sard perturbation with genuine common-level sphere
separation. Both the Sard parameter and the complete end-tangent perturbed
flow are constructed internally. This is the sphere-separation stage of
relative general position, not a critical-value swap theorem. -/
theorem exists_native_disjoint_twisted_gradient
    {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (hg:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (htan:TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {p q:CappedCylinder (U:Set P)} (hp:p∈crit) (hq:q∈crit)
    {ε c η ρ:ℝ} (hε:0<ε) (hη:0<η) (hρ:0<ρ)
    (hεη:ε≤η/2) (hr₀ε:(D.chart p hp).r₀^2≤8*ε)
    (hB:2*η+ρ^2/ε<D.rm p hp^2)
    (hεR:2*ε≤(D.chart q hq).R^2) (hc:g p+η<c) (hcq:c<g q-ε)
    (hlev:∀y,g y∈Icc (g p+η) (g q-ε)→∀p' hp',y∉D.smallBall p' hp')
    (hidx:(D.chart q hq).k<(D.chart p hp).k)
    (hsupp:2*η+18*ρ^2/η<(D.chart p hp).R^2)
    (hηrm:η≤D.rm p hp^2) (hr₀η:4*(D.chart p hp).r₀^2<η) :
    ∃ (z:EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D':GradientLikeStrip fiveModel g a b crit) (F':RelativeGradientFlow D'),
      ‖z‖<ρ ∧ z∉F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp ∧
      D'=GradientLikeStrip.twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
        hg hη hρ hsupp hηrm hr₀η ∧ D'.chart=D.chart ∧
      (∀x,x∉(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→D'.V x=D.V x) ∧
      (∀x,dfV fiveModel g D'.V x=dfV fiveModel g D.V x) ∧
      TangentToEnds U (toNativeField D'.V) ∧
      Disjoint (F'.rightSphere p hp ε c) (F'.leftSphere q hq ε c) := by
  obtain ⟨z,D',F',hz,havoid,hD,hchart,houtside,hrate,htan'⟩ :=
    exists_native_sard_twisted_gradient F hg htan hint hp hq hε hη hρ
      hεR hc.le hcq.le hlev hidx hsupp hηrm hr₀η
  subst D'
  exact ⟨z,_,F',hz,havoid,rfl,hchart,houtside,hrate,htan',
    disjoint_spheres_twisted (F:=F) (Ft:=F') hg hη hρ hsupp hηrm hr₀η
      hq hε hεη hr₀ε hz.le hB hεR hc hcq hlev havoid⟩

end Poincare4D.NativeRelativeCriticalSwap
