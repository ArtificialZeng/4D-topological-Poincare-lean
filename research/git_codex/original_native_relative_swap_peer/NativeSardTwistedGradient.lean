import NativeRelativeSard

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

/-- The actual Sard witness feeds a genuine compactly supported INTERIOR
twist of the original gradient. Complete native flow is re-produced, not
assumed, and the literal physical ends retain tangency. Sphere disjointness
is a subsequent obligation, not a hidden input or an asserted conclusion. -/
theorem exists_native_sard_twisted_gradient
    {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)
    (hg:ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (htan:TangentToEnds U (toNativeField D.V))
    (hint:∀p hp x,x∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→
      nativeModel.IsInteriorPoint x)
    {p q:CappedCylinder (U:Set P)} (hp:p∈crit) (hq:q∈crit)
    {ε c η ρ:ℝ} (hε:0<ε) (hη:0<η) (hρ:0<ρ)
    (hεR:2*ε≤(D.chart q hq).R^2) (hηc:g p+η≤c) (hcq:c≤g q-ε)
    (hlev:∀y,g y∈Icc (g p+η) (g q-ε)→∀p' hp',y∉D.smallBall p' hp')
    (hidx:(D.chart q hq).k<(D.chart p hp).k)
    (hsupp:2*η+18*ρ^2/η<(D.chart p hp).R^2)
    (hηrm:η≤D.rm p hp^2) (hr₀η:4*(D.chart p hp).r₀^2<η) :
    ∃ (z:EuclideanSpace ℝ (Fin (D.chart p hp).k))
      (D':GradientLikeStrip fiveModel g a b crit) (_F':RelativeGradientFlow D'),
      ‖z‖<ρ ∧ z∉F.sardMap p hq ε c η hp '' F.sardDom p hq ε c η hp ∧
      D'=GradientLikeStrip.twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
        hg hη hρ hsupp hηrm hr₀η ∧ D'.chart=D.chart ∧
      (∀x,x∉(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'→D'.V x=D.V x) ∧
      (∀x,dfV fiveModel g D'.V x=dfV fiveModel g D.V x) ∧
      TangentToEnds U (toNativeField D'.V) := by
  obtain ⟨z,hz,havoid⟩ := F.exists_sard_z hg hε hη hεR hηc hcq hlev hidx hρ
  let D' := GradientLikeStrip.twisted (D:=D) (p:=p) (hp:=hp) (z:=z)
    hg hη hρ hsupp hηrm hr₀η
  have heq (x:CappedCylinder (U:Set P))
      (hx:x∉(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') : D'.V x=D.V x :=
    GradientLikeStrip.twistedV_of_notMem (D:=D) (p:=p) (hp:=hp) (η:=η) (ρ:=ρ) (z:=z) hx
  have htan' : TangentToEnds U (toNativeField D'.V) := by
    intro x hx
    have hbdy : x∈nativeModel.boundary (CappedCylinder (U:Set P)) := by
      rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
      exact hx
    have hnot : x∉(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
      intro hm
      exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (hint p hp x hm) hbdy
    have hfield : toNativeField D'.V x=toNativeField D.V x :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (heq x hnot)
    rw [hfield]
    exact htan x hx
  obtain ⟨F'⟩ := exists_relative_gradient_flow D' htan'
  exact ⟨z,D',F',hz,havoid,rfl,rfl,heq,
    fun x=>GradientLikeStrip.dfV_twistedV (D:=D) (p:=p) (hp:=hp) (z:=z) hg hη hρ hsupp x,
    htan'⟩

end Poincare4D.NativeRelativeCriticalSwap
