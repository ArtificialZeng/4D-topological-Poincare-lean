import NativeRelativeCancelModification

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open NativeCancelTimeCalculus NativeCancelCollars NativeCancelModificationTargets

/-- Exact frozen raw R consumer, without an end-agreement or reach premise. -/
theorem exact_raw_relative_target [T2Space P] :
    NativeRelativeCancelModificationTargets.nativeRelativeCancelModificationTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeRelativeCancelModification.nativeRelativeCancelModificationTarget_holds

/-- Expanded original raw data, with the SAME supplied Phi. Both literal
physical-face parametrizations are fixed, including their points INSIDE the
original open height strip. No endpoint-height restriction is assumed. -/
theorem expanded_raw_physical_end_consumer [T2Space P]
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hcurve : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (parameters C K hg hε hchart hlt).field) :
    ∃ g' : CappedCylinder (U:Set P)→ℝ,
      ModifiedWithin g a b g' ∧ MorseStrip fiveModel g' a b ∧
      (∀ x,g' x∈Ioo a b → ¬IsCriticalPointAt fiveModel g' x) ∧
      (∀ u : P,g' (bottom (U:Set P) u)=g (bottom (U:Set P) u)) ∧
      (∀ u : U,g' (top (U:Set P) u)=g (top (U:Set P) u)) ∧
      (∀ u : P,g (bottom (U:Set P) u)∈Ioo a b → g' (bottom (U:Set P) u)=g (bottom (U:Set P) u)) ∧
      (∀ u : U,g (top (U:Set P) u)∈Ioo a b → g' (top (U:Set P) u)=g (top (U:Set P) u)) := by
  obtain ⟨g',hmod,hmorse,hcrit,hend⟩ := exact_raw_relative_target D F hg hp hq hε hchart hlt C K G Φ hcurve
  refine ⟨g',hmod,hmorse,hcrit,?_,?_,?_,?_⟩
  · exact fun u=>hend _ (Or.inl ⟨u,rfl⟩)
  · exact fun u=>hend _ (Or.inr ⟨u,rfl⟩)
  · exact fun u _=>hend _ (Or.inl ⟨u,rfl⟩)
  · exact fun u _=>hend _ (Or.inr ⟨u,rfl⟩)

#print axioms exact_raw_relative_target
#print axioms expanded_raw_physical_end_consumer
end Poincare4D.NativeRelativeCriticalSwap.NativeRelativeCancelConsumers
