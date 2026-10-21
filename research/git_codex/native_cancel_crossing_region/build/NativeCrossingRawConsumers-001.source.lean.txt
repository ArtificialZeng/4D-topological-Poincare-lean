import NativeCrossingRegionHitCore

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegionExamples
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P]

/-- Exact raw frozen antitone consumer; the only temporary hypothesis is the
unchanged DS-203 frozen Prop. -/
theorem exact_raw_antitone_consumer
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCrossingLyapunovAntitoneTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCrossingRegionCore.nativeCrossingLyapunovAntitoneTarget_of_high Hhigh

/-- Exact raw frozen hit consumer; no successful orbit or face certificate
is an extra hypothesis. -/
theorem exact_raw_hit_consumer
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeCrossingRegionHitTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  NativeCrossingRegionCore.nativeCrossingRegionHitTarget_of_high Hhigh

/-- Same actual Phi and one supplied rhoS, at a literal p-chart annulus
point: the full closed crossing stay is produced along with the exit hit. -/
theorem actual_chart_annulus_hit_consumer
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b))
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (G : NativeGood C K hg hε hchart hlt)
    (ρs : ℝ) (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (hcut : ∀ z : Fin 5→ℝ,morseNorm 5 z≤ρs → 9/10≤CancelModel.ψp C.data.ρA C.data.ρB z)
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (parameters C K hg hε hchart hlt).field)
    (y : Fin 5→ℝ) (hyA : ρs≤morseNorm 5 y) (hyB : morseNorm 5 y≤C.data.ρB) :
    ∃ t : ℝ,0≤t ∧ Φ t ((D.chart p hp).χ y)∈crossingExitSet C K hg hε hchart hlt ρs ∧
      ∀ s∈Icc 0 t,Φ s ((D.chart p hp).χ y)∈crossingRegion C K hg hε hchart hlt ρs :=
  exact_raw_hit_consumer Hhigh D F hg hp hq hε hchart hlt C K G ρs hAs hsB hcut Φ hΦ _
    (Or.inl (Or.inl ⟨y,⟨hyA,hyB⟩,rfl⟩))

#print axioms exact_raw_antitone_consumer
#print axioms exact_raw_hit_consumer
#print axioms actual_chart_annulus_hit_consumer
end Poincare4D.NativeRelativeCriticalSwap.CrossingRegionExamples
end
