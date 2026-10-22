import PrescribedBandMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.PrescribedBandConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets PrescribedBandMain
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem exact_raw_field_target :
    actualPrescribedBandFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  PrescribedBandField.actualPrescribedBandFieldTarget_holds

theorem exact_raw_transport_target :
    actualPrescribedRegularBandTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  actualPrescribedRegularBandTarget_holds

/-- Expanded ORIGINAL consumer: inputs contain no desired flow, normalized
placement, RatePlacement, common-level path, or chosen band field. -/
theorem expanded_original_prescribed_band_consumer
    (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (hlo : lo<hi)
    (R : RegularBand U g lo hi) (a b : ℝ) (y0 y1 : CappedCylinder (U:Set P))
    (hy0 : g y0=a) (hy1 : g y1=b)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hs0 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _)))
    (hs1 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _)))
    (O0 O1 : Set (CappedCylinder (U:Set P))) (ho0 : IsOpen O0) (ho1 : IsOpen O1)
    (hcontains0 : y0∈O0) (hcontains1 : y1∈O1) (hdis : Disjoint O0 O1)
    (hint0 : ∀x∈O0,nativeModel.IsInteriorPoint x) (hint1 : ∀x∈O1,nativeModel.IsInteriorPoint x)
    (hband0 : ∀x∈O0,g x∈Ioo lo hi) (hband1 : ∀x∈O1,g x∈Ioo lo hi)
    (hpos0 : ∀x∈O0,0<modelSpeed g X0 x) (hpos1 : ∀x∈O1,0<modelSpeed g X1 x) :
    ∃ (A : PrescribedField g lo hi y0 y1 X0 X1 O0 O1)
      (B : SmoothTransportFamily U g D₀.smooth lo hi R)
      (c : ℝ) (x0 x1 : CappedCylinder (U:Set P)),
      B.dynamics.field=A.new.V ∧ c∈Ioo lo hi ∧
      x0=B.dynamics.flow y0 (a-c) ∧ x1=B.dynamics.flow y1 (b-c) ∧
      g x0=c ∧ g x1=c ∧
      B.dynamics.flow x0 (c-a)=y0 ∧ B.dynamics.flow x1 (c-b)=y1 ∧
      RatePlacement B.dynamics a b c x0 x1 X0 X1 A.H0 A.H1 ∧
      (∀x,g x∈Icc lo hi→(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (B.dynamics.field x) : ℝ)= -1) ∧
      IsCompact (tsupport B.dynamics.field) ∧
      (∀x,IsMIntegralCurve (B.dynamics.flow x) B.dynamics.field) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun q : ℝ×CappedCylinder (U:Set P)=>B.dynamics.flow q.2 q.1) ∧
      (∀x t,(B.dynamics.flow x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (B.dynamics.flow x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) := by
  let h : OriginalRooms g lo hi y0 y1 X0 X1 O0 O1 :=
    ⟨hs0,hs1,ho0,ho1,hcontains0,hcontains1,hdis,hint0,hint1,hband0,hband1,hpos0,hpos1⟩
  obtain ⟨A,B,c,x0,x1,hf,hc,hx0,hx1,hg0,hg1,hback0,hback1,hp⟩ :=
    actualPrescribedRegularBandTarget_holds D₀ lo hi hlo R a b y0 y1 hy0 hy1 X0 X1 O0 O1 h
  refine ⟨A,B,c,x0,x1,hf,hc,hx0,hx1,hg0,hg1,hback0,hback1,hp,?_,
    B.dynamics.compact_support,B.dynamics.integral,B.dynamics.smooth,B.dynamics.ends⟩
  intro x hx
  rw [hf]
  exact A.new.rate x hx

#print axioms exact_raw_field_target
#print axioms exact_raw_transport_target
#print axioms expanded_original_prescribed_band_consumer
end Poincare4D.PrescribedBandConsumers
