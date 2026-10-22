import CompactBandMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CompactBandConsumers
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap RegularLevelSmoothTransport VariableRateSpeedTargets PrescribedBandTargets
open CompactBandTargets CompactBandMain
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

theorem exact_raw_field_target :
    compactPrescribedBandFieldTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  CompactBandField.compactPrescribedBandFieldTarget_holds

theorem exact_raw_transport_target :
    compactPrescribedRegularBandTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) :=
  compactPrescribedRegularBandTarget_holds

/-- Actual original consumer exposes full OPEN neighborhoods of ENTIRE Ki,
not just a point in each Ki. No cutoff/flow/matching certificate is input. -/
theorem expanded_original_whole_compact_consumer
    (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (hlo : lo<hi)
    (R : RegularBand U g lo hi) (K0 K1 : Set (CappedCylinder (U:Set P)))
    (hK0 : IsCompact K0) (hK1 : IsCompact K1)
    (X0 X1 : (x : CappedCylinder (U:Set P))→TangentSpace nativeModel x)
    (hs0 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X0 x⟩ : TangentBundle nativeModel _)))
    (hs1 : ContMDiff nativeModel nativeModel.tangent ∞ (fun x=>(⟨x,X1 x⟩ : TangentBundle nativeModel _)))
    (O0 O1 : Set (CappedCylinder (U:Set P))) (hsub0 : K0⊆O0) (hsub1 : K1⊆O1)
    (ho0 : IsOpen O0) (ho1 : IsOpen O1) (hdis : Disjoint O0 O1)
    (hint0 : ∀x∈O0,nativeModel.IsInteriorPoint x) (hint1 : ∀x∈O1,nativeModel.IsInteriorPoint x)
    (hband0 : ∀x∈O0,g x∈Ioo lo hi) (hband1 : ∀x∈O1,g x∈Ioo lo hi)
    (hpos0 : ∀x∈O0,0<modelSpeed g X0 x) (hpos1 : ∀x∈O1,0<modelSpeed g X1 x) :
    ∃ (A : CompactPlacement g lo hi K0 K1 X0 X1 O0 O1)
      (B : SmoothTransportFamily U g D₀.smooth lo hi R),
      B.dynamics.field=A.new.V ∧
      IsOpen A.H0 ∧ IsOpen A.H1 ∧ K0⊆A.H0 ∧ K1⊆A.H1 ∧
      (∀x∈A.H0,B.dynamics.field x=(modelSpeed g X0 x)⁻¹ • X0 x) ∧
      (∀x∈A.H1,B.dynamics.field x=(modelSpeed g X1 x)⁻¹ • X1 x) ∧
      (∀x∈K0,X0 x=modelSpeed g X0 x • B.dynamics.field x) ∧
      (∀x∈K1,X1 x=modelSpeed g X1 x • B.dynamics.field x) ∧
      (∀x,g x∈Icc lo hi→(mfderiv nativeModel 𝓘(ℝ,ℝ) g x (B.dynamics.field x) : ℝ)= -1) ∧
      IsCompact (tsupport B.dynamics.field) ∧
      (∀x,IsMIntegralCurve (B.dynamics.flow x) B.dynamics.field) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun q : ℝ×CappedCylinder (U:Set P)=>B.dynamics.flow q.2 q.1) ∧
      (∀x t,(B.dynamics.flow x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (B.dynamics.flow x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) := by
  let h : CompactRooms g lo hi K0 K1 X0 X1 O0 O1 :=
    ⟨hs0,hs1,hK0,hK1,hsub0,hsub1,ho0,ho1,hdis,hint0,hint1,hband0,hband1,hpos0,hpos1⟩
  obtain ⟨A,B,hf⟩ := compactPrescribedRegularBandTarget_holds D₀ lo hi hlo R K0 K1 X0 X1 O0 O1 h
  refine ⟨A,B,hf,A.open0,A.open1,A.contains0,A.contains1,?_,?_,?_,?_,?_,
    B.dynamics.compact_support,B.dynamics.integral,B.dynamics.smooth,B.dynamics.ends⟩
  · intro x hx
    rw [hf]
    exact A.normalized0 x hx
  · intro x hx
    rw [hf]
    exact A.normalized1 x hx
  · intro x hx
    rw [hf,A.normalized0 x (A.contains0 hx),smul_smul,
      mul_inv_cancel₀ (ne_of_gt (hpos0 x (hsub0 hx))),one_smul]
  · intro x hx
    rw [hf,A.normalized1 x (A.contains1 hx),smul_smul,
      mul_inv_cancel₀ (ne_of_gt (hpos1 x (hsub1 hx))),one_smul]
  · intro x hx
    rw [hf]
    exact A.new.rate x hx

/-- Nonvacuous empty-case check: no original room points or nonempty
compact sets are needed, and empty rooms force literal no modification. -/
theorem empty_rooms_and_compacts_consumer
    (D₀ : OriginalMorseData U g f₀ f₁) (lo hi : ℝ) (hlo : lo<hi)
    (R : RegularBand U g lo hi) :
    ∃ (A : CompactPlacement g lo hi ∅ ∅ (fun _=>0) (fun _=>0) ∅ ∅)
      (B : SmoothTransportFamily U g D₀.smooth lo hi R),
      B.dynamics.field=A.new.V ∧ B.dynamics.field=A.old.V := by
  have hz : ContMDiff nativeModel nativeModel.tangent ∞
      (fun x : CappedCylinder (U:Set P)=>(⟨x,(0 : TangentSpace nativeModel x)⟩ : TangentBundle nativeModel _)) :=
    Bundle.contMDiff_zeroSection (IB:=nativeModel) ℝ (TangentSpace nativeModel)
  have h : CompactRooms g lo hi ∅ ∅ (fun _=>0) (fun _=>0) ∅ ∅ := by
    refine ⟨hz,hz,isCompact_empty,isCompact_empty,empty_subset _,empty_subset _,
      isOpen_empty,isOpen_empty,by simp,?_,?_,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨A,B,hf⟩ := compactPrescribedRegularBandTarget_holds D₀ lo hi hlo R ∅ ∅
    (fun _=>0) (fun _=>0) ∅ ∅ h
  have hp : A.patch=∅ := subset_empty_iff.mp (by simpa using A.subsetPatch)
  refine ⟨A,B,hf,?_⟩
  funext x
  rw [hf]
  exact A.unchanged x (by rw [hp];simp)

#print axioms exact_raw_field_target
#print axioms exact_raw_transport_target
#print axioms expanded_original_whole_compact_consumer
#print axioms empty_rooms_and_compacts_consumer
end Poincare4D.CompactBandConsumers
