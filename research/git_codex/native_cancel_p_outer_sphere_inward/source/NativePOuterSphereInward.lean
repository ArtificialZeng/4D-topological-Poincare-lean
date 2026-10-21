import NativePRadialSign

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.POuterSphereInward
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-! ## The literal rate is linear in the velocity -/


open GoodCancelConsts
/-- Actual outer p-sphere inward velocity on the angular face. This is
reference CancelFlow1817, with the same physical W/C/K/field. -/
theorem outer_sphere_dot_negative [T2Space P]
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (G : NativeGood C K hg hε hchart hlt)
    {y : Fin 5→ℝ} (hyN : morseNorm 5 y=C.data.ρB)
    (hB : K.τ^2/4≤CancelModel.axialDefect C.e₁ y) :
    CancelModel.dot y (PChartFlowRates.actualPVelocity
      (GoodCancelConsts.parameters C K hg hε hchart hlt) y)<0 := by
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  obtain ⟨ρs,hAs,hsB,-,hw⟩ :=
    PAngularControl.nativePAngularControlTarget_holds D F hg hp hq hε hchart hlt C K G
  have hAB : C.data.ρA<C.data.ρB := hAs.trans_lt hsB
  have hA : 0<C.data.ρA := C.data.rhoA_pos
  have hN : 0<morseNorm 5 y := by rw [hyN];exact hA.trans hAB
  have hθ : 0<ModelField.theta k.rp y := ModelField.theta_pos (D.chart p hp).hr₀ y
  have hθN : 0<ModelField.theta k.rp y*morseNorm 5 y^2 := mul_pos hθ (sq_pos_of_pos hN)
  have hψ : CancelModel.ψp C.data.ρA C.data.ρB y=0 :=
    CancelModel.ψp_eq_zero hA.le hAB hyN.ge
  have hψk : CancelModel.ψp k.ρA k.ρB y=0 := by
    change CancelModel.ψp (rhoA D hp hq ε) (rhoB D hp hq ε) y=0
    rw [←C.rhoA_eq,←C.rhoB_eq]
    exact hψ
  have hpM0 : k.pModel y=0 := by
    change (k.mprime*(CancelModel.βp k.middle.δ k.τ k.e₁ y*
      CancelModel.ψp k.ρA k.ρB y))•C.e₁=0
    rw [hψk]
    simp
  have hM : ModelField.modelField 0 k.rp y = -(ModelField.theta k.rp y•y) :=
    CancelModel.modelField_index_zero _ _
  change CancelModel.dot y (PChartFlowRates.actualPVelocity k y)<0
  unfold PChartFlowRates.actualPVelocity
  split_ifs with hT
  · have hys : morseNorm 5 y≤ρs ∨
        (ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧ K.τ^2/4≤CancelModel.axialDefect C.e₁ y) :=
      Or.inr ⟨by rw [hyN];exact hsB.le,hyN.le,hB⟩
    have hw' : k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y)≤1/10 := by
      have h := hw y hys
      unfold PAngularControlTargets.pReversalWeight at h
      split_ifs at h with h'
      · exact h
      · exact False.elim (h' hT)
    have hc₂lh : k.middle.c₂∈Ioo (k.middle.c₁-k.middle.η) (k.middle.c₂+k.middle.η) :=
      ⟨by linarith [k.middle.hc,k.middle.hη],by linarith [k.middle.hη]⟩
    have hyrm : morseNorm 5 y<D.rm p hp := by rw [hyN];exact C.data.right
    have hZsum : ∑ i,y i*k.pChartZ y i=0 :=
      CancelHdB.pChartZ_orth F hp hq hg k.middle.hν k.middle.hc₂ k.middle.hreg
        k.middle.hc₂ab hc₂lh C.data.hkp hyrm hT.1
    have hZ : CancelModel.dot y (k.pChartZ y)=0 := by
      rw [PBallNonzero.pb_dot_eq_sum]
      exact hZsum
    rw [hM,hpM0]
    simp only [CancelModel.dot_add_right,
      CancelModel.dot_smul_right,CancelModel.dot_neg_right,CancelModel.dot_self,hZ,
      mul_zero,add_zero]
    have hf : 0<1-2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y)) := by
      linarith
    have hneg := neg_neg_of_pos (mul_pos hf hθN)
    nlinarith
  · rw [hM,hpM0]
    simpa only [CancelModel.dot_add_right,CancelModel.dot_zero_right,
      CancelModel.dot_neg_right,CancelModel.dot_smul_right,CancelModel.dot_self,add_zero]
      using neg_neg_of_pos hθN

#print axioms outer_sphere_dot_negative
end Poincare4D.NativeRelativeCriticalSwap.POuterSphereInward
