import NativeCanonicalFieldPackage

/-! Completeness on the original capped manifold with its actual boundary.
The boundary tangency is derived from the old relative flow; no boundaryless
model, successful new flow, or local existence certificate is an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelCompleteFlow
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Manifold
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFlow NativeBoundaryFlow BoundaryCompatibleSeed
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- The given old complete relative flow forces its field to be tangent to
both actual physical ends. -/
theorem old_field_tangent {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D) :
    TangentToEnds U (toNativeField D.V) := by
  have hheight : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (height U) :=
    contMDiff_subtypeVal_Icc.comp
      (contMDiff_snd.comp (contMDiff_subtype_val (U:=CappedBoundary.cappedOpen U)))
  intro x hx
  have hc : height U ∘ (fun t => F.flow t x) = fun _ : ℝ => height U x := by
    funext t
    rcases hx with hb | ht
    · obtain ⟨z,hz⟩ := hb
      obtain ⟨w,hw⟩ := (F.ends x t).1.mpr ⟨z,hz⟩
      rw [Function.comp_apply, ← hw, ← hz]
      rfl
    · obtain ⟨z,hz⟩ := ht
      obtain ⟨w,hw⟩ := (F.ends x t).2.mpr ⟨z,hz⟩
      rw [Function.comp_apply, ← hw, ← hz]
      rfl
  have hd := (hheight (F.flow 0 x)).mdifferentiableAt (by simp)
    |>.hasMFDerivAt.comp 0 (F.native_integral x 0)
  have hleft : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (height U ∘ (fun t => F.flow t x)) 0=0 := by
    rw [hc]
    exact mfderiv_const
  have he := hleft.symm.trans hd.mfderiv
  have he1 := congrArg (fun L => NormedSpace.fromTangentSpace
    (height U (F.flow 0 x)) (L (1:ℝ))) he
  have hz : NormedSpace.fromTangentSpace (height U (F.flow 0 x))
      ((mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) (F.flow 0 x))
        (toNativeField D.V (F.flow 0 x)))=0 := by
    convert! he1.symm using 1;
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    change _=(1:ℝ)*_
    ring
  convert! hz using 1
  exact congrArg (fun y => NormedSpace.fromTangentSpace (height U y)
    ((mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) y) (toNativeField D.V y)))
    (F.initial x).symm


/-- Compact smooth perturbations agreeing with the old field on the two ends
have complete integral curves on the literal original five-coordinate W. -/
theorem complete_of_end_agreement {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (S : (x:CappedCylinder (U:Set P))→TangentSpace fiveModel x)
    (hs : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,S x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))))
    (hc : IsCompact (tsupport S))
    (hend : ∀x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), S x=D.V x) :
    ∀x, ∃γ:ℝ→CappedCylinder (U:Set P), γ 0=x ∧ IsMIntegralCurve γ S := by
  have htan : TangentToEnds U (toNativeField S) := by
    intro x hx
    change NormedSpace.fromTangentSpace _
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x
        (mfderiv fiveModel nativeModel (modelChange U).symm x (S x)))=0
    rw [hend x hx]
    exact old_field_tangent F x hx
  intro x
  obtain ⟨γ,hγ0,hγ⟩ := exists_capped_global_integralCurve U (toNativeField S)
    (toNativeField_smooth S hs) htan (toNativeField_compact S hc) x
  exact ⟨γ,hγ0,integralCurve_five_of_native S γ hγ⟩

/-- SAME canonical C and SAME assembled field: all compactness and endpoint
conditions are derived from the original raw quantitative data. -/
theorem canonical_field_complete {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε) :
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∀x, ∃γ:ℝ→CappedCylinder (U:Set P), γ 0=x ∧ IsMIntegralCurve γ k.field := by
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hac : a≤k.middle.c₁-k.middle.η/2 := by
    change a≤g p+C.cone.data.γ-bufferEta D hp hq ε/2
    rw [C.cone.gamma_eq]
    have H : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
    linarith
  have hdb : k.middle.c₂+k.middle.η/2≤b := by
    change g q-C.cone.data.ν+bufferEta D hp hq ε/2≤b
    rw [C.cone.nu_eq]
    have H : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
    linarith
  have hslab := NativeCompactGradientSlab.isCompact_heightSlab D hg hac hdb
  exact complete_of_end_agreement F k.field k.contMDiff_field
    (k.isCompact_tsupport_field hslab) (fun x hx => k.field_eq_old_on_ends hx)
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelCompleteFlow
