import NativeCrossingExceptional
import NativeActualPBallField
import NativeQAxisSignedVelocity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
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
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε< D.rm r hr^2)
  (hlt : g p+2*ε< g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K


open NativeQChartFlowODETargets

theorem p_height {z : CappedCylinder (U:Set P)} (hz : z∈pBall C) :
    g z=g p+morseNorm 5 ((D.chart p hp).χ.symm z)^2/2 := by
  have hs := pBall_inverse_sq D F hg hp hq hε hchart hlt C K hz
  have hform := LevelTransition.index_zero_level (hkp:=C.data.hkp) hp
    (((k).norm_lt_rm_of_sq_lt_three_ε hp hs).le.trans (D.hrm p hp).2)
  rwa [(D.chart p hp).χ.right_inv (pBall_target D F hg hp hq hε hchart hlt C K hz)] at hform

include G in
theorem q_height {z : CappedCylinder (U:Set P)} (hz : z∈qBall C) :
    g z=g q+(‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm z)‖^2-
      CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z)^2)/2 := by
  have hb := qBall_inverse D F hg hp hq hε hchart hlt C K G hz
  have hf := (D.chart q hq).hnorm _ (((k).norm_lt_rm_of_sq_lt_three_ε hq hb.1).le.trans (D.hrm q hq).2)
  rw [hb.2,morseNormalForm_split,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq] at hf
  convert! hf using 1 <;> ring

include G in
theorem height_deriv_p0 (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈pBall C) :
    HasDerivAt (fun t=>g (Φ t z))
      (CancelModel.dot ((D.chart p hp).χ.symm z)
        (PChartFlowRates.actualPVelocity (k) ((D.chart p hp).χ.symm z))) 0 := by
  have hd := PFirstAxialEntry.morseNormSq_rate (k) Φ hΦ z 0 (by change Φ 0 z∈pBall C; simpa only [Φ.map_zero_apply] using hz)
  simp only [Φ.map_zero_apply] at hd
  have hh := (hd.div_const 2).const_add (g p)
  have he : (fun t=>g p+morseNorm 5 ((D.chart p hp).χ.symm (Φ t z))^2/2)=ᶠ[𝓝 (0:ℝ)]
      (fun t=>g (Φ t z)) := by
    filter_upwards [(hΦ z).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_pBall D F hg hp hq hε hchart hlt C K G).mem_nhds (by simpa only [Φ.map_zero_apply] using hz))] with t ht
    exact (p_height D F hg hp hq hε hchart hlt C K ht).symm
  convert! hh.congr_of_eventuallyEq he.symm using 1 <;> ring

include G in
theorem height_deriv_q0 (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈qBall C) :
    HasDerivAt (fun t=>g (Φ t z))
      (-CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z)*qAxialRate (k) ((D.chart q hq).χ.symm z)+
        qPositiveRate (k) ((D.chart q hq).χ.symm z)*‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm z)‖^2) 0 := by
  have hd := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
    D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hΦ z 0 (by simpa only [qBall,Φ.map_zero_apply] using hz)
  have hh := ((hd.2.1.sub (hd.2.2.fun_pow 2)).div_const 2).const_add (g q)
  simp only [Φ.map_zero_apply] at hh
  have he : (fun t=>g q+(‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t z))‖^2-
      CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t z))^2)/2)=ᶠ[𝓝 (0:ℝ)] (fun t=>g (Φ t z)) := by
    filter_upwards [(hΦ z).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_qBall D F hg hp hq hε hchart hlt C K G).mem_nhds (by simpa only [Φ.map_zero_apply] using hz))] with t ht
    exact (q_height D F hg hp hq hε hchart hlt C K G ht).symm
  convert! hh.congr_of_eventuallyEq he.symm using 1 <;> ring

theorem qProduct_deriv0 (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈qBall C) :
    HasDerivAt (fun t=>NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ t z)))
      (qProductRate D F hg hp hq hε hchart hlt C K ((D.chart q hq).χ.symm z)) 0 := by
  have hd := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
    D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hΦ z 0 (by simpa only [qBall,Φ.map_zero_apply] using hz)
  have hh := (hd.2.2.fun_pow 2).mul hd.2.1
  simp only [Φ.map_zero_apply] at hh
  convert! hh using 1
  · funext t
    simp only [NativeQPositiveFaceTargets.qNormProductSq,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq,Pi.mul_apply]
  · dsimp [qProductRate]
    ring

theorem pVelocity_ne_zero {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    PChartFlowRates.actualPVelocity (k) y≠0 := by
  have h1 := ActualPBallField.pullback_canonical_field_p D F hp hq hg hε hchart hlt ⟨C,K⟩ hy
  have h2 : mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
      ((k).field ((D.chart p hp).χ y))=PChartFlowRates.actualPVelocity (k) y :=
    (k).pullback_field_p_of_sq_lt hy
  have hn := PBallNonzero.nativePBallNonzeroTarget_holds D F hg hp hq hε hchart hlt C K y hy
  change _=NativePBallNonzeroTargets.pChartCancellationModel C K y at h1
  change mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y) ((k).field ((D.chart p hp).χ y))=NativePBallNonzeroTargets.pChartCancellationModel C K y at h1
  rw [h2] at h1
  exact fun hz=>hn (h1.symm.trans hz)

include G in
theorem exists_lyapunov_lt_qBall {ρs : ℝ}
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈qBall C)
    (hu : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z))
    (hQ : 0<NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm z))
    (hw : qPushWeight D F hg hp hq hε hchart hlt C K ((D.chart q hq).χ.symm z)≠0 ∨
      qTransverseWeight D F hg hp hq hε hchart hlt C K ((D.chart q hq).χ.symm z)≠0)
    (hcon : ∀ t : ℝ,0≤t → Φ t z∈crossingRegion C K hg hε hchart hlt ρs) :
    ∃ t : ℝ,0<t ∧ lyapunovFunction C K hg hε hchart hlt (Φ t z)<lyapunovFunction C K hg hε hchart hlt z := by
  have hcz : z∈crossingRegion C K hg hε hchart hlt ρs := by simpa only [Φ.map_zero_apply] using hcon 0 le_rfl
  have hd := qProduct_deriv0 D F hg hp hq hε hchart hlt C K Φ hΦ hz
  have hn := qProductRate_neg D F hg hp hq hε hchart hlt C K G _ hu hQ hw
  have hdec := PFirstAxialEntry.eventually_lt_of_hasDerivAt_neg hn hd
  obtain ⟨d,hdpos,hmem⟩ := PAnnulusMiddleEntry.exists_Icc_curve_mem_open (hΦ z).continuous
    (s:=0) (isOpen_qBall D F hg hp hq hε hchart hlt C K G) (by simpa only [Φ.map_zero_apply] using hz)
  simp only [zero_add] at hmem
  obtain ⟨t,⟨htd,htdec⟩,ht⟩ := (((eventually_lt_nhds hdpos).filter_mono nhdsWithin_le_nhds).and hdec |>.and self_mem_nhdsWithin).exists
  have hball : ∀ u∈Icc 0 t,Φ u z∈qBall C := fun u hu=>hmem u ⟨hu.1,hu.2.trans htd.le⟩
  have hsig := fun u (hu : u∈Icc 0 t)=>(q_data_of_crossing D F hg hp hq hε hchart hlt C K G (hcon u hu.1) (hball u hu)).2
  simp only [Φ.map_zero_apply] at htdec
  have hltq := qAxialDefect_lt_on_segment D F hg hp hq hε hchart hlt C K G Φ hΦ z ht.le hball hsig
    (by simpa only [Φ.map_zero_apply] using (q_data_of_crossing D F hg hp hq hε hchart hlt C K G hcz hz).1)
    (by simpa only [Φ.map_zero_apply] using htdec)
  simp only [Φ.map_zero_apply] at hltq
  refine ⟨t,ht,?_⟩
  rw [lyapunov_of_qBall D F hg hp hq hε hchart hlt C K (hball t ⟨ht.le,le_rfl⟩),
    lyapunov_of_qBall D F hg hp hq hε hchart hlt C K hz]
  exact hltq


theorem reversal_zero_of_transverse_zero {z : CappedCylinder (U:Set P)}
    (hz : (k).middle.β' z*(k).middle.ψ' z=0) : (k).middle.β z*(k).middle.ψ z=0 := by
  by_contra hn
  rcases mul_ne_zero_iff.mp hn with ⟨hb,hp0⟩
  rw [(k).middle.β'_eq_one_of_β_ne_zero hb,(k).middle.ψ'_eq_one_of_ψ_ne_zero hp0,one_mul] at hz
  exact one_ne_zero hz

include G in
theorem pVelocity_span_of_defect_zero {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) (hy0 : y≠0)
    (hd : CancelModel.axialDefectDeriv C.e₁ y (PChartFlowRates.actualPVelocity (k) y)=0) :
    ∃ A B : ℝ,PChartFlowRates.actualPVelocity (k) y=A • y+B • C.e₁ := by
  obtain ⟨hrate,_⟩ := PNormalizedDefect.nativePNormalizedDefectTarget_holds D F hg hp hq hε hchart hlt C K
  have hcl := ((hrate y hy hy0).2 hd).2
  let z := (D.chart p hp).χ y
  have hM : ModelField.modelField 0 (k).rp y= -(ModelField.theta (k).rp y • y) := CancelModel.modelField_index_zero _ _
  have hpM : (k).pModel y=((k).mprime*(CancelModel.βp (k).middle.δ (k).τ (k).e₁ y*
      CancelModel.ψp (k).ρA (k).ρB y)) • C.e₁ := rfl
  by_cases hT : z∈(k).middle.orientedTube
  · have hZ : (2*((k).middle.lam*((k).middle.β' z*(k).middle.ψ' z))) • (k).pChartZ y=0 := by
      rcases hcl with hw|hz0
      · change (if z∈(k).middle.orientedTube then _ else 0)=0 at hw
        rw [ite_eq_left hT] at hw
        rw [hw,mul_zero,mul_zero,zero_smul]
      · have hc₂lh : (k).middle.c₂∈Ioo ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η) :=
          by
            have hc := NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
            change (k).middle.c₁+(k).middle.η/4<(k).middle.c₂-(k).middle.η/4 at hc
            constructor <;> linarith [(k).middle.hη]
        have hZ0 := (TransverseField.Z_eq_zero_iff F hq hg (k).middle.hν (k).middle.hc₂ (k).middle.hreg
          (k).middle.hc₂ab hc₂lh hT.1).mpr hz0.2
        have hZ1 : (k).pChartZ y=0 := by
          unfold NativeCancelFieldAssembly.Parameters.pChartZ
          rw [hZ0]
          exact map_zero _
        rw [hZ1,smul_zero]
    refine ⟨-ModelField.theta (k).rp y+2*((k).middle.β z*(k).middle.ψ z)*ModelField.theta (k).rp y,
      (k).mprime*(CancelModel.βp (k).middle.δ (k).τ (k).e₁ y*CancelModel.ψp (k).ρA (k).ρB y),?_⟩
    unfold PChartFlowRates.actualPVelocity
    rw [ite_eq_left hT,hZ,hM,hpM]
    module
  · refine ⟨-ModelField.theta (k).rp y,(k).mprime*(CancelModel.βp (k).middle.δ (k).τ (k).e₁ y*
      CancelModel.ψp (k).ρA (k).ρB y),?_⟩
    unfold PChartFlowRates.actualPVelocity
    rw [ite_eq_right hT,hM,hpM]
    module

theorem qRates_of_weights_zero {y : Fin 5→ℝ}
    (hpw : qPushWeight D F hg hp hq hε hchart hlt C K y=0)
    (htw : qTransverseWeight D F hg hp hq hε hchart hlt C K y=0) :
    qAxialRate (k) y=ModelField.theta (k).rq y*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
    qPositiveRate (k) y= -ModelField.theta (k).rq y := by
  by_cases hT : (D.chart q hq).χ y∈(k).middle.orientedTube
  · have hw : (k).middle.β' ((D.chart q hq).χ y)*(k).middle.ψ' ((D.chart q hq).χ y)=0 := by
      simpa only [qTransverseWeight,ite_eq_left hT] using htw
    have hrev := reversal_zero_of_transverse_zero D F hg hp hq hε hchart hlt C K hw
    constructor
    · rw [qAxialRate,NativeQPositiveFaceCore.uq_qModel D F hp hq hg hε hchart hlt C K y,ite_eq_left hT]
      change _-C.σ*(k).mprime*qPushWeight D F hg hp hq hε hchart hlt C K y+_= _
      rw [hpw,hrev,hw]
      ring
    · rw [qPositiveRate,ite_eq_left hT,NativeQPositiveCoefficientTargets.qPositiveCoefficient]
      rw [hrev,hw]
      simp only [zero_mul,mul_zero,neg_zero,add_zero]
      rfl
  · constructor
    · rw [qAxialRate,NativeQPositiveFaceCore.uq_qModel D F hp hq hg hε hchart hlt C K y,ite_eq_right hT]
      change _-C.σ*(k).mprime*qPushWeight D F hg hp hq hε hchart hlt C K y+_= _
      rw [hpw]
      ring
    · exact ite_eq_right hT

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
