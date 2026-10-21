import NativeCrossingLyapunov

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
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)


include hg hε hchart hlt K

open NativeQChartFlowODETargets

theorem q_product_antitone (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ}
    (hb : ∀ u∈Icc s t,Φ u x∈qBall C)
    (hσ : ∀ u∈Icc s t,posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ u x))=0 ∨
      0≤ C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ u x))) :
    AntitoneOn (fun u=>NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ u x))) (Icc s t) := by
  let y := fun u : ℝ=>(D.chart q hq).χ.symm (Φ u x)
  have hd : ∀ u∈Icc s t,HasDerivAt (fun v=>NativeQPositiveFaceTargets.qNormProductSq C (y v))
      (2*CancelModel.uq (D.chart q hq).hk C.data.hkq (y u)*qAxialRate (k) (y u)*‖posPart (D.chart q hq).hk (y u)‖^2+
        CancelModel.uq (D.chart q hq).hk C.data.hkq (y u)^2*
          (2*qPositiveRate (k) (y u)*‖posPart (D.chart q hq).hk (y u)‖^2)) u := by
    intro u hu
    have H := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
      D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hΦ x u (hb u hu)
    have HH := (H.2.2.fun_pow 2).mul H.2.1
    convert! HH using 1
    · funext v
      simp only [NativeQPositiveFaceTargets.qNormProductSq,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq,Pi.mul_apply,y]
    · ring
  exact NativeQPositiveFaceCore.antitoneOn_Icc_of_hasDerivAt_nonpos' hd
    (fun u hu=>by
      rcases hσ u (Ioo_subset_Icc_self hu) with hz|hpos
      · change posPart (D.chart q hq).hk (y u)=0 at hz
        simp only [hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero,le_refl]
      · exact (NativeQPositiveFaceCore.rate_bounds D F hp hq hg hε hchart hlt C K (y u) hpos).2)

theorem q_positive_ray (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ} (hst : s≤ t)
    (hb : ∀ u∈Icc s t,Φ u x∈qBall C)
    (hv : posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t x))≠0) :
    ∃ m : ℝ,0<m ∧ posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ t x))=
      m • posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s x)) := by
  let y := fun u : ℝ=>(D.chart q hq).χ.symm (Φ u x)
  have hdata := NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof
    D F hp hq hg hε hchart hlt ⟨C,K⟩
  apply CrossingFlowTools.positive_ray_of_decay hst (A:=fun u=>qPositiveRate (k) (y u)) ?_ ?_ hv
  · intro u hu
    have H := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
      D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hΦ x u (hb u hu)
    have h := (ModelField.posPartL (D.chart q hq).hk).hasFDerivAt.comp_hasDerivAt u H.1
    change HasDerivAt (fun v=>posPart (D.chart q hq).hk (y v))
      (posPart (D.chart q hq).hk (qCancellationModel (k) (y u))) u at h
    have hsq : morseNorm 5 (y u)^2<3*ε := by
      obtain ⟨z,hz,hχ⟩ := hb u hu
      have hs := (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc z
        (((k).norm_lt_rm_of_sq_lt_three_ε hq hz).le.trans (D.hrm q hq).2))
      change morseNorm 5 ((D.chart q hq).χ.symm (Φ u x))^2<3*ε
      rw [←hχ,hs]
      exact hz
    rwa [NativeQChartFlowODERecovery.posPart_velocity D F hp hq hg hε hchart hlt ⟨C,K⟩ hsq] at h
  · intro u hu
    have hs : morseNorm 5 (y u)^2<3*ε := by
      obtain ⟨z,hz,hχ⟩ := hb u hu
      change morseNorm 5 ((D.chart q hq).χ.symm (Φ u x))^2<3*ε
      rw [←hχ,(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc z
        (((k).norm_lt_rm_of_sq_lt_three_ε hq hz).le.trans (D.hrm q hq).2))]
      exact hz
    exact (hdata.1 (y u) hs).le

include G in
theorem qAxialDefect_le_on_segment (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    (x : CappedCylinder (U:Set P)) {s t : ℝ} (hst : s≤ t)
    (hb : ∀ u∈Icc s t,Φ u x∈qBall C)
    (hσ : ∀ u∈Icc s t,posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ u x))=0 ∨
      0≤ C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ u x)))
    (hQ0 : NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm (Φ s x))≤
      NativeQPositiveFaceTargets.qNormProductBound C K) :
    qAxialDefect C ((D.chart q hq).χ.symm (Φ t x))≤ qAxialDefect C ((D.chart q hq).χ.symm (Φ s x)) := by
  let y := fun u : ℝ=>(D.chart q hq).χ.symm (Φ u x)
  have hanti := q_product_antitone D F hg hp hq hε hchart hlt C K Φ hΦ x hb hσ
  have hprod : NativeQPositiveFaceTargets.qNormProductSq C (y t)≤
      NativeQPositiveFaceTargets.qNormProductSq C (y s) := hanti (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  change sheetAxialDefect C (ζhat C (y t))≤ sheetAxialDefect C (ζhat C (y s))
  by_cases hzero : NativeQPositiveFaceTargets.qNormProductSq C (y t)=0
  · rw [(ζhat_zero_iff D F hg hp hq hε hchart hlt C K (y t)).mpr hzero,
      sheetAxialDefect_zero D F hg hp hq hε hchart hlt C K]
    exact sheetAxialDefect_nonneg D F hg hp hq hε hchart hlt C K _
  have hvfinal : posPart (D.chart q hq).hk (y t)≠0 := by
    intro hz
    apply hzero
    simp only [NativeQPositiveFaceTargets.qNormProductSq,hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
  obtain ⟨m,hm,hv⟩ := q_positive_ray D F hg hp hq hε hchart hlt C K Φ hΦ x hst hb hvfinal
  change posPart (D.chart q hq).hk (y t)=m • posPart (D.chart q hq).hk (y s) at hv
  have hvs : posPart (D.chart q hq).hk (y s)≠0 := by
    intro hz
    rw [show posPart (D.chart q hq).hk (y s)=0 from hz,smul_zero] at hv
    exact hvfinal hv
  have hrt : 0<rζ C (y t) := by
    have hn := rζ_nonneg D F hg hp hq hε hchart hlt C K (y t)
    have hmul := rζ_mul D F hg hp hq hε hchart hlt C K (y t)
    apply lt_of_le_of_ne hn
    intro hz
    apply hzero
    rw [←hz,zero_mul] at hmul
    exact hmul.symm
  have hrle := rζ_mono D F hg hp hq hε hchart hlt C K hprod
  have hrs : 0<rζ C (y s) := hrt.trans_le hrle
  let α : ℝ := Real.sqrt (rζ C (y t))/Real.sqrt (rζ C (y s))
  have hα : 0<α := div_pos (Real.sqrt_pos.mpr hrt) (Real.sqrt_pos.mpr hrs)
  have hα1 : α≤1 := (div_le_one (Real.sqrt_pos.mpr hrs)).mpr (Real.sqrt_le_sqrt hrle)
  have hhat : ζhat C (y t)=α • ζhat C (y s) := by
    unfold ζhat
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos hm,smul_smul,smul_smul]
    congr 1
    dsimp [α]
    have hn : ‖posPart (D.chart q hq).hk (y s)‖≠0 := norm_ne_zero_iff.mpr hvs
    have hs : Real.sqrt (rζ C (y s))≠0 := (Real.sqrt_pos.mpr hrs).ne'
    field_simp
  rw [hhat]
  exact sheetAxialDefect_smul_le D F hg hp hq hε hchart hlt C K G
    ((norm_ζhat_le_δ' D F hg hp hq hε hchart hlt C K hQ0).trans_lt G.hδ'δ'') hα hα1

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
