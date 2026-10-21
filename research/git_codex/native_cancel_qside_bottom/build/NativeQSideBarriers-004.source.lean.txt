import NativeQSideDynamics

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets NativeQSideBottomTargets
open NativeQChartFlowODETargets NativeQPositiveCoefficientTargets NativeTransverseFieldTargets NativeQChartZTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε) (G : NativeGood C K hg hε hchart hlt)
local notation "ν" => (GoodCancelConsts.νMax C K hg hε hchart hlt)
local notation "Q" => (qRegion C K hg hε hchart hlt)
local notation "N" => (qNegativeRegion C K hg hε hchart hlt)
local notation "A" => (qAxis C K hg hε hchart hlt)
local notation "Bq" => ((D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε})

include G
variable (Φ : Flow ℝ (CappedCylinder (U:Set P)))
  (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (GoodCancelConsts.parameters C K hg hε hchart hlt).field)
include hcurve

theorem cancellationFlow_mem_qNegativeRegion_until {x : CappedCylinder (U:Set P)} (hx : x∈N) {t : ℝ}
    (hF : ∀ s∈Icc 0 t, Φ s x∉NativeQRegionFaceTargets.qLowerExitRegion C K) :
    ∀ s∈Icc 0 t, Φ s x∈N := by
  have hc : Continuous (fun s : ℝ=>Φ s x) := Φ.continuous continuous_id continuous_const
  have hclosed : IsClosed ({s : ℝ | Φ s x∈N}∩Icc 0 t) :=
    ((negative_compact D F hg hp hq hε hchart hlt C K G).isClosed.preimage hc).inter isClosed_Icc
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed (by show Φ 0 x∈N;simpa only [Φ.map_zero_apply]) ?_
  rintro s ⟨hsN,hsI⟩
  have hsb := region_ball D F hg hp hq hε hchart hlt C K G (negative_subset D F hg hp hq hε hchart hlt C K G hsN)
  have hy := negative_inverse D F hg hp hq hε hchart hlt C K G hsN
  obtain ⟨hsq,hχ⟩ := ball_inverse D F hg hp hq hε hchart hlt C K G hsb
  have hsu : -(2*K.δ)<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ s x)) := by
    by_contra hn
    exact hF s ⟨hsI.1,hsI.2.le⟩ ⟨_,⟨hsq.le,not_lt.mp hn⟩,hχ⟩
  let O := Bq∩{z | -(2*K.δ)<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z)}
  have hOo : IsOpen O := ball_open_signed D F hg hp hq hε hchart hlt C K G (isOpen_lt continuous_const continuous_id)
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (hOo.preimage hc) s ⟨hsb,hsu⟩
  refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨s+d,(show s<s+d from by linarith only [hd]),fun s' hs'=>?_⟩
  have hseg : ∀ v∈Icc s s', Φ v x∈O := by
    intro v hv
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hv.1,hv.2,hs'.1,hs'.2]
  have hsegB := fun v hv=>(hseg v hv).1
  have hnpos := signed_nonpos_on D F hg hp hq hε hchart hlt C K G Φ hcurve hsegB hy.2.1 s' ⟨hs'.1.le,le_rfl⟩
  have hanti := antitone_pos_on D F hg hp hq hε hchart hlt C K G Φ hcurve hsegB
  have hmon := hanti ⟨le_rfl,hs'.1.le⟩ ⟨hs'.1.le,le_rfl⟩ hs'.1.le
  have hbound := pow_le_pow_left₀ (norm_nonneg _) hy.2.2 2
  obtain ⟨_,hχ'⟩ := ball_inverse D F hg hp hq hε hchart hlt C K G (hsegB s' ⟨hs'.1.le,le_rfl⟩)
  refine ⟨_,⟨(hseg s' ⟨hs'.1.le,le_rfl⟩).2.le,hnpos,?_⟩,hχ'⟩
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 (hmon.trans hbound)

theorem hasDerivAt_σ_uq_cancellationFlow_axis {x : CappedCylinder (U:Set P)} {s : ℝ} (hs : Φ s x∈A) :
    ∃ r : ℝ, r<0 ∧ HasDerivAt
      (fun v=>C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ v x))) r s := by
  have hQ := axis_subset D F hg hp hq hε hchart hlt C K G hs
  have hB := region_ball D F hg hp hq hε hchart hlt C K G hQ
  have hy := axis_inverse D F hg hp hq hε hchart hlt C K G hs
  obtain ⟨hsq,hχ⟩ := ball_inverse D F hg hp hq hε hchart hlt C K G hB
  have hlohi := NativeQPositiveFaceCore.lo₂_lt_hi₁ D F hp hq hg hε hchart hlt C K G
  have hhi := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).axis_hi₁
    _ (NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hQ).1 hy.1
  have hr := NativeQAxisSignedVelocity.nativeQAxisSignedVelocityTarget_holds D F hp hq hg hε hchart hlt ⟨C,K⟩
    _ hsq hy.1 (hlohi.le.trans hhi)
  exact ⟨_,hr,((NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hcurve x s hB).2.2).const_mul C.σ⟩

theorem cancellationFlow_mem_qAxis_until {x : CappedCylinder (U:Set P)} (hx : x∈A) {t : ℝ}
    (hF : ∀ s∈Icc 0 t, Φ s x∉qNonpositiveChartRegion C) : ∀ s∈Icc 0 t, Φ s x∈A := by
  have hc : Continuous (fun s : ℝ=>Φ s x) := Φ.continuous continuous_id continuous_const
  have hclosed : IsClosed ({s : ℝ | Φ s x∈A}∩Icc 0 t) :=
    ((axis_compact D F hg hp hq hε hchart hlt C K G).isClosed.preimage hc).inter isClosed_Icc
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed (by show Φ 0 x∈A;simpa only [Φ.map_zero_apply]) ?_
  rintro s ⟨hsA,hsI⟩
  have hsb := region_ball D F hg hp hq hε hchart hlt C K G (axis_subset D F hg hp hq hε hchart hlt C K G hsA)
  have hy := axis_inverse D F hg hp hq hε hchart hlt C K G hsA
  obtain ⟨hsq,hχ⟩ := ball_inverse D F hg hp hq hε hchart hlt C K G hsb
  have hsu : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ s x)) := by
    by_contra hn
    exact hF s ⟨hsI.1,hsI.2.le⟩ ⟨_,⟨hsq.le,not_lt.mp hn⟩,hχ⟩
  let O := Bq∩{z | 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm z)}
  have hOo : IsOpen O := ball_open_signed D F hg hp hq hε hchart hlt C K G (isOpen_lt continuous_const continuous_id)
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (hOo.preimage hc) s ⟨hsb,hsu⟩
  obtain ⟨r,hr,hder⟩ := hasDerivAt_σ_uq_cancellationFlow_axis D F hg hp hq hε hchart hlt C K G Φ hcurve hsA
  obtain ⟨e,he,hdec⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (Poincare4D.NativeCancelDynamicsTools.eventually_lt_of_hasDerivAt_neg hr hder)
  refine mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨min (s+d) e,lt_min (show s<s+d from by linarith only [hd]) he,fun s' hs'=>?_⟩
  have hseg : ∀ v∈Icc s s', Φ v x∈O := by
    intro v hv
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hv.1,hv.2,hs'.1,hs'.2.trans_le (min_le_left _ _)]
  have hsegB := fun v hv=>(hseg v hv).1
  have hmon := antitone_pos_on D F hg hp hq hε hchart hlt C K G Φ hcurve hsegB
    ⟨le_rfl,hs'.1.le⟩ ⟨hs'.1.le,le_rfl⟩ hs'.1.le
  dsimp only at hmon
  rw [hy.1,norm_zero] at hmon
  have hv : posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s' x))=0 :=
    norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by simpa using hmon) (sq_nonneg _)))
  have hpos := (hseg s' ⟨hs'.1.le,le_rfl⟩).2
  have hdec' := hdec ⟨hs'.1,hs'.2.trans_le (min_le_right _ _)⟩
  change C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ s' x))<
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ s x)) at hdec'
  have hsσ := pow_le_pow_left₀ hpos.le hdec'.le 2
  have hσ : C.σ^2=1 := sigma_sq D F hg hp hq hε hchart hlt C K G
  simp only [mul_pow,hσ,one_mul] at hsσ
  obtain ⟨_,hχ'⟩ := ball_inverse D F hg hp hq hε hchart hlt C K G (hsegB s' ⟨hs'.1.le,le_rfl⟩)
  exact ⟨_,⟨hv,hpos.le,hsσ.trans hy.2.2⟩,hχ'⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
