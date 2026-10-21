import NativeQSideBarriers
import NativeQSideFaceBottom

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

theorem exists_exit_qNegativeRegion {x : CappedCylinder (U:Set P)} (hx : x∈N) :
    ∃ t : ℝ, 0≤t ∧ Φ t x∉N := by
  obtain ⟨t,ht,hn⟩ := NativeQRegionExit.nativeQRegionExitTarget_proof D F hp hq hg hε hchart hlt C K G Φ hcurve x
    (negative_subset D F hg hp hq hε hchart hlt C K G hx)
  exact ⟨t,ht,fun hm=>hn (negative_subset D F hg hp hq hε hchart hlt C K G hm)⟩

theorem symm_of_sq_le {y : Fin 5→ℝ} (hy : morseNorm 5 y^2≤3*ε) :
    (D.chart q hq).χ.symm ((D.chart q hq).χ y)=y := by
  apply (D.chart q hq).χ.left_inv
  apply (D.chart q hq).hsrc
  have hlt : morseNorm 5 y<D.rm q hq := lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
    (by linarith only [hy,(hchart q hq).2,hε])
  exact hlt.le.trans (D.hrm q hq).2

theorem exists_reach_face_of_mem_qNegativeRegion {x : CappedCylinder (U:Set P)} (hx : x∈N) :
    ∃ t : ℝ, 0≤t ∧ Φ t x∈N ∧
      C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ) := by
  obtain ⟨T,hT,hout⟩ := exists_exit_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx
  have hc : Continuous (fun s : ℝ=>Φ s x) := Φ.continuous continuous_id continuous_const
  obtain ⟨t,ht,hface,hall,_⟩ := NativeQRegionFirstFace.exists_first_hit_of_barrier hc
    (negative_compact D F hg hp hq hε hchart hlt C K G).isClosed
    (lower_closed D F hg hp hq hε hchart hlt C K G)
    (by simpa only [Φ.map_zero_apply] using hx)
    (fun t _ hF=>cancellationFlow_mem_qNegativeRegion_until D F hg hp hq hε hchart hlt C K G Φ hcurve hx hF) hT hout
  have htN := hall t ⟨ht,le_rfl⟩
  have hy := negative_inverse D F hg hp hq hε hchart hlt C K G htN
  obtain ⟨y,hy',hyx⟩ := hface
  have hinv : (D.chart q hq).χ.symm (Φ t x)=y := by
    rw [←hyx,symm_of_sq_le D F hg hp hq hε hchart hlt C K G Φ hcurve hy'.1]
  refine ⟨t,ht,htN,le_antisymm ?_ hy.1⟩
  rw [hinv]
  exact hy'.2

theorem exists_f_le_a'_of_mem_qRegion_face {x : CappedCylinder (U:Set P)} (hx : x∈Q)
    (hu : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=-(2*K.δ)) :
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a := by
  obtain ⟨hy,_,hχ⟩ := NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hx
  obtain ⟨T,hT,hf⟩ := exists_f_le_a'_of_face D F hg hp hq hε hchart hlt C K G Φ hcurve hy hu
  rw [hχ] at hf
  exact ⟨T,hT,hf⟩

theorem exists_f_le_a'_of_mem_qNegativeRegion {x : CappedCylinder (U:Set P)} (hx : x∈N) :
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a := by
  obtain ⟨t,ht,htN,htu⟩ := exists_reach_face_of_mem_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve hx
  obtain ⟨T,hT,hf⟩ := exists_f_le_a'_of_mem_qRegion_face D F hg hp hq hε hchart hlt C K G Φ hcurve
    (negative_subset D F hg hp hq hε hchart hlt C K G htN) htu
  refine ⟨t+T,by linarith,?_⟩
  rw [add_comm t T,Φ.map_add]
  exact hf

theorem q_mem_qNegativeRegion : q∈N := by
  refine ⟨0,⟨?_,?_,?_⟩,(D.chart q hq).hχ0⟩
  · rw [CancelModel.uq_zero,mul_zero];linarith [K.hδ]
  · rw [CancelModel.uq_zero,mul_zero]
  · rw [show posPart (D.chart q hq).hk (0:Fin 5→ℝ)=0 from (ModelField.posPartL (D.chart q hq).hk).map_zero,norm_zero];exact Real.sqrt_nonneg _

theorem exists_reach_q_of_mem_qAxis {x : CappedCylinder (U:Set P)} (hx : x∈A) :
    ∃ t : ℝ, 0≤t ∧ Φ t x=q := by
  obtain ⟨T,hT,hout⟩ := NativeQRegionExit.nativeQRegionExitTarget_proof D F hp hq hg hε hchart hlt C K G Φ hcurve x
    (axis_subset D F hg hp hq hε hchart hlt C K G hx)
  have hc : Continuous (fun s : ℝ=>Φ s x) := Φ.continuous continuous_id continuous_const
  obtain ⟨t,ht,hface,hall,_⟩ := NativeQRegionFirstFace.exists_first_hit_of_barrier hc
    (axis_compact D F hg hp hq hε hchart hlt C K G).isClosed
    (nonpositive_closed D F hg hp hq hε hchart hlt C K G)
    (by simpa only [Φ.map_zero_apply] using hx)
    (fun t _ hF=>cancellationFlow_mem_qAxis_until D F hg hp hq hε hchart hlt C K G Φ hcurve hx hF)
    hT (fun hm=>hout (axis_subset D F hg hp hq hε hchart hlt C K G hm))
  have hy := axis_inverse D F hg hp hq hε hchart hlt C K G (hall t ⟨ht,le_rfl⟩)
  obtain ⟨y,hy',hyx⟩ := hface
  have hinv : (D.chart q hq).χ.symm (Φ t x)=y := by
    rw [←hyx,symm_of_sq_le D F hg hp hq hε hchart hlt C K G Φ hcurve hy'.1]
  have hle : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))≤0 := by rw [hinv];exact hy'.2
  have hz := le_antisymm hle hy.2.1
  have hσ0 : C.σ≠0 := by rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num
  have hu0 := (mul_eq_zero.mp hz).resolve_left hσ0
  have hy0 := CancelModel.eq_zero_of_uq_eq_zero (D.chart q hq).hk C.data.hkq hu0 hy.1
  obtain ⟨_,hχ⟩ := ball_inverse D F hg hp hq hε hchart hlt C K G
    (region_ball D F hg hp hq hε hchart hlt C K G (axis_subset D F hg hp hq hε hchart hlt C K G (hall t ⟨ht,le_rfl⟩)))
  exact ⟨t,ht,by rw [←hχ,hy0,(D.chart q hq).hχ0]⟩

theorem exists_f_le_a'_of_mem_qAxis {x : CappedCylinder (U:Set P)} (hx : x∈A) :
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a := by
  obtain ⟨t,ht,hq'⟩ := exists_reach_q_of_mem_qAxis D F hg hp hq hε hchart hlt C K G Φ hcurve hx
  obtain ⟨T,hT,hf⟩ := exists_f_le_a'_of_mem_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve
    (q_mem_qNegativeRegion D F hg hp hq hε hchart hlt C K G Φ hcurve)
  exact ⟨t+T,by linarith,by rw [add_comm t T,Φ.map_add,hq'];exact hf⟩

theorem positive_inverse {x : CappedCylinder (U:Set P)} (hx : x∈qPositiveRegion C K hg hε hchart hlt) :
    (D.chart q hq).χ.symm x∈qPositiveCoordinateRegion C K hg hε hchart hlt := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hQ : y∈qCoordinateRegion C K hg hε hchart hlt := ⟨by linarith [hy.1,K.hδ],hy.2.1,hy.2.2.1⟩
  have hsq := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hQ
  rwa [symm_of_sq_le D F hg hp hq hε hchart hlt C K G Φ hcurve hsq.le]

theorem mem_qAxis_of_mem_qPositiveRegion {x : CappedCylinder (U:Set P)} (hx : x∈qPositiveRegion C K hg hε hchart hlt)
    (hv : posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0) : x∈A := by
  have hy := positive_inverse D F hg hp hq hε hchart hlt C K G Φ hcurve hx
  have hQ := NativeQPositiveFaceCore.positive_subset D F hp hq hg hε hchart hlt C K hx
  obtain ⟨_,_,hχ⟩ := NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hQ
  refine ⟨_,⟨hv,hy.1,?_⟩,hχ⟩
  have H := hy.2.1
  simpa only [hv,norm_zero,zero_pow two_ne_zero,add_zero] using H

theorem mem_qNegativeRegion_of_mem_qPositiveRegion {x : CappedCylinder (U:Set P)} (hx : x∈qPositiveRegion C K hg hε hchart hlt)
    (hu : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=0) : x∈N := by
  have hy := positive_inverse D F hg hp hq hε hchart hlt C K G Φ hcurve hx
  have hQ := NativeQPositiveFaceCore.positive_subset D F hp hq hg hε hchart hlt C K hx
  obtain ⟨_,_,hχ⟩ := NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hQ
  exact ⟨_,⟨by rw [hu];linarith [K.hδ],hu.le,hy.2.2.1⟩,hχ⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
