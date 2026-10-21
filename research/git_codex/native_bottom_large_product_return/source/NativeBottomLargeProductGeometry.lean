import NativeBottomLargeProductTarget
import NativeQSideOutside
import NativeQPositiveFaceFinal
import NativeMiddleNewFlowDerivatives
import NativeBottomSupportHit
import NativeBottomCarrierCoverFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn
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


variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
  (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
local notation "k" => GoodCancelConsts.parameters C K hg hε hchart hlt



variable (G : NativeGood C K hg hε hchart hlt)
include G
open NativeQRegionGeometryTargets NativeQPositiveFaceTargets NativeQPositiveFaceCore

/-- Q is above its literal lower face, for every point (not only axis points). -/
theorem qRegion_lower {x : CappedCylinder (U:Set P)} (hx : x∈qRegion C K hg hε hchart hlt) :
    (k).middle.hi₁≤g x := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hs := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hy
  have hR := ((k).norm_lt_rm_of_sq_lt_three_ε hq hs).le.trans (D.hrm q hq).2
  have hf : g ((D.chart q hq).χ y)=g q+(‖posPart (D.chart q hq).hk y‖^2-CancelModel.uq (D.chart q hq).hk C.data.hkq y^2)/2 := by
    rw [(D.chart q hq).hnorm y hR,morseNormalForm_split,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    ring
  have huB := NativeQSideBottom.uB_sq D F hg hp hq hε hchart hlt C K G
  have hcoord := hy.2.1
  change CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤(k).uB^2+‖posPart (D.chart q hq).hk y‖^2 at hcoord
  change g q-C.data.ν-bufferEta D hp hq ε/4≤g ((D.chart q hq).χ y)
  linarith

/-- Large-product points on the SAME hi1 face avoid all three pieces of the
actual perturbation carrier. -/
theorem large_face_outside {x : CappedCylinder (U:Set P)}
    (hx : x∈qRegion C K hg hε hchart hlt)
    (hface : g x=(k).middle.hi₁)
    (hlarge : qNormProductBound C K<qNormProductSq C ((D.chart q hq).χ.symm x)) :
    x∉(k).carrier := by
  obtain ⟨hy,hsq,hχ⟩ := q_inverse D F hp hq hg hε hchart hlt C K G hx
  obtain ⟨_,hT⟩ := hi₁_face D F hp hq hg hε hchart hlt C K G NativeQHiFaceSign.nativeQHiFaceSignTarget_proof hy (by rw [hχ];exact hface)
  rw [hχ] at hT
  have hid := qNormProductSq_eq_ζ D F hp hq hg hε hchart hlt C K G hsq (by rw [hχ];exact hT)
  rw [hχ] at hid
  have hz : K.δ'<‖(k).middle.ζ x‖ := by
    by_contra hn
    have hh : ‖(k).middle.ζ x‖^2≤K.δ'^2 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hn) 2
    have hm : 0≤(K.δ'^2-‖(k).middle.ζ x‖^2)*(2*C.data.ν+K.δ'^2+‖(k).middle.ζ x‖^2) :=
      mul_nonneg (sub_nonneg.mpr hh) (by have := C.data.hν; positivity)
    dsimp only [qNormProductBound] at hlarge
    nlinarith only [hid,hm,hlarge]
  have hprodpos : 0<qNormProductSq C ((D.chart q hq).χ.symm x) :=
    lt_of_le_of_lt (by dsimp only [qNormProductBound]; have := C.data.hν; positivity) hlarge
  have hv : 0<‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)‖^2 := by
    by_contra hn
    have he : ‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)‖^2=0 := le_antisymm (not_lt.mp hn) (sq_nonneg _)
    dsimp only [qNormProductSq] at hprodpos
    rw [he,mul_zero] at hprodpos
    exact lt_irrefl 0 hprodpos
  have hR := ((k).norm_lt_rm_of_sq_lt_three_ε hq hsq).le.trans (D.hrm q hq).2
  have hxq : x∈(D.chart q hq).χ '' Metric.ball 0 (D.chart q hq).R' :=
    ⟨(D.chart q hq).χ.symm x,(D.chart q hq).mem_ball_of_le hR,hχ⟩
  rintro ((hpK|hqK)|hM)
  · exact (D.disjoint p hp q hq (k).p_ne_q).notMem_of_mem_left
      (image_mono (NativeQSideBottom.pK_subset_ball D F hg hp hq hε hchart hlt C K G) hpK) hxq
  · obtain ⟨y,hyK,hyx⟩ := hqK
    have heq : (D.chart q hq).χ.symm x=y := by
      rw [←hyx,(D.chart q hq).χ.left_inv ((D.chart q hq).hball
        (NativeQSideBottom.qK_subset_ball D F hg hp hq hε hchart hlt C K G hyK))]
    have hu := hyK.1
    change CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤(k).uB^2 at hu
    rw [←heq] at hu
    have hf := (D.chart q hq).hnorm ((D.chart q hq).χ.symm x) hR
    rw [hχ,hface,morseNormalForm_split,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq] at hf
    have huB := NativeQSideBottom.uB_sq D F hg hp hq hε hchart hlt C K G
    change g q-C.data.ν-bufferEta D hp hq ε/4=_ at hf
    linarith
  · exact (not_le.mpr hz) ((NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube D F hq (k).middle hg x hT).1 hM).2

end Poincare4D.NativeRelativeCriticalSwap.NativeBottomLargeProductReturn
