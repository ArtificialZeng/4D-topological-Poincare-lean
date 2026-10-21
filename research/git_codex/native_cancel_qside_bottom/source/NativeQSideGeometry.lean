import NativeQSideBottomTarget
import NativeMiddleTubeBasin
import NativeUniformExit
import NativeBottomBasinSeparation
import NativeCancelDynamicsTools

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
local notation "k" => (GoodCancelConsts.parameters C K hg hε hchart hlt)
local notation "ν" => (GoodCancelConsts.νMax C K hg hε hchart hlt)
local notation "Q" => (qRegion C K hg hε hchart hlt)
local notation "N" => (qNegativeRegion C K hg hε hchart hlt)
local notation "A" => (qAxis C K hg hε hchart hlt)
local notation "Bq" => ((D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε})

include G

theorem uB_sq : (k).uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have he : (k).uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by rw [C.nu_eq];rfl
  rw [he,Real.sq_sqrt (by linarith [C.data.hν] : 0≤2*C.data.ν+bufferEta D hp hq ε/2)]

theorem ν_sq_lt_ε : ν^2<ε := by
  have H := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).uB_sq_add_two_νMax_sq_lt
  have he := uB_sq D F hg hp hq hε hchart hlt C K G
  rw [C.nu_eq] at he
  have hη : 0<bufferEta D hp hq ε := (k).middle.hη
  dsimp [upperEps] at he
  nlinarith [sq_nonneg (D.chart q hq).r₀]

theorem sigma_sq : C.σ^2=1 := by rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num

theorem negative_coordinates_subset : qNegativeCoordinateRegion C K hg hε hchart hlt⊆qCoordinateRegion C K hg hε hchart hlt := by
  intro y hy
  have hσ : C.σ^2=1 := sigma_sq D F hg hp hq hε hchart hlt C K G
  have hsq : CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤4*K.δ^2 := by
    have hu := hy.1
    have hu0 := hy.2.1
    have hh : (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y)^2≤(2*K.δ)^2 := by nlinarith
    rw [mul_pow,hσ,one_mul] at hh
    nlinarith only [hh]
  have hδu := (NativeQHiFaceSign.nativeQHiFaceSignTarget_proof D F hp hq hg hε hchart hlt C K G).1
  have hsq' : 4*K.δ^2<(k).uB^2 := by nlinarith [K.hδ]
  exact ⟨hy.1,by nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖],hy.2.2⟩

theorem negative_subset : N⊆Q := image_mono (negative_coordinates_subset D F hg hp hq hε hchart hlt C K G)

theorem axis_coordinates_subset : qAxisCoordinates C K hg hε hchart hlt⊆qCoordinateRegion C K hg hε hchart hlt := by
  intro y hy
  refine ⟨by linarith [hy.2.1,K.hδ],?_,?_⟩
  · rw [hy.1,norm_zero,zero_pow two_ne_zero,add_zero]
    exact hy.2.2
  · rw [hy.1,norm_zero]
    exact Real.sqrt_nonneg _

theorem axis_subset : A⊆Q := image_mono (axis_coordinates_subset D F hg hp hq hε hchart hlt C K G)

theorem closedFlowTube_subset_basin : (k).middle.carrier⊆F.indexZeroBasin p hp := by
  intro x hx
  obtain ⟨_,hz,horbit⟩ := NativeMiddleTubeBasinTargets.nativeMiddleTubeSheetInverseTarget_proof
    D F hg hp hq hε hchart hlt C K.δ' K.hδ' (k).middle.hwidth x hx
  have hH := G.hHσ _ (hz.trans_lt G.hδ'δ'')
  obtain ⟨y,hy,hyx⟩ := hH.2.1
  have hyrm := (k).norm_lt_rm_of_sq_lt_three_ε hp hy
  have hb : flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀
      (nativeTransverseZeta F hq (g q-C.data.ν) x)∈F.indexZeroBasin p hp :=
    ⟨0,le_rfl,by rw [F.flow_zero];exact ⟨y,hyrm,hyx⟩⟩
  rw [←horbit] at hb
  exact (F.flow_mem_indexZeroBasin_iff C.data.hkp (g x-(g p+C.data.γ))).1 hb

theorem notMem_basin_of_f_lt {x : CappedCylinder (U:Set P)} {T : ℝ}
    (hf : g (F.flow T x)<a) : x∉F.indexZeroBasin p hp := by
  intro hx
  have H := F.critical_le_flow_of_mem_indexZeroBasin hg C.data.hkp hx T
  exact (not_lt_of_ge (D.f_mem_Ioo p hp).1.le) (H.trans_lt hf)

theorem cancellationFlow_eq_flow_of_avoid
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {x : CappedCylinder (U:Set P)} {T : ℝ}
    (havoid : ∀ s∈Ico 0 T, F.flow s x∉(k).carrier) :
    ∀ s∈Icc 0 T, Φ s x=F.flow s x := by
  apply Poincare4D.NativeCancelDynamicsTools.integralCurve_eq_on_Icc_of_agree
    (V₁:=D.V) (V₂:=(k).field) (D.smooth.of_le (by simp : (1:ℕ∞ω)≤∞)) (k).isClosed_carrier.isOpen_compl
    (fun x hx => ((k).field_eq_old_of_notMem hx).symm)
    (F.integral x) (hcurve x)
    (by rw [Φ.map_zero_apply,F.flow_zero]) havoid

theorem pK_norm {y : Fin 5→ℝ} (hy : y∈(k).pK) : morseNorm 5 y≤C.data.ρB := by
  have hh : morseNorm 5 y≤(k).ρB := hy.1
  have he : (k).ρB=C.data.ρB := by rw [C.rhoB_eq];rfl
  rwa [he] at hh

theorem pK_subset_ball : (k).pK⊆Metric.ball 0 (D.chart p hp).R' := by
  intro y hy
  exact mem_ball_of_morseNorm_lt ((pK_norm D F hg hp hq hε hchart hlt C K G hy).trans_lt
    (C.data.right.trans (D.rm_lt_R' p hp)))

theorem qK_subset_coordinates : (k).qK⊆qCoordinateRegion C K hg hε hchart hlt := by
  intro y hy
  have hh : CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤(k).uB^2 ∧
    ‖posPart (D.chart q hq).hk y‖^2≤K.τ^2*CancelModel.uq (D.chart q hq).hk C.data.hkq y^2+2*K.δ^2 ∧
    -K.δ≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y := hy
  have he := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).νMax_sq
  have hv : ‖posPart (D.chart q hq).hk y‖^2≤ν^2 := by
    have hm := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg K.τ)
    nlinarith [sq_nonneg (νm C K)]
  exact ⟨by linarith [hh.2.2,K.hδ],by nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖],
    (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 hv⟩

theorem qK_subset_ball : (k).qK⊆Metric.ball 0 (D.chart q hq).R' := by
  intro y hy
  have hs := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).norm_sq_lt y
      (qK_subset_coordinates D F hg hp hq hε hchart hlt C K G hy)
  exact mem_ball_of_morseNorm_lt (((k).norm_lt_rm_of_sq_lt_three_ε hq hs).trans (D.rm_lt_R' q hq))

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
