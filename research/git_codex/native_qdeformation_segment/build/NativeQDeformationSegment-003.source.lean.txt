import NativeQStayCheckpoint
import NativeCancellationBuffers
import NativeQZScale

/-! Actual uniform q-chart containment of the deformed reversed projection
segment. The original-input theorem internally consumes the proved CP1. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQChartZTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

section Generic
variable {crit : Finset (CappedCylinder (U:Set P))}
  {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {q : CappedCylinder (U:Set P)} (hq : q∈crit)

omit [T2Space P] in
/-- Native counterpart of reference CancelTransverse.eventually_segment_mem.
Compactness of the whole closed time interval gives one r-neighborhood.
The chart is used only in its actual rm ball, where it is continuous. -/
theorem eventually_segment_mem {lo hi c₂ ν : ℝ} (hν : 0<ν)
    {x : CappedCylinder (U:Set P)} (hx : x∈nativeTransverseTube F hq lo hi c₂)
    (hstay : ∀ s∈uIcc 0 (c₂-g x), F.flow s (F.π c₂ x)∈qChartBall D q hq) :
    ∀ᶠ r in 𝓝 (0:ℝ),
      morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r
        (nativeTransverseCoordinates F hq c₂ x))<D.rm q hq ∧
      ∀ s∈uIcc 0 (c₂-g x), F.flow s ((D.chart q hq).χ
        (nativeTransverseLevelLift (D:=D) hq ν r
          (nativeTransverseCoordinates F hq c₂ x)))∈qChartBall D q hq := by
  let L := fun r : ℝ => nativeTransverseLevelLift (D:=D) hq ν r
    (nativeTransverseCoordinates F hq c₂ x)
  have hLc : Continuous L :=
    (TransverseField.contDiff_lev hq hν).continuous.comp (continuous_id.prodMk continuous_const)
  have hOo : IsOpen {z : ℝ×ℝ | morseNorm 5 (L z.2)<D.rm q hq} :=
    (isOpen_morseNorm_lt (D.rm q hq)).preimage (hLc.comp continuous_snd)
  have hχ : ContinuousOn (fun z : ℝ×ℝ => (D.chart q hq).χ (L z.2))
      {z : ℝ×ℝ | morseNorm 5 (L z.2)<D.rm q hq} :=
    (D.chart q hq).hχ.continuousOn.comp (hLc.comp continuous_snd).continuousOn
      fun z hz => mem_ball_of_morseNorm_lt (hz.trans (D.rm_lt_R' q hq))
  have hpair : ContinuousOn (fun z : ℝ×ℝ => (z.1,(D.chart q hq).χ (L z.2)))
      {z : ℝ×ℝ | morseNorm 5 (L z.2)<D.rm q hq} :=
    continuousOn_fst.prodMk hχ
  have hΦ : ContinuousOn (fun z : ℝ×ℝ => F.flow z.1 ((D.chart q hq).χ (L z.2)))
      {z : ℝ×ℝ | morseNorm 5 (L z.2)<D.rm q hq} :=
    F.smooth.continuous.comp_continuousOn hpair
  have hA : IsOpen ({z : ℝ×ℝ | morseNorm 5 (L z.2)<D.rm q hq} ∩
      (fun z : ℝ×ℝ => F.flow z.1 ((D.chart q hq).χ (L z.2))) ⁻¹' qChartBall D q hq) :=
    hΦ.isOpen_inter_preimage hOo (D.isOpen_modelBall q hq)
  have hsub : uIcc 0 (c₂-g x) ×ˢ ({0}:Set ℝ) ⊆
      {z : ℝ×ℝ | morseNorm 5 (L z.2)<D.rm q hq} ∩
        (fun z : ℝ×ℝ => F.flow z.1 ((D.chart q hq).χ (L z.2))) ⁻¹' qChartBall D q hq := by
    rintro ⟨s,r⟩ ⟨hs,hr⟩
    rw [mem_singleton_iff] at hr
    subst hr
    constructor
    · change morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν 0
        (nativeTransverseCoordinates F hq c₂ x))<D.rm q hq
      rw [TransverseField.lev_zero hq hν]
      exact (TransverseField.tube_w_spec F hq hx).1
    · change F.flow s ((D.chart q hq).χ (nativeTransverseLevelLift (D:=D) hq ν 0
        (nativeTransverseCoordinates F hq c₂ x)))∈qChartBall D q hq
      rw [TransverseField.lev_zero hq hν,(TransverseField.tube_w_spec F hq hx).2]
      exact hstay s hs
  obtain ⟨u,v,_,hv,hsu,h0v,huv⟩ :=
    generalized_tube_lemma isCompact_uIcc isCompact_singleton hA hsub
  have hvn : v∈𝓝 (0:ℝ) := hv.mem_nhds (h0v rfl)
  filter_upwards [hvn] with r hr
  refine ⟨(huv (show ((0:ℝ),r)∈u×ˢv from ⟨hsu left_mem_uIcc,hr⟩)).1,?_⟩
  intro s hs
  exact (huv (show (s,r)∈u×ˢv from ⟨hsu hs,hr⟩)).2

omit [T2Space P] in
/-- The same compact argument also controls the actual deformed point and
its actual reversed-pi segment, using the already proved G identities. -/
theorem eventually_deformation_segment_mem
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {lo hi c₂ ν : ℝ} (hν : 0<ν)
    (hc₂ : c₂=g q-ν) (hreg : g ⁻¹' Ioo lo hi⊆F.regularFlowDomain c₂)
    (hc₂ab : c₂∈Ioo a b) (hc₂lh : c₂∈Ioo lo hi)
    {x : CappedCylinder (U:Set P)} (hx : x∈nativeTransverseTube F hq lo hi c₂)
    (hstay : ∀ s∈uIcc 0 (c₂-g x), F.flow s (F.π c₂ x)∈qChartBall D q hq) :
    ∀ᶠ r in 𝓝 (0:ℝ),
      morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r
        (nativeTransverseCoordinates F hq c₂ x))<D.rm q hq ∧
      nativeLevelDeformation F hq c₂ ν r x∈nativeTransverseTube F hq lo hi c₂ ∧
      (∀ s∈uIcc 0 (c₂-g x), F.flow s ((D.chart q hq).χ
        (nativeTransverseLevelLift (D:=D) hq ν r
          (nativeTransverseCoordinates F hq c₂ x)))∈qChartBall D q hq) ∧
      ∀ s∈uIcc 0 (c₂-g (nativeLevelDeformation F hq c₂ ν r x)),
        F.flow s (F.π c₂ (nativeLevelDeformation F hq c₂ ν r x))∈qChartBall D q hq := by
  filter_upwards [eventually_segment_mem F hq hν hx hstay,
    TransverseField.eventually_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx] with r hr hG
  refine ⟨hr.1,hG.1,hr.2,?_⟩
  rw [hG.2.1,TransverseField.π_G F hq hg hν hc₂ hreg hc₂ab hc₂lh hx hr.1]
  exact hr.2
end Generic

/-- Original raw DS184 formulas, actual CP1 invoked internally, followed by
the compact segment argument. No hstay/uniformity or domain certificate input. -/
theorem native_qdeformation_segment_from_original
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    let ε₁ := ((D.chart p hp).r₀^2/2+ε)/2
    let ν := ((D.chart q hq).r₀^2/2+ε)/2
    let c₁ := g p+ε₁
    let c₂ := g q-ν
    let η := min (ε₁-(D.chart p hp).r₀^2/2) (ν-(D.chart q hq).r₀^2/2)/2
    let x := (D.chart q hq).χ y
    x∈nativeTransverseTube F hq (c₁-η) (c₂+η) c₂ →
    ∀ᶠ r in 𝓝 (0:ℝ),
      morseNorm 5 (nativeTransverseLevelLift (D:=D) hq ν r
        (nativeTransverseCoordinates F hq c₂ x))<D.rm q hq ∧
      nativeLevelDeformation F hq c₂ ν r x∈nativeTransverseTube F hq (c₁-η) (c₂+η) c₂ ∧
      (∀ s∈uIcc 0 (c₂-g x), F.flow s ((D.chart q hq).χ
        (nativeTransverseLevelLift (D:=D) hq ν r
          (nativeTransverseCoordinates F hq c₂ x)))∈qChartBall D q hq) ∧
      ∀ s∈uIcc 0 (c₂-g (nativeLevelDeformation F hq c₂ ν r x)),
        F.flow s (F.π c₂ (nativeLevelDeformation F hq c₂ ν r x))∈qChartBall D q hq := by
  dsimp only
  intro hx
  have hstay := NativeQStayCheckpoint.native_qstay_from_original D F hg hp hq hε hchart hlt hy hx
  have hstayπ := NativeQScaleTargets.flow_segment_pi_mem_qChartBall F (hq:=hq) hstay
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  let ε₁ := ((D.chart p hp).r₀^2/2+ε)/2
  let ν := ((D.chart q hq).r₀^2/2+ε)/2
  let c₁ := g p+ε₁
  let c₂ := g q-ν
  let η := min (ε₁-(D.chart p hp).r₀^2/2) (ν-(D.chart q hq).r₀^2/2)/2
  have hν : 0<ν := buf.eps_right.2.2
  have hη : 0<η := buf.eta_pos
  have hc : c₁<c₂ := buf.c_lt
  have hsl : a<c₁-η := buf.strip_left
  have hsr : c₂+η<b := buf.strip_right
  have hab : c₂∈Ioo a b := ⟨by linarith,by linarith⟩
  have hlh : c₂∈Ioo (c₁-η) (c₂+η) := ⟨by linarith,by linarith⟩
  have hreg : g ⁻¹' Ioo (c₁-η) (c₂+η)⊆F.regularFlowDomain c₂ := by
    intro x hx
    exact buf.tube_flow_domain ⟨hx.1.le,hx.2.le⟩
  exact eventually_deformation_segment_mem F hq hg hν rfl hreg hab hlh hx hstayπ

end Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment
