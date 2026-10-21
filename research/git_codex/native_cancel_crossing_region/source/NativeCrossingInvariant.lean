import NativeCrossingRates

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


include G
open NativeQChartFlowODETargets

theorem no_min_pBall {ρs : ℝ} (hAs : C.data.ρA≤ρs)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hzC : z∈crossingRegion C K hg hε hchart hlt ρs) (hz : z∈pBall C)
    (hmin : IsLocalMin (fun t=>g (Φ t z)) 0)
    (hconst : ∀ t : ℝ,lyapunovFunction C K hg hε hchart hlt (Φ t z)=lyapunovFunction C K hg hε hchart hlt z) : False := by
  let y := (D.chart p hp).χ.symm z
  let v := PChartFlowRates.actualPVelocity (k) y
  have hy0 : y≠0 := p_inverse_nonzero_of_crossing D F hg hp hq hε hchart hlt C K G hAs hzC hz
  have hsq := pBall_inverse_sq D F hg hp hq hε hchart hlt C K hz
  have hDot : CancelModel.dot y v=0 := hmin.hasDerivAt_eq_zero (height_deriv_p0 D F hg hp hq hε hchart hlt C K G Φ hΦ hz)
  have hd := (PNormalizedDefect.nativePNormalizedDefectTarget_holds D F hg hp hq hε hchart hlt C K).2
    Φ hΦ z 0 (by simpa only [pBall,Φ.map_zero_apply] using hz) (by simpa only [Φ.map_zero_apply] using hy0)
  simp only [Φ.map_zero_apply] at hd
  have he : (fun t=>CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm (Φ t z)))=ᶠ[𝓝 (0:ℝ)]
      (fun _=>lyapunovFunction C K hg hε hchart hlt z) := by
    filter_upwards [(hΦ z).continuous.continuousAt.preimage_mem_nhds
      ((isOpen_pBall D F hg hp hq hε hchart hlt C K G).mem_nhds (by simpa only [Φ.map_zero_apply] using hz))] with t ht
    rw [←lyapunov_of_pBall D F hg hp hq hε hchart hlt C K ht]
    exact hconst t
  have hD : CancelModel.axialDefectDeriv C.e₁ y v=0 := hd.unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq he)
  have hE : CancelModel.dot C.e₁ v=0 := by
    rw [CancelModel.axialDefectDeriv_apply,hDot,mul_zero,zero_sub,neg_eq_zero] at hD
    exact (mul_eq_zero.mp hD).resolve_left (inv_ne_zero (CancelModel.morseNorm_pos hy0).ne')
  obtain ⟨A,B,hv⟩ := pVelocity_span_of_defect_zero D F hg hp hq hε hchart hlt C K G hsq hy0 hD
  change v=A • y+B • C.e₁ at hv
  have hvv : CancelModel.dot v v=0 := calc
    CancelModel.dot v v=CancelModel.dot (A • y+B • C.e₁) v := congrArg (fun w=>CancelModel.dot w v) hv
    _=A*CancelModel.dot y v+B*CancelModel.dot C.e₁ v := by rw [CancelModel.dot_add_left,CancelModel.dot_smul_left,CancelModel.dot_smul_left]
    _=0 := by rw [hDot,hE];ring
  rw [CancelModel.dot_self] at hvv
  have hv0 : v=0 := (ModelField.morseNorm_eq_zero_iff v).mp ((pow_eq_zero_iff two_ne_zero).mp hvv)
  exact pVelocity_ne_zero D F hg hp hq hε hchart hlt C K hsq hv0

theorem no_min_middle {ρs : ℝ}
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) (hΦ : ∀ z,IsMIntegralCurve (fun t=>Φ t z) (k).field)
    {z : CappedCylinder (U:Set P)} (hz : z∈middle C K hg hε hchart hlt)
    (hlo : (k).middle.lo₂<g z) (hhi : g z<(k).middle.hi₁)
    (hcon : ∀ t : ℝ,0≤t → Φ t z∈crossingRegion C K hg hε hchart hlt ρs)
    (hmin : IsLocalMin (fun t=>g (Φ t z)) 0)
    (hconst : ∀ t : ℝ,lyapunovFunction C K hg hε hchart hlt (Φ t z)=lyapunovFunction C K hg hε hchart hlt z) : False := by
  have hT := (k).middle.carrier_subset_orientedTube hg hz.1
  have hd := (NativeMiddleNewFlowDerivatives.rates D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hΦ hT hz.2.1 hz.2.2).1
  have hzero := hmin.hasDerivAt_eq_zero hd
  by_cases hζ0 : (k).middle.ζ z=0
  · have hb : (k).middle.β z=1 := by
      change CancelModel.cut (K.δ^2) ((2*K.δ)^2) (‖(k).middle.ζ z‖^2)=1
      rw [hζ0,norm_zero]
      exact CancelModel.cut_eq_one (k).middle.δ_sq_lt_two (by simpa only [zero_pow (by decide : 2≠0)] using sq_nonneg K.δ)
    rw [hb] at hzero
    norm_num at hzero
  by_cases hn : ‖(k).middle.ζ z‖<K.δ'
  · obtain ⟨t,_,ht⟩ := exists_lyapunov_lt_middle D F hg hp hq hε hchart hlt C K G Φ hΦ hz hlo hhi hζ0 hn hcon
    rw [hconst t] at ht
    exact lt_irrefl _ ht
  · have hb : (k).middle.β z=0 := by
      apply CancelModel.cut_eq_zero (k).middle.δ_sq_lt_two
      have hn := le_of_not_gt hn
      change (2*K.δ)^2≤‖(k).middle.ζ z‖^2
      exact pow_le_pow_left₀ (by linarith [K.hδ]) (K.hδδ'.le.trans hn) 2
    rw [hb] at hzero
    norm_num at hzero

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
