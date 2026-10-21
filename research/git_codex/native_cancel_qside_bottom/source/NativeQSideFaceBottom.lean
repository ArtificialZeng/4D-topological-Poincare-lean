import NativeQSideGeometry

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option diagnostics false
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

/-- Actual lower face to the original strip bottom. The old trajectory is
proved to avoid the actual perturbation support before both flow comparisons. -/
theorem exists_f_le_a'_of_face {y : Fin 5→ℝ}
    (hy : y∈qCoordinateRegion C K hg hε hchart hlt)
    (hu : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y=-(2*K.δ)) :
    ∃ T : ℝ, 0≤T ∧ g (Φ T ((D.chart q hq).χ y))≤a := by
  have hδ := K.hδ
  have hσ2 := sigma_sq D F hg hp hq hε hchart hlt C K G
  have hsq := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hy
  have hν := ν_sq_lt_ε D F hg hp hq hε hchart hlt C K G
  have hv2 : ‖posPart (D.chart q hq).hk y‖^2≤ν^2 := pow_le_pow_left₀ (norm_nonneg _) hy.2.2 2
  have hu2 : CancelModel.uq (D.chart q hq).hk C.data.hkq y^2=4*K.δ^2 := by
    have hh := congrArg (fun u : ℝ => u^2) hu
    rw [mul_pow,hσ2,one_mul] at hh
    nlinarith only [hh]
  have hneg2 : ‖negPart (D.chart q hq).hk y‖^2=4*K.δ^2 := by
    rw [CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq,hu2]
  let x := (D.chart q hq).χ y
  obtain ⟨t₁,ht₁,hft,hstay,_⟩ := F.exists_exit_mem_leftTube hg hq hε
    (y:=y) (by nlinarith only [hv2,hν,(hchart q hq).2])
    (by intro h;have H:=congrArg (fun z=>‖z‖^2) h;rw [hneg2,norm_zero] at H;nlinarith only [H,hδ])
    (by rw [morseNormalForm_split,hneg2];nlinarith only [K.hδsq,sq_nonneg ‖posPart (D.chart q hq).hk y‖])
    (ρ:=G.ρ₁) (by
      rw [hneg2]
      calc
        4*(4*K.δ^2*‖posPart (D.chart q hq).hk y‖^2)=16*K.δ^2*‖posPart (D.chart q hq).hk y‖^2 := by ring
        _≤16*K.δ^2*ν^2 := mul_le_mul_of_nonneg_left hv2 (by positivity)
        _≤G.ρ₁^4 := G.hδarm)
  have hmodel : ∀ s∈Icc 0 t₁, F.flow s x∈(D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq} := by
    intro s hs
    apply image_mono (fun z hz => ?_) (hstay s hs)
    have hz' : morseNorm 5 z^2≤2*ε+2*‖posPart (D.chart q hq).hk y‖^2 := hz
    exact lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le (by nlinarith only [hz',hv2,hν,(hchart q hq).2])
  let γ := fun s : ℝ => (D.chart q hq).χ.symm (F.flow s x)
  have hγ' : ∀ s∈Icc 0 t₁, HasDerivAt γ (ModelField.modelField (D.chart q hq).k (D.chart q hq).r₀ (γ s)) s :=
    F.hasDerivAt_symm_flow_Icc hq hmodel
  have hγ0 : γ 0=y := by
    dsimp only [γ]
    rw [F.flow_zero]
    exact (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y
      (((GoodCancelConsts.parameters C K hg hε hchart hlt).norm_lt_rm_of_sq_lt_three_ε hq hsq).le.trans (D.hrm q hq).2))
  have hχγ : ∀ s∈Icc 0 t₁, (D.chart q hq).χ (γ s)=F.flow s x := by
    intro s hs
    obtain ⟨z,hz,hzx⟩ := D.modelBall_subset_image_ball q hq (hmodel s hs)
    have H := (D.chart q hq).χ.map_source ((D.chart q hq).hball hz)
    rw [hzx] at H
    exact (D.chart q hq).χ.right_inv H
  have hγrm : ∀ s∈Icc 0 t₁, morseNorm 5 (γ s)<D.rm q hq := by
    intro s hs
    obtain ⟨z,hz,hzs⟩ := hmodel s hs
    dsimp only [γ]
    rw [←hzs,(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc z (hz.le.trans (D.hrm q hq).2))]
    exact hz
  have hmono : MonotoneOn (fun s=>‖negPart (D.chart q hq).hk (γ s)‖^2) (Icc 0 t₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₁)
      (fun s hs=>(ModelField.hasDerivAt_normSq_negPart_curve (D.chart q hq).hk hγ' hs).continuousAt.continuousWithinAt)
      (fun s hs=>(ModelField.hasDerivAt_normSq_negPart_curve (D.chart q hq).hk hγ' (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have := ModelField.theta_pos (D.chart q hq).hr₀ (γ s)
    positivity
  have hu_ge : ∀ s∈Icc 0 t₁, 4*K.δ^2≤‖negPart (D.chart q hq).hk (γ s)‖^2 := by
    intro s hs
    have H := hmono ⟨le_rfl,ht₁⟩ hs hs.1
    simpa only [hγ0,hneg2] using H
  have hne : ∀ s∈Icc 0 t₁, CancelModel.uq (D.chart q hq).hk C.data.hkq (γ s)≠0 := by
    intro s hs hz
    have H:=hu_ge s hs
    rw [CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq,hz] at H
    nlinarith only [H,hδ]
  have hsign : ∀ s∈Icc 0 t₁, C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq (γ s)<0 := by
    intro s hs
    by_contra hn
    have hc : ContinuousOn (fun r=>C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq (γ r)) (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      exact continuousOn_const.mul ((CancelModel.continuous_uq _ _).comp_continuousOn
        ((HasDerivAt.continuousOn hγ').mono (Icc_subset_Icc_right hs.2)))
    have hm : (0:ℝ)∈uIcc (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq (γ 0))
        (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq (γ s)) := by
      rw [mem_uIcc]
      left
      constructor
      · rw [hγ0,hu];linarith
      · exact not_lt.mp hn
    obtain ⟨r,hr,hr0⟩ := intermediate_value_uIcc hc hm
    rw [uIcc_of_le hs.1] at hr
    have hσ0 : C.σ≠0 := by rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num
    exact hne r ⟨hr.1,hr.2.trans hs.2⟩ ((mul_eq_zero.mp hr0).resolve_left hσ0)
  have hsign' : ∀ s∈Icc 0 t₁, C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq (γ s)≤-(2*K.δ) := by
    intro s hs
    have h1 := hsign s hs
    have h2 := hu_ge s hs
    rw [CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq] at h2
    have h3 : (2*K.δ)^2≤(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq (γ s))^2 := by
      simp only [mul_pow,hσ2,one_mul];nlinarith only [h2]
    nlinarith only [h1,h3,hδ]
  let z' := F.flow t₁ x
  have hz'γ : (D.chart q hq).χ (γ t₁)=z' := hχγ t₁ ⟨ht₁,le_rfl⟩
  have hnf : morseNormalForm (D.chart q hq).hk (g q) (γ t₁)=g q-ε := by
    rw [←(D.chart q hq).hnorm _ ((hγrm t₁ ⟨ht₁,le_rfl⟩).le.trans (D.hrm q hq).2),hz'γ]
    exact hft
  have hprod := ModelField.normSq_negPart_mul_posPart_const (D.chart q hq).hk hγ' t₁ ⟨ht₁,le_rfl⟩
  rw [hγ0,hneg2] at hprod
  have hharm := G.harm (γ t₁) hnf (hsign t₁ ⟨ht₁,le_rfl⟩) (by
    rw [hprod]
    calc
      4*(4*K.δ^2*‖posPart (D.chart q hq).hk y‖^2)=16*K.δ^2*‖posPart (D.chart q hq).hk y‖^2 := by ring
      _≤16*K.δ^2*ν^2 := mul_le_mul_of_nonneg_left hv2 (by positivity)
      _≤G.ρ₁^4 := G.hδarm)
  rw [hz'γ] at hharm
  obtain ⟨havoid₂,hfT₂⟩ := hharm
  have hz'basin := notMem_basin_of_f_lt D F hg hp hq hε hchart hlt C K G hfT₂
  have hseg_basin : ∀ s∈Icc 0 t₁, F.flow s x∉F.indexZeroBasin p hp := by
    intro s hs hm
    apply hz'basin
    have H := (F.flow_mem_indexZeroBasin_iff C.data.hkp (t₁-s)).2 hm
    rwa [F.add,add_sub_cancel] at H
  have havoid₁ : ∀ s∈Icc 0 t₁, F.flow s x∉(GoodCancelConsts.parameters C K hg hε hchart hlt).carrier := by
    intro s hs hK
    rcases hK with (hKp|hKq)|hS
    · have h1 := D.modelBall_subset_image_ball q hq (hmodel s hs)
      have h2 := image_mono (pK_subset_ball D F hg hp hq hε hchart hlt C K G) hKp
      exact (D.disjoint p hp q hq (GoodCancelConsts.parameters C K hg hε hchart hlt).p_ne_q).notMem_of_mem_left h2 h1
    · obtain ⟨y',hy',hy'x⟩ := hKq
      have h1 : γ s=y' := by
        dsimp only [γ]
        rw [←hy'x,(D.chart q hq).χ.left_inv ((D.chart q hq).hball (qK_subset_ball D F hg hp hq hε hchart hlt C K G hy'))]
      have H := hsign' s hs
      rw [h1] at H
      have hu' : -K.δ≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y' := hy'.2.2
      linarith
    · exact hseg_basin s hs (closedFlowTube_subset_basin D F hg hp hq hε hchart hlt C K G hS)
  have hΦ₁ : Φ t₁ x=z' := cancellationFlow_eq_flow_of_avoid D F hg hp hq hε hchart hlt C K G Φ hcurve
    (fun s hs=>havoid₁ s (Ico_subset_Icc_self hs)) t₁ ⟨ht₁,le_rfl⟩
  have hΦ₂ : Φ G.T₂ z'=F.flow G.T₂ z' := cancellationFlow_eq_flow_of_avoid D F hg hp hq hε hchart hlt C K G Φ hcurve
    (fun s hs=>havoid₂ s (Ico_subset_Icc_self hs)) G.T₂ ⟨G.hT₂,le_rfl⟩
  refine ⟨t₁+G.T₂,by linarith [G.hT₂],?_⟩
  change g (Φ (t₁+G.T₂) x)≤a
  rw [add_comm t₁ G.T₂,Φ.map_add,hΦ₁,hΦ₂]
  exact hfT₂.le

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
