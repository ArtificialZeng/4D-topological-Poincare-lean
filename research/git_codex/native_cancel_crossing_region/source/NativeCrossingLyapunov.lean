import NativeCrossingRegionGeometry
import NativeCrossingFlowTools
import NativeQPositiveLyapunov
import NativeMiddleTubeBasin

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

local notation "Y" => pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀
local notation "H" => flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀

include hg hε hchart hlt K

theorem pBall_target {x : CappedCylinder (U:Set P)} (hx : x∈pBall C) : x∈(D.chart p hp).χ.target := by
  obtain ⟨y,hy,rfl⟩ := hx
  exact (D.chart p hp).χ.map_source ((D.chart p hp).hsrc y
    (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).le.trans (D.hrm p hp).2))

theorem pBall_inverse_sq {x : CappedCylinder (U:Set P)} (hx : x∈pBall C) :
    morseNorm 5 ((D.chart p hp).χ.symm x)^2<3*ε := by
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [(D.chart p hp).χ.left_inv ((D.chart p hp).hsrc y
    (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).le.trans (D.hrm p hp).2))]

theorem disjoint_pBall_qBall : Disjoint (pBall C) (qBall C) := by
  refine (D.disjoint p hp q hq (k).p_ne_q).mono ?_ ?_
  · rintro x ⟨y,hy,rfl⟩
    exact ⟨y,mem_ball_of_morseNorm_lt (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).trans (D.rm_lt_R' p hp)),rfl⟩
  · rintro x ⟨y,hy,rfl⟩
    exact ⟨y,mem_ball_of_morseNorm_lt (((k).norm_lt_rm_of_sq_lt_three_ε hq hy).trans (D.rm_lt_R' q hq)),rfl⟩

theorem lyapunov_of_pBall {x : CappedCylinder (U:Set P)} (hx : x∈pBall C) :
    lyapunovFunction C K hg hε hchart hlt x=CancelModel.axialDefect C.e₁ ((D.chart p hp).χ.symm x) := by
  simp only [lyapunovFunction,ite_eq_left hx]

theorem lyapunov_of_qBall {x : CappedCylinder (U:Set P)} (hx : x∈qBall C) :
    lyapunovFunction C K hg hε hchart hlt x=qAxialDefect C ((D.chart q hq).χ.symm x) := by
  have hp : x∉pBall C := fun h=>(disjoint_pBall_qBall D F hg hp hq hε hchart hlt C K).notMem_of_mem_left h hx
  simp only [lyapunovFunction,ite_eq_right hp,ite_eq_left hx]

theorem sheet_radius {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))} (hv : ‖v‖<G.δ'') :
    morseNorm 5 (transitionSheet hq C.data.ν C.data.u₀ v)<D.rm q hq := by
  have hsq := LevelTransition.morseNorm_sheet_sq hq C.data.hν C.data.u_pure C.data.u_sq v
  have hvsq : ‖v‖^2<ε := (G.hHσ v hv).1
  have hν : C.data.ν<ε := by rw [C.nu_eq]; unfold upperEps; linarith [(hchart q hq).1]
  apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
  rw [hsq]
  linarith [(hchart q hq).2]

theorem contDiffAt_sheetCoordinates {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))} (hv : ‖v‖<G.δ'') : ContDiffAt ℝ ∞ Y v := by
  have hpB : H v∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
    obtain ⟨y,hy,hχ⟩ := (G.hHσ v hv).2.1
    exact ⟨y,mem_ball_of_morseNorm_lt
      (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).trans (D.rm_lt_R' p hp)),hχ⟩
  exact (((D.chart p hp).contMDiffAt_symm hpB).comp v
    (LevelTransition.contMDiffAt_H hq F C.data.hν _ _ _
      (sheet_radius D F hg hp hq hε hchart hlt C K G hv))).contDiffAt

theorem sheetCoordinates_ne_zero {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))} (hv : ‖v‖<G.δ'') : Y v≠0 := by
  intro hz
  have hax := (G.hHσ v hv).2.2
  rw [hz] at hax
  simp [transitionAxial] at hax

theorem hasFDerivAt_sheetAxialDefect {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))} (hv : ‖v‖<G.δ'') :
    HasFDerivAt (sheetAxialDefect C)
      ((CancelModel.axialDefectDeriv C.e₁ (Y v)).comp (fderiv ℝ Y v)) v :=
  (CancelModel.hasFDerivAt_axialDefect C.e₁
    (sheetCoordinates_ne_zero D F hg hp hq hε hchart hlt C K G hv)).comp v
      ((contDiffAt_sheetCoordinates D F hg hp hq hε hchart hlt C K G hv).differentiableAt (by simp)).hasFDerivAt

theorem sheetCoordinates_Z {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hv : ‖v‖<G.δ'') :
    NativeLevelTransitionTargets.pChartZ F hp hq (g q-C.data.ν) C.data.ν (Y v)=
      -(fderiv ℝ Y v v) := by
  have hvrm := sheet_radius D F hg hp hq hε hchart hlt C K G hv
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hsl : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
  have hsr : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
  have hc : g p+lowerEps D hp ε<g q-upperEps D hq ε := buf.c_lt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hc₁ab : g p+C.data.γ∈Ioo a b := by
    rw [C.gamma_eq]
    constructor <;> linarith
  have hord : (k).middle.c₁-(k).middle.η<g p+C.data.γ ∧
      g p+C.data.γ<g q-C.data.ν ∧ g q-C.data.ν<(k).middle.c₂+(k).middle.η := by
    refine ⟨?_,C.data.levels,?_⟩
    · change (k).middle.c₁-(k).middle.η<(k).middle.c₁
      linarith [(k).middle.hη]
    · change (k).middle.c₂<(k).middle.c₂+(k).middle.η
      linarith [(k).middle.hη]
  have hχY : (D.chart p hp).χ (Y v)=H v :=
    (D.chart p hp).χ.right_inv (pBall_target D F hg hp hq hε hchart hlt C K (G.hHσ v hv).2.1)
  have hx := LevelTransition.H_mem_tube hq F hg C.data.hν rfl hord hc₁ab (k).middle.hc₂ab
    (k).middle.hreg C.data.u_pure C.data.u_sq hvrm
  have hpB : H v∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
    obtain ⟨y,hy,hχ⟩ := (G.hHσ v hv).2.1
    exact ⟨y,mem_ball_of_morseNorm_lt
      (((k).norm_lt_rm_of_sq_lt_three_ε hp hy).trans (D.rm_lt_R' p hp)),hχ⟩
  have hφ := ((D.chart p hp).contMDiffAt_symm hpB).mdifferentiableAt (by simp)
  have h1 := TransverseField.hasDerivAt_G F hq hg C.data.hν hx hφ
  have hZv : NativeLevelTransitionTargets.pChartZ F hp hq (g q-C.data.ν) C.data.ν (Y v)=
      (NormedSpace.fromTangentSpace ((D.chart p hp).χ.symm (H v)))
        (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm (H v)
          (NativeTransverseFieldTargets.nativeTransverseField F hq (g q-C.data.ν) C.data.ν (H v))) := by
    unfold NativeLevelTransitionTargets.pChartZ
    rw [hχY]
    rfl
  rw [←hZv] at h1
  have h2 : (fun r : ℝ=>Y (Real.exp (-r) • v))=
      fun r=>(D.chart p hp).χ.symm
        (NativeTransverseFieldTargets.nativeLevelDeformation F hq (g q-C.data.ν) C.data.ν r (H v)) := by
    funext r
    rw [LevelTransition.G_H hq F hg C.data.hν rfl hord hc₁ab (k).middle.hc₂ab
      (k).middle.hreg C.data.u_pure C.data.u_sq hvrm r]
    rfl
  have h3 : HasDerivAt (fun r : ℝ=>Y (Real.exp (-r) • v))
      (NativeLevelTransitionTargets.pChartZ F hp hq (g q-C.data.ν) C.data.ν (Y v)) 0 := by
    rw [h2]
    exact h1
  have hf : HasFDerivAt Y (fderiv ℝ Y v) (Real.exp (-0) • v) := by
    rw [neg_zero,Real.exp_zero,one_smul]
    exact ((contDiffAt_sheetCoordinates D F hg hp hq hε hchart hlt C K G hv).differentiableAt (by simp)).hasFDerivAt
  have h4 := hf.comp_hasDerivAt (0:ℝ) (LevelTransition.hasDerivAt_exp_smul v)
  rw [h3.unique h4,map_neg]

theorem fderiv_sheet_self_pos {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hv0 : v≠0) (hv : ‖v‖<G.δ'') : 0<fderiv ℝ (sheetAxialDefect C) v v := by
  rw [(hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hv).fderiv,
    ContinuousLinearMap.comp_apply]
  have hn := G.hLσ v hv0 hv
  rw [sheetCoordinates_Z D F hg hp hq hε hchart hlt C K G hv,map_neg] at hn
  rw [←PBallNonzero.pb_defect_eq] at hn
  linarith

theorem fderiv_sheet_self_nonneg {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hv : ‖v‖<G.δ'') : 0≤ fderiv ℝ (sheetAxialDefect C) v v := by
  by_cases hz : v=0
  · rw [hz,map_zero]
  · exact (fderiv_sheet_self_pos D F hg hp hq hε hchart hlt C K G hz hv).le

theorem sheetAxialDefect_nonneg (v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) :
    0≤ sheetAxialDefect C v := CancelModel.axialDefect_nonneg C.e₁_unit _

theorem sheetAxialDefect_zero : sheetAxialDefect C 0=0 := by
  have hY0 : Y 0=C.data.y₀ := by
    unfold pChartTransition flowedTransitionSheet
    rw [LevelTransition.sheet_zero hq C.data.hν C.data.u_pure,C.data.entry,
      (D.chart p hp).χ.left_inv ((D.chart p hp).hsrc C.data.y₀
        (C.data.y_mem.le.trans (D.hrm p hp).2))]
  change CancelModel.axialDefect C.e₁ (Y 0)=0
  rw [hY0]
  have he : C.data.y₀=morseNorm 5 C.data.y₀ • C.e₁ := by
    rw [C.e₁_eq,CancelAxisTube.AxisData.axis,smul_smul,
      mul_inv_cancel₀ C.data.y_norm_pos.ne',one_smul]
  rw [he]
  exact CancelModel.axialDefect_smul_self C.e₁_unit C.data.y_norm_pos

theorem sheetAxialDefect_smul_le {v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))}
    (hv : ‖v‖<G.δ'') {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    sheetAxialDefect C (a • v)≤ sheetAxialDefect C v := by
  have hd : ∀ r∈Icc a 1, HasDerivAt (fun t : ℝ=>sheetAxialDefect C (t • v))
      (fderiv ℝ (sheetAxialDefect C) (r • v) v) r := by
    intro r hr
    have hrv : ‖r • v‖<G.δ'' := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.le.trans hr.1)]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2).trans_lt hv
    have h := (hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hrv).comp_hasDerivAt
      r ((hasDerivAt_id r).smul_const v)
    rw [←(hasFDerivAt_sheetAxialDefect D F hg hp hq hε hchart hlt C K G hrv).fderiv] at h
    convert! h using 1
    simp only [one_smul]
  have hm : MonotoneOn (fun t : ℝ=>sheetAxialDefect C (t • v)) (Icc a 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a 1)
      (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    rw [interior_Icc] at hr
    rw [(hd r (Ioo_subset_Icc_self hr)).deriv]
    have hrv : ‖r • v‖<G.δ'' := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.le.trans hr.1.le)]
      exact (mul_le_of_le_one_left (norm_nonneg v) hr.2.le).trans_lt hv
    have h := fderiv_sheet_self_nonneg D F hg hp hq hε hchart hlt C K G hrv
    rw [map_smul,smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h (ha.trans hr.1)
  simpa only [one_smul] using hm (left_mem_Icc.2 ha1) (right_mem_Icc.2 ha1) ha1

theorem qNormProduct_nonneg (y : Fin 5→ℝ) :
    0≤ NativeQPositiveFaceTargets.qNormProductSq C y := by
  unfold NativeQPositiveFaceTargets.qNormProductSq
  positivity

theorem rζ_nonneg (y : Fin 5→ℝ) : 0≤ rζ C y := by
  have h : C.data.ν≤ Real.sqrt (C.data.ν^2+NativeQPositiveFaceTargets.qNormProductSq C y) := by
    rw [Real.le_sqrt C.data.hν.le (add_nonneg (sq_nonneg _) (qNormProduct_nonneg D F hg hp hq hε hchart hlt C K y))]
    linarith [qNormProduct_nonneg D F hg hp hq hε hchart hlt C K y]
  unfold rζ
  linarith

theorem rζ_mul (y : Fin 5→ℝ) :
    rζ C y*(2*C.data.ν+rζ C y)=NativeQPositiveFaceTargets.qNormProductSq C y := by
  have h := Real.sq_sqrt (add_nonneg (sq_nonneg C.data.ν)
    (qNormProduct_nonneg D F hg hp hq hε hchart hlt C K y))
  unfold rζ
  nlinarith

theorem rζ_mono {y z : Fin 5→ℝ}
    (h : NativeQPositiveFaceTargets.qNormProductSq C y≤ NativeQPositiveFaceTargets.qNormProductSq C z) :
    rζ C y≤ rζ C z := by
  unfold rζ
  have hs : C.data.ν^2+NativeQPositiveFaceTargets.qNormProductSq C y≤
      C.data.ν^2+NativeQPositiveFaceTargets.qNormProductSq C z := by linarith
  linarith [Real.sqrt_le_sqrt hs]

theorem rζ_eq_of {y : Fin 5→ℝ} {r : ℝ} (hr : 0≤r)
    (h : r*(2*C.data.ν+r)=NativeQPositiveFaceTargets.qNormProductSq C y) : r=rζ C y := by
  have hm := rζ_mul D F hg hp hq hε hchart hlt C K y
  have hn := rζ_nonneg D F hg hp hq hε hchart hlt C K y
  have hv := C.data.hν
  nlinarith

theorem rζ_zero_of_product_zero {y : Fin 5→ℝ}
    (h : NativeQPositiveFaceTargets.qNormProductSq C y=0) : rζ C y=0 := by
  unfold rζ
  rw [h,add_zero,Real.sqrt_sq C.data.hν.le]
  ring

theorem ζhat_of_posPart_zero {y : Fin 5→ℝ} (h : posPart (D.chart q hq).hk y=0) : ζhat C y=0 := by
  unfold ζhat
  rw [h,smul_zero]

theorem norm_ζhat_of_ne {y : Fin 5→ℝ} (h : posPart (D.chart q hq).hk y≠0) :
    ‖ζhat C y‖=Real.sqrt (rζ C y) := by
  unfold ζhat
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),mul_one]

theorem norm_ζhat_le (y : Fin 5→ℝ) : ‖ζhat C y‖≤ Real.sqrt (rζ C y) := by
  by_cases h : posPart (D.chart q hq).hk y=0
  · rw [ζhat_of_posPart_zero D F hg hp hq hε hchart hlt C K h,norm_zero]
    exact Real.sqrt_nonneg _
  · exact (norm_ζhat_of_ne D F hg hp hq hε hchart hlt C K h).le

theorem ζhat_zero_iff (y : Fin 5→ℝ) :
    ζhat C y=0 ↔ NativeQPositiveFaceTargets.qNormProductSq C y=0 := by
  constructor
  · intro h
    by_cases hv : posPart (D.chart q hq).hk y=0
    · simp only [NativeQPositiveFaceTargets.qNormProductSq,hv,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
    · have hn := norm_ζhat_of_ne D F hg hp hq hε hchart hlt C K hv
      rw [h,norm_zero] at hn
      have hr : rζ C y=0 := le_antisymm (Real.sqrt_eq_zero'.mp hn.symm)
        (rζ_nonneg D F hg hp hq hε hchart hlt C K y)
      have hm := rζ_mul D F hg hp hq hε hchart hlt C K y
      rw [hr,zero_mul] at hm
      exact hm.symm
  · intro h
    unfold ζhat
    rw [rζ_zero_of_product_zero D F hg hp hq hε hchart hlt C K h,Real.sqrt_zero,zero_mul,zero_smul]

theorem continuous_ζhat : Continuous (ζhat C) := by
  have hQ : Continuous (NativeQPositiveFaceTargets.qNormProductSq C) :=
    ((ModelField.negPartL (D.chart q hq).hk).continuous.norm.pow 2).mul
      ((ModelField.posPartL (D.chart q hq).hk).continuous.norm.pow 2)
  have hr : Continuous (rζ C) := continuous_const.add ((continuous_const.add hQ).sqrt)
  have hpcont : Continuous (posPart (D.chart q hq).hk) := (ModelField.posPartL (D.chart q hq).hk).continuous
  refine continuous_iff_continuousAt.mpr (fun y=>?_)
  by_cases hz : posPart (D.chart q hq).hk y=0
  · have hQ0 : NativeQPositiveFaceTargets.qNormProductSq C y=0 := by
      simp only [NativeQPositiveFaceTargets.qNormProductSq,hz,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
    rw [ContinuousAt,ζhat_of_posPart_zero D F hg hp hq hε hchart hlt C K hz]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _=>norm_nonneg _) (fun z=>norm_ζhat_le D F hg hp hq hε hchart hlt C K z) ?_
    have h : Tendsto (fun z=>Real.sqrt (rζ C z)) (𝓝 y) (𝓝 (Real.sqrt (rζ C y))) := hr.sqrt.continuousAt
    rwa [rζ_zero_of_product_zero D F hg hp hq hε hchart hlt C K hQ0,Real.sqrt_zero] at h
  · exact ((hr.sqrt.continuousAt).mul (hpcont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz))).smul hpcont.continuousAt

theorem norm_ζhat_le_δ' {y : Fin 5→ℝ}
    (hQ : NativeQPositiveFaceTargets.qNormProductSq C y≤NativeQPositiveFaceTargets.qNormProductBound C K) :
    ‖ζhat C y‖≤ K.δ' := by
  have hm := rζ_mul D F hg hp hq hε hchart hlt C K y
  have hn := rζ_nonneg D F hg hp hq hε hchart hlt C K y
  have hr : rζ C y≤K.δ'^2 := by
    dsimp only [NativeQPositiveFaceTargets.qNormProductBound] at hQ
    nlinarith [C.data.hν,sq_nonneg K.δ']
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_ζhat_le D F hg hp hq hε hchart hlt C K y) 2
  rw [Real.sq_sqrt hn] at hs
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) K.hδ'.le two_ne_zero).mp (hs.trans hr)

include G in
theorem ζ_eq_ζhat {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε)
    (hT : (D.chart q hq).χ y∈(k).middle.orientedTube) :
    (k).middle.ζ ((D.chart q hq).χ y)=ζhat C y := by
  have hstay := NativeQPositiveFaceCore.chart_segment_stay D F hp hq hg hε hchart hlt C K G hy hT.1.1
  obtain ⟨μ,hμ,hζ⟩ := NativeQScaleTargets.exists_smul_posPart_of_stay F hg rfl C.data.hν
    (k).middle.hc₂ab (k).middle.hreg ((k).norm_lt_rm_of_sq_lt_three_ε hq hy) hT.1 hstay
  change (k).middle.ζ ((D.chart q hq).χ y)=μ • posPart (D.chart q hq).hk y at hζ
  have hprod := NativeQPositiveFaceCore.qNormProductSq_eq_ζ D F hp hq hg hε hchart hlt C K G hy hT
  have hr : ‖(k).middle.ζ ((D.chart q hq).χ y)‖^2=rζ C y :=
    rζ_eq_of D F hg hp hq hε hchart hlt C K (sq_nonneg _) hprod
  by_cases hz : posPart (D.chart q hq).hk y=0
  · rw [ζhat_of_posPart_zero D F hg hp hq hε hchart hlt C K hz,hζ,hz,smul_zero]
  · unfold ζhat
    rw [hζ,norm_smul,Real.norm_eq_abs,abs_of_pos hμ,mul_pow] at hr
    rw [hζ]
    congr 1
    have hn : 0<‖posPart (D.chart q hq).hk y‖ := norm_pos_iff.mpr hz
    have hs : Real.sqrt (rζ C y)=μ*‖posPart (D.chart q hq).hk y‖ := by
      rw [←hr,Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      ring
    rw [hs]
    field_simp

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
