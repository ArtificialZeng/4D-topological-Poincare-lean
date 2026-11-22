import B2CIntrinsicChartBackgroundR3b
import B2CStripFormulaR3b

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D} {S : AdmissibleState A} {p q : W U}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {J : B2CIntrinsicPairWindowR3b S p q}

/-- A compact field with monotone height globally and unit and strict
descent on the requisite parts of the intrinsic carrier band. -/
structure B2CIntrinsicStripR3b (G : B2CIntrinsicChartBackgroundR3b J) where
  V : (x : W U) → TangentSpace fiveModel x
  smooth : ContMDiff fiveModel fiveModel.tangent ∞
    (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U)))
  compact : IsCompact (tsupport V)
  rate : ∀ x, -1 ≤ dfV fiveModel S.val.f V x ∧ dfV fiveModel S.val.f V x ≤ 0
  unit : ∀ x ∈ J.carrierBand \ normalSmallBalls G.chart, dfV fiveModel S.val.f V x = -1
  neg : ∀ x ∈ J.carrierBand, x ∉ G.crit → dfV fiveModel S.val.f V x < 0
  model : ∀ x hx y, morseNorm 5 y < (G.chart x hx).R / 2 →
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (G.chart x hx).χ.symm ((G.chart x hx).χ y)
      (V ((G.chart x hx).χ y)) = ModelField.modelField (G.chart x hx).k (G.chart x hx).r₀ y
  fixed : ∀ x ∈ J.activeProtected, V x = S.val.V x
  tangent : TangentToEnds U (toNativeField V)

/-- The same chart gluing as the native strip, applied to the intrinsic
compact regular complement on which the background was normalized. -/
theorem exists_intrinsic_stripR3b (G : B2CIntrinsicChartBackgroundR3b J) :
    Nonempty (B2CIntrinsicStripR3b G) := by
  let g := S.val.f
  have hg := S.val.smooth
  let crit := G.crit
  let chart := G.chart
  let Vr := toFiveField G.background.V
  let Kreg := J.carrierBand \ normalSmallBalls chart
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I:=nativeModel) fiveCoordinates).mpr hg
  have hVr := toFiveField_smooth G.background.V G.background.smooth
  have hVrc := toFiveField_compact G.background.V G.background.compact
  have hVrK (x:CappedCylinder (U:Set P)) (hx:x∈Kreg) : dfV fiveModel g Vr x = -1 := by
    rw [toFiveField_rate g hg]
    exact G.background.rate x hx
  have hVrb (x:CappedCylinder (U:Set P)) :
      -1≤dfV fiveModel g Vr x ∧ dfV fiveModel g Vr x≤0 := by
    rw [toFiveField_rate g hg]
    exact G.background.bounds x
  have hr₀ := G.radius
  have hdisj := G.disjoint
  set V := glued chart Vr with hVdef
  have hmodel_bounds : ∀ q x, -1 ≤ dfV fiveModel g (modelPart chart q) x ∧
      dfV fiveModel g (modelPart chart q) x ≤ 0 :=
    fun q x => (chart q.1 q.2).dfV_push_modelY_bounds hg5 x
  have hb01 : ∀ q x, 0 ≤ bumpFun chart q x ∧ bumpFun chart q x ≤ 1 := fun q x =>
    ⟨(chart q.1 q.2).pushFun_bumpY_nonneg x, (chart q.1 q.2).pushFun_bumpY_le_one x⟩
  have hneg1 : ∀ q x, bumpFun chart q x ≠ 0 →
      x ∉ (chart q.1 q.2).χ '' {y | morseNorm 5 y < (chart q.1 q.2).r₀} →
      dfV fiveModel g (modelPart chart q) x = -1 := by
    intro q x hq hx
    obtain ⟨y, hy, rfl⟩ := (chart q.1 q.2).mem_of_pushFun_bumpY_ne_zero hq
    exact (chart q.1 q.2).dfV_push_modelY_eq_neg_one hg5 hy
      (not_lt.1 fun h => hx ⟨y, h, rfl⟩)
  have hlt0 : ∀ q x, bumpFun chart q x ≠ 0 → x ∉ crit → dfV fiveModel g (modelPart chart q) x < 0 := by
    intro q x hq hx
    obtain ⟨y, hy, rfl⟩ := (chart q.1 q.2).mem_of_pushFun_bumpY_ne_zero hq
    refine (chart q.1 q.2).dfV_push_modelY_neg hg5 hy fun h0 => hx ?_
    rw [h0, (chart q.1 q.2).hχ0]
    exact q.2
  have hsum01 := fun x => sum_bumpFun_mem_Icc hdisj x
  have hb1 : ∀ q x, x ∈ (chart q.1 q.2).χ '' {y | morseNorm 5 y < (chart q.1 q.2).r₀} →
      bumpFun chart q x = 1 := by
    rintro q x ⟨y, hy, rfl⟩
    exact (chart q.1 q.2).pushFun_bumpY_chart_eq_one
      (by
        have := hr₀ q.1 q.2
        have := (chart q.1 q.2).hr₀
        simp only [Set.mem_ofPred_eq] at hy
        linarith)
  have hterm2 : ∀ x, ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x ≤ 0 :=
    fun x => Finset.sum_nonpos fun q _ => by nlinarith [hb01 q x, hmodel_bounds q x]
  have hrate : ∀ x, -1 ≤ dfV fiveModel g V x ∧ dfV fiveModel g V x ≤ 0 := by
    intro x
    rw [hVdef, dfV_glued]
    obtain ⟨hS0, hS1⟩ := hsum01 x
    have hVr' : -1 ≤ dfV fiveModel g Vr x ∧ dfV fiveModel g Vr x ≤ 0 := hVrb x
    have hterm1 : -∑ q : {q // q ∈ crit}, bumpFun chart q x ≤
        ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun q _ => by nlinarith [hb01 q x, hmodel_bounds q x]
    have := hterm2 x
    constructor <;> nlinarith
  have hunit : ∀ x ∈ J.carrierBand,
      (∀ q : {q // q ∈ crit}, x ∉ (chart q.1 q.2).χ '' {y | morseNorm 5 y < (chart q.1 q.2).r₀}) →
      dfV fiveModel g V x = -1 := by
    intro x hx hxB
    have hxK : x ∈ Kreg := ⟨hx, fun h => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact hxB q hq⟩
    have hVrx : dfV fiveModel g Vr x = -1 := hVrK x hxK
    rw [hVdef, dfV_glued, hVrx]
    have : ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x =
        ∑ q : {q // q ∈ crit}, -(bumpFun chart q x) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : bumpFun chart q x = 0
      · rw [hq]; ring
      · rw [hneg1 q x hq (hxB q)]; ring
    rw [this, Finset.sum_neg_distrib]
    ring
  have hneg : ∀ x ∈ J.carrierBand, x ∉ crit → dfV fiveModel g V x < 0 := by
    intro x hx hxc
    rw [hVdef, dfV_glued]
    obtain ⟨hS0, hS1⟩ := hsum01 x
    have hVr' : -1 ≤ dfV fiveModel g Vr x ∧ dfV fiveModel g Vr x ≤ 0 := hVrb x
    have ht2 := hterm2 x
    rcases hS1.lt_or_eq with hS | hS
    · have hxK : x ∈ Kreg := by
        refine ⟨hx, fun h => ?_⟩
        obtain ⟨q, hq⟩ := mem_iUnion.1 h
        have h1 := hb1 q x hq
        have hsum : ∑ q' : {q // q ∈ crit}, bumpFun chart q' x = 1 := by
          rw [sum_eq_single_of_unique hdisj (q₀ := q) (by rw [h1]; exact one_ne_zero) _
            fun q' hq' => hq']
          exact h1
        linarith
      have hVrx : dfV fiveModel g Vr x = -1 := hVrK x hxK
      rw [hVrx]
      nlinarith
    · have hex : ∃ q, bumpFun chart q x ≠ 0 := by
        by_contra h
        have := sum_bumpFun_eq_zero fun q => of_not_not fun hq => h ⟨q, hq⟩
        linarith
      obtain ⟨q₀, hq₀⟩ := hex
      have h1 : ∑ q : {q // q ∈ crit}, bumpFun chart q x * dfV fiveModel g (modelPart chart q) x =
          bumpFun chart q₀ x * dfV fiveModel g (modelPart chart q₀) x :=
        sum_eq_single_of_unique hdisj hq₀ _ fun q hq => by rw [hq, zero_mul]
      have h2 : ∑ q : {q // q ∈ crit}, bumpFun chart q x = bumpFun chart q₀ x :=
        sum_eq_single_of_unique hdisj hq₀ _ fun q hq => hq
      have hq₀1 : bumpFun chart q₀ x = 1 := by rw [← h2]; exact hS
      rw [h1, hS, sub_self, zero_mul, add_zero, hq₀1, one_mul]
      exact hlt0 q₀ x hq₀ hxc
  have hmodel : ∀ p hp, ∀ y, morseNorm 5 y < (chart p hp).R / 2 →
      mfderiv fiveModel 𝓘(ℝ, Fin 5 → ℝ) (chart p hp).χ.symm ((chart p hp).χ y) (V ((chart p hp).χ y)) =
        ModelField.modelField (chart p hp).k (chart p hp).r₀ y := by
    intro p hp y hy
    have hq₀1 : bumpFun chart ⟨p, hp⟩ ((chart p hp).χ y) = 1 :=
      (chart p hp).pushFun_bumpY_chart_eq_one hy.le
    have hq₀ne : bumpFun chart ⟨p, hp⟩ ((chart p hp).χ y) ≠ 0 := by
      rw [hq₀1]; exact one_ne_zero
    have hV : V ((chart p hp).χ y) = modelPart chart ⟨p, hp⟩ ((chart p hp).χ y) := by
      rw [hVdef]
      unfold glued
      rw [sum_eq_single_of_unique hdisj hq₀ne
        (fun q => bumpFun chart q ((chart p hp).χ y) • modelPart chart q ((chart p hp).χ y))
        (fun q hq => by rw [hq, zero_smul]),
        sum_eq_single_of_unique hdisj hq₀ne _ (fun q hq => hq), hq₀1, one_smul, sub_self,
        zero_smul, add_zero]
    rw [hV]
    exact (chart p hp).pullback_push_modelY (by linarith [hy, (chart p hp).R_pos])
  have hEqOutside (x : W U)
      (hx : ∀ r hr, x ∉ (chart r hr).χ '' Metric.ball 0 (chart r hr).R') :
      V x = Vr x := by
    have hz (q : {q // q ∈ crit}) : bumpFun chart q x = 0 :=
      by apply (chart q.1 q.2).pushFun_apply_of_notMem; exact hx q.1 q.2
    simp only [hVdef,glued,hz,zero_smul,Finset.sum_const_zero,sub_zero,one_smul,zero_add]
  have hFix (x : W U) (hx : x ∈ J.activeProtected) : V x = S.val.V x := by
    rw [hEqOutside x (fun r hr h => (G.in_room r hr h).1.2 hx.2)]
    change toFiveField G.background.V x = S.val.V x
    unfold toFiveField
    rw [G.fixed x hx]
    exact toFiveField_toNativeField S.val.V x
  have hTan : TangentToEnds U (toNativeField V) := by
    intro x hx
    have hb : x ∈ nativeModel.boundary (W U) := by
      rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hx
    have hVx : V x = Vr x := hEqOutside x (fun r hr h =>
      (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp (G.interior r hr x h) hb)
    have hn : toNativeField V x = G.background.V x := by
      unfold toNativeField
      rw [hVx]
      exact toNativeField_toFiveField G.background.V x
    rw [show mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
      (toNativeField V x) = mfderiv nativeModel 𝓘(ℝ,ℝ) (BoundaryCompatibleSeed.height U) x
      (G.background.V x) from congrArg _ hn]
    exact G.background.tangent_ends x hx
  exact ⟨⟨V,contMDiff_glued hVr,isCompact_tsupport_glued hVrc,hrate,
    fun x hx => hunit x hx.1 (fun r hr => hx.2 (mem_iUnion.mpr ⟨r,hr⟩)),
    hneg,hmodel,hFix,hTan⟩⟩

variable {G : B2CIntrinsicChartBackgroundR3b J}

/-- Actual complete flow of the glued intrinsic field on the original
cylinder. The geometric strip restrictions only enter the rate fields. -/
structure B2CIntrinsicFlowR3b (E : B2CIntrinsicStripR3b G) where
  flow : ℝ → W U → W U
  initial : ∀ x, flow 0 x = x
  integral : ∀ x, IsMIntegralCurve (fun t => flow t x) E.V
  add : ∀ x s t, flow t (flow s x) = flow (s+t) x
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
    (fun z : ℝ × W U => flow z.1 z.2)
  native_smooth : ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
    (fun z : ℝ × W U => flow z.1 z.2)
  ends : ∀ x t,
    (flow t x ∈ range (bottom (U:Set P)) ↔ x ∈ range (bottom (U:Set P))) ∧
    (flow t x ∈ range (top (U:Set P)) ↔ x ∈ range (top (U:Set P)))

theorem exists_intrinsic_flowR3b (E : B2CIntrinsicStripR3b G) :
    Nonempty (B2CIntrinsicFlowR3b E) := by
  have hC := toNativeField_compact E.V E.compact
  have hComplete := exists_capped_complete_solution_family U (toNativeField E.V)
    (toNativeField_smooth E.V E.smooth) E.tangent hC
  obtain ⟨Φ,hzero,hcurve,hadd,hsm,hends,_⟩ := exists_smooth_native_complete_family U
    (toNativeField E.V) hC hComplete
  exact ⟨⟨fun t x => Φ x t,hzero,
    fun x => integralCurve_five_of_native E.V (Φ x) (hcurve x),
    fun x s t => by simpa only [add_comm] using (hadd x s t).symm,
    jointFlow_smooth_five_of_native Φ hsm,hsm,fun x t => ⟨(hends x t).1,(hends x t).2.1⟩⟩⟩

end Poincare4D.B2S.StandaloneR3b
