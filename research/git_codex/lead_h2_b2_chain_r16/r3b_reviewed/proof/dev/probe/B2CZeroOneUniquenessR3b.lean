import B2CZeroOneOrbitR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {g : W U → ℝ} {a b : ℝ} {crit : Finset (W U)}
  {G : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow G)

private theorem forward_limit_mem_basin {p x : W U} (hp : p ∈ crit)
    (hx : Tendsto (fun t => F.flow t x) atTop (𝓝 p)) :
    x ∈ F.indexZeroBasin p hp := by
  have hOpen := G.isOpen_modelBall p hp
  have hP : p ∈ (G.chart p hp).χ '' {y | morseNorm 5 y < G.rm p hp} :=
    image_mono (fun _ hy => hy.trans (G.r₀_lt_rm p hp)) (G.p_mem_smallBall p hp)
  obtain ⟨t,hT,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and (hx.eventually (hOpen.mem_nhds hP))).exists
  exact ⟨t,hT,ht⟩

/-- A backward limit in a normal chart forces the positive coordinates
to vanish on every sufficiently early segment of the actual flow. -/
private theorem early_axis_of_backward_limit {q x : W U} (hq : q ∈ crit)
    (hx : Tendsto (fun t => F.flow t x) atBot (𝓝 q))
    {T : ℝ} (hT : ∀ t ≤ T,
      F.flow t x ∈ (G.chart q hq).χ '' {y | morseNorm 5 y < G.rm q hq}) :
    posPart (G.chart q hq).hk ((G.chart q hq).χ.symm (F.flow T x)) = 0 := by
  let d := G.chart q hq
  let e : ℝ → ℝ := fun t => ‖posPart d.hk (d.χ.symm (F.flow t x))‖^2
  have hAnti (s : ℝ) (hs : s ≤ T) : e T ≤ e s := by
    have hStay (r : ℝ) (hr : r ∈ Icc 0 (T-s)) :
        F.flow r (F.flow s x) ∈ d.χ '' {y | morseNorm 5 y < G.rm q hq} := by
      rw [F.add]
      exact hT _ (by linarith [hr.2])
    have hODE := F.hasDerivAt_symm_flow_Icc hq hStay
    have hD := ModelField.normSq_posPart_antitoneOn d.hk d.hr₀ hODE
      (left_mem_Icc.mpr (sub_nonneg.mpr hs)) (right_mem_Icc.mpr (sub_nonneg.mpr hs))
      (sub_nonneg.mpr hs)
    change e T ≤ e s
    change ‖posPart d.hk (d.χ.symm (F.flow (T-s) (F.flow s x)))‖^2 ≤
      ‖posPart d.hk (d.χ.symm (F.flow 0 (F.flow s x)))‖^2 at hD
    rw [F.initial,F.add,add_sub_cancel] at hD
    exact hD
  have hqD : q ∈ d.χ.target := by
    exact (congrArg (fun z : W U => z ∈ d.χ.target) d.hχ0).mp
      (d.χ.map_source (d.hball d.zero_mem_ball))
  have hq0 : d.χ.symm q = 0 := by
    have h := d.χ.left_inv (d.hball d.zero_mem_ball)
    rwa [d.hχ0] at h
  have hCont : ContinuousAt d.χ.symm q :=
    d.χ.symm.continuousOn.continuousAt (d.χ.open_target.mem_nhds hqD)
  have hCoord : Tendsto (fun t => d.χ.symm (F.flow t x)) atBot (𝓝 (0 : E5)) :=
    hq0 ▸ hCont.tendsto.comp hx
  have hL : Tendsto e atBot (𝓝 0) := by
    have he := ((d.continuous_posPart.tendsto (0:E5)).comp hCoord).norm.pow 2
    have hz : posPart d.hk (0:E5) = 0 := by
      ext i
      rfl
    simpa [e,hz] using he
  have hle := ge_of_tendsto hL (eventually_atBot.mpr ⟨T,hAnti⟩)
  have hz : ‖posPart d.hk (d.χ.symm (F.flow T x))‖ = 0 := by
    change ‖posPart d.hk (d.χ.symm (F.flow T x))‖^2 ≤ 0 at hle
    nlinarith [sq_nonneg ‖posPart d.hk (d.χ.symm (F.flow T x))‖]
  exact norm_eq_zero.mp hz

/-- A genuine two-arm index-zero/index-one pair has exactly one
connecting orbit, up to time translation on the same native flow. -/
theorem zero_one_good_pair_unique_orbitR3b (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p q : W U} (hp : p ∈ crit) (hq : q ∈ crit)
    (hpq : p ≠ q) (hp₀ : (G.chart p hp).k = 0) (hq₁ : (G.chart q hq).k = 1)
    {ε : ℝ} (hε : 0 < ε) (hRm : 2*ε < G.rm q hq^2) (i : Fin 2)
    (hOut : (G.chart q hq).χ (NativeBridgeArmGeometry.armPt (G.chart q hq) hq₁ ε (i+1))
      ∉ F.indexZeroBasin p hp)
    {x : W U} (hxP : Tendsto (fun t => F.flow t x) atTop (𝓝 p))
    (hxQ : Tendsto (fun t => F.flow t x) atBot (𝓝 q)) :
    ∃ s : ℝ, x = F.flow s ((G.chart q hq).χ
      (NativeBridgeArmGeometry.armPt (G.chart q hq) hq₁ ε i)) := by
  let d := G.chart q hq
  have hxB := forward_limit_mem_basin F hp hxP
  let r := min (G.rm q hq) (Real.sqrt (2*ε))
  have hr : 0 < r := lt_min (G.rm_pos q hq) (Real.sqrt_pos.2 (by positivity))
  have hO : IsOpen (d.χ '' {y | morseNorm 5 y < r}) :=
    d.isOpen_image_of_lt ((min_le_left _ _).trans (G.rm_lt_R' q hq).le)
  have hQO : q ∈ d.χ '' {y | morseNorm 5 y < r} := d.p_mem_image_lt hr
  obtain ⟨T,hT⟩ := eventually_atBot.mp (hxQ.eventually (hO.mem_nhds hQO))
  have hT' (t : ℝ) (ht : t ≤ T) : F.flow t x ∈ d.χ '' {y | morseNorm 5 y < G.rm q hq} :=
    image_mono (fun (y:E5) hy => by
      change morseNorm 5 y < r at hy
      change morseNorm 5 y < G.rm q hq
      exact hy.trans_le (min_le_left _ _)) (hT t ht)
  have hAxis := early_axis_of_backward_limit F hq hxQ hT'
  obtain ⟨y,hy,hyx⟩ := hT T le_rfl
  change morseNorm 5 y < r at hy
  have hyRm : morseNorm 5 y < G.rm q hq := hy.trans_le (min_le_left _ _)
  have hInv : d.χ.symm (F.flow T x) = y := by
    rw [← hyx]
    exact d.χ.left_inv (d.hball (mem_ball_of_morseNorm_lt (hyRm.trans (G.rm_lt_R' q hq))))
  rw [hInv] at hAxis
  have hyn : y ≠ 0 := by
    intro he
    have hh : F.flow T x = q := hyx.symm.trans
      ((congrArg (fun w : E5 => d.χ w) he).trans d.hχ0)
    have hxq : x = q := by rw [← F.flow_neg_flow x T,hh,F.flow_crit hq]
    subst x
    have hLim : Tendsto (fun t => F.flow t q) atTop (𝓝 q) := by
      simpa only [F.flow_crit hq] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => q) atTop (𝓝 q))
    exact hpq (tendsto_nhds_unique hxP hLim)
  have hn := morseNorm_sq_eq_negPart_add_posPart d.hk y
  rw [hAxis,norm_zero,zero_pow two_ne_zero,add_zero] at hn
  let ε' := morseNorm 5 y^2/2
  have hε' : 0 < ε' := half_pos (sq_pos_of_pos (lt_of_le_of_ne (ModelField.morseNorm_nonneg y)
    (Ne.symm (fun hh => hyn ((ModelField.morseNorm_eq_zero_iff y).mp hh)))))
  have hε'ε : ε' ≤ ε := by
    have hylt : morseNorm 5 y < Real.sqrt (2*ε) := hy.trans_le (min_le_right _ _)
    have hsq := pow_lt_pow_left₀ hylt (ModelField.morseNorm_nonneg y) two_ne_zero
    rw [Real.sq_sqrt (by positivity)] at hsq
    unfold ε'
    linarith
  have hSphere : y ∈ d.leftModelSphere ε' := by
    refine ⟨hAxis,?_⟩
    unfold ε'
    linarith
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, y = NativeBridgeArmGeometry.armPt d hq₁ ε' j := by
    rcases NativeBridgeArmGeometry.eq_armPt_of_mem_leftModelSphere d hq₁ hε' hSphere with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨v,_,hv⟩ := F.exists_native_flow_armPt_eq hg hq hq₁ hε' hε'ε hRm j
  have he : F.flow (T+v) x = d.χ (NativeBridgeArmGeometry.armPt d hq₁ ε j) := by
    rw [← F.add,← hyx,hj]
    exact hv
  have hj' : j = i := by
    by_contra hne
    have he' : j = i+1 := by fin_cases j <;> fin_cases i <;> first | rfl | exact (hne rfl).elim
    apply hOut
    rw [← he',← he]
    exact (F.flow_mem_indexZeroBasin_iff hp₀ (T+v)).2 hxB
  subst j
  exact ⟨-(T+v),by rw [← he,F.flow_neg_flow]⟩

end Poincare4D.B2S.StandaloneR3b
