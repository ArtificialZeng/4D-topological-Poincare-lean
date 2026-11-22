import B2CZeroOneBridgeR3b
import NativeGoodPairScale
import B2CAlignedMorseChartR3b

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Metric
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

private theorem morse_model_ball_in_nhds {p : W U}
    (d : MorseNormalChart fiveModel g p) {O : Set (W U)} (hO : O ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ d.χ '' {y | morseNorm 5 y < r} ⊆ O := by
  have hχ : ContinuousAt d.χ (0 : E5) :=
    d.χ.continuousOn.continuousAt (d.χ.open_source.mem_nhds (d.hball d.zero_mem_ball))
  have hpre : d.χ ⁻¹' O ∈ 𝓝 (0 : E5) :=
    hχ.preimage_mem_nhds (by rwa [d.hχ0])
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r,hr,?_⟩
  rintro _ ⟨y,hy,hyx⟩
  exact hyx ▸ hs (mem_ball_of_morseNorm_lt hy)

/-- The forward basin of an index-zero point gives its actual signed
limit, by the quantitative attraction estimate in its native chart. -/
theorem indexZeroBasin_limitR3b {p x : W U} (hp : p ∈ crit) (hk : (G.chart p hp).k = 0)
    (hx : x ∈ F.indexZeroBasin p hp) : Tendsto (fun t => F.flow t x) atTop (𝓝 p) := by
  rcases hx with ⟨s,hs,y,hy,hyx⟩
  rw [tendsto_def]
  intro O hO
  obtain ⟨r,hr,hsub⟩ := morse_model_ball_in_nhds (G.chart p hp) hO
  obtain ⟨T,hT,hAttr⟩ := F.index_zero_uniform_attraction hp hk
    (ModelField.morseNorm_nonneg y) hy hr
  filter_upwards [eventually_ge_atTop (s+T)] with t ht
  have h := hAttr y le_rfl (t-s) (by linarith)
  rw [hyx,F.add,add_sub_cancel] at h
  exact hsub h

/-- Either negative arm of an index-one center has that center as its
actual backward limit. Transport between arm scales happens in the same flow. -/
theorem indexOne_arm_backward_limitR3b (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {q : W U} (hq : q ∈ crit) (hk : (G.chart q hq).k = 1)
    {ε : ℝ} (hε : 0 < ε) (hRm : 2*ε < G.rm q hq^2) (i : Fin 2) :
    Tendsto (fun t => F.flow t ((G.chart q hq).χ
      (NativeBridgeArmGeometry.armPt (G.chart q hq) hk ε i))) atBot (𝓝 q) := by
  rw [tendsto_def]
  intro O hO
  obtain ⟨r,hr,hsub⟩ := morse_model_ball_in_nhds (G.chart q hq) hO
  let δ := min ε (r^2/4)
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδε : δ ≤ ε := min_le_left _ _
  let y := NativeBridgeArmGeometry.armPt (G.chart q hq) hk δ i
  have hArm := NativeBridgeArmGeometry.armPt_mem_leftModelSphere (G.chart q hq) hk hδ.le i
  have hn : morseNorm 5 y ^ 2 = 2*δ := by
    change posPart (G.chart q hq).hk y = 0 ∧ ‖negPart (G.chart q hq).hk y‖^2 = 2*δ at hArm
    rw [morseNorm_sq_eq_negPart_add_posPart (G.chart q hq).hk,hArm.1,norm_zero,hArm.2]
    ring
  have hyR : morseNorm 5 y < G.rm q hq := by
    apply lt_of_pow_lt_pow_left₀ 2 (G.rm_pos q hq).le
    rw [hn]
    linarith
  have hyr : morseNorm 5 y < r := by
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    rw [hn]
    have hδr : δ ≤ r^2/4 := min_le_right _ _
    nlinarith [sq_pos_of_pos hr]
  obtain ⟨T,hT,hMove⟩ := F.exists_native_flow_armPt_eq hg hq hk hδ hδε hRm i
  let x := (G.chart q hq).χ (NativeBridgeArmGeometry.armPt (G.chart q hq) hk ε i)
  have hBack : F.flow (-T) x = (G.chart q hq).χ y := by
    change F.flow T ((G.chart q hq).χ y) = x at hMove
    rw [← hMove,F.flow_neg_flow]
  filter_upwards [eventually_le_atBot (-T)] with t ht
  have hyv : posPart (G.chart q hq).hk y = 0 := hArm.1
  have h := F.flow_mem_of_posPart_eq_zero hq hyR hyv (t := T+t) (by linarith)
  rw [← hBack,F.add,neg_add_cancel_left] at h
  exact hsub (image_mono (fun _ hz => hz.1.trans_lt hyr) h)

/-- The selected arm is an actual connecting orbit on the original
field. Pair isolation and the uniqueness and midpoint sections in
`OneCrossing` are additional geometric claims. -/
theorem exists_zero_one_connecting_orbit_of_good_pairR3b
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {p q : W U} (hp : p ∈ crit) (hq : q ∈ crit)
    {ε : ℝ} (hε : 0 < ε) (hRm : 2*ε < G.rm q hq^2)
    (H : F.nativeGoodPairAt ε p q hp hq) :
    ∃ x : W U, Tendsto (fun t => F.flow t x) atTop (𝓝 p) ∧
      Tendsto (fun t => F.flow t x) atBot (𝓝 q) := by
  obtain ⟨hp₀,hq₁,i,hi,_⟩ := H
  exact ⟨_,indexZeroBasin_limitR3b F hp hp₀ hi,
    indexOne_arm_backward_limitR3b F hg hq hq₁ hε hRm i⟩

end Poincare4D.B2S.StandaloneR3b
