import B2SSupportedAscentWholeLyapunovState
import B2SOriginalAlignmentRates

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- Restriction data at a true original critical point. The chart map
itself is the old map, while the radii and scalar correction are explicit. -/
structure OriginalSurvivorLocalScale {p : W U} (hp : p ∈ Crit S) (N : Set (W U)) where
  chart : MorseNormalChart fiveModel S.f p
  same_map : chart.χ = (S.chart p hp.1 hp.2).χ
  same_index : chart.k = (S.chart p hp.1 hp.2).k
  small_image : chart.χ '' Metric.closedBall 0 chart.R ⊆ N
  factor : W U → ℝ
  smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ factor
  positive : ∀ x, 0 < factor x
  compact : HasCompactSupport (fun x => factor x - 1)
  support_in : tsupport (fun x => factor x - 1) ⊆ N
  model : ∀ y : Fin 5 → ℝ, ‖y‖ < chart.r₀ →
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) chart.χ.symm (chart.χ y)
      (factor (chart.χ y) • S.V (chart.χ y)) = ModelField.modelField chart.k chart.r₀ y

/-- Shrink one genuine original chart and build its necessary smooth positive
scalar correction on any allowed neighborhood of its center. -/
theorem exists_originalSurvivorLocalScale {p : W U} (hp : p ∈ Crit S)
    {N : Set (W U)} (hN : IsOpen N) (hpN : p ∈ N) :
    Nonempty (OriginalSurvivorLocalScale hp N) := by
  let d := S.chart p hp.1 hp.2
  let B := d.χ '' Metric.ball 0 d.R'
  let V := N ∩ B
  have hV : IsOpen V := hN.inter d.isOpen_image_ball
  have hpV : p ∈ V := ⟨hpN,d.p_mem_image_ball⟩
  have hc := d.χ.continuousAt (d.hball d.zero_mem_ball)
  have hpre := hc.preimage_mem_nhds (hV.mem_nhds (show d.χ 0 ∈ V by rwa [d.hχ0]))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hpre
  let R := min d.R (ε / 2)
  have hR : 0 < R := lt_min d.R_pos (half_pos hε)
  have hRo : R ≤ d.R := min_le_left _ _
  have hRε : R < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hRR' : R < d.R' := hRo.trans_lt d.hRR'
  let r := min (R/8) (d.r₀/2)
  have hr : 0 < r := lt_min (by positivity) (half_pos d.hr₀)
  have hrR : 4*r < R := by
    have h : r ≤ R/8 := min_le_left _ _
    linarith
  have hro : r ≤ d.r₀ := (min_le_right _ _).trans (half_lt_self d.hr₀).le
  let e : MorseNormalChart fiveModel S.f p := {
    k := d.k, hk := d.hk, hkidx := d.hkidx
    χ := d.χ, R := R, R' := d.R', r₀ := r
    hr₀ := hr, hr₀R := hrR, hRR' := hRR', hχ0 := d.hχ0
    hball := d.hball
    hsrc := fun y hy => d.hsrc y (hy.trans hRo)
    hnorm := fun y hy => d.hnorm y (hy.trans hRo)
    hχ := d.hχ, hχsymm := d.hχsymm }
  let E := d.χ '' Metric.closedBall 0 R
  have hEV : E ⊆ V := by
    rintro _ ⟨y,hy,rfl⟩
    exact he (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hRε))
  have hE : IsCompact E := (isCompact_closedBall (0 : Fin 5 → ℝ) R).image_of_continuousOn
    (d.χ.continuousOn.mono ((Metric.closedBall_subset_ball hRR').trans d.hball))
  obtain ⟨J⟩ := exists_originalFieldSplice hE hV hEV
  let q : W U → ℝ := originalModelFieldRatio r d.r₀ ∘ d.χ.symm
  let s : W U → ℝ := fun x => 1 - J.χ x + J.χ x * q x
  have hq (x : W U) : 0 < q x := originalModelFieldRatio_pos hr d.hr₀ _
  have hdiff : tsupport (fun x => s x - 1) ⊆ J.changeSupport := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    exact hx (by simp [s,hz])
  have hs : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ s := by
    intro x
    by_cases hx : x ∈ V
    · have hq' : ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ q x :=
        (originalModelFieldRatio_smooth hr d.hr₀).contMDiff.contMDiffAt.comp x
          (d.contMDiffAt_symm hx.2)
      exact (contMDiffAt_const.sub J.smooth.contMDiffAt).add (J.smooth.contMDiffAt.mul hq')
    · have hsx : x ∉ J.changeSupport := fun h => hx (J.support_in h)
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport J.χ).isOpen_compl.mem_nhds hsx] with y hy
      simp [s,image_eq_zero_of_notMem_tsupport hy]
  refine ⟨⟨e,rfl,rfl,hEV.trans inter_subset_left,s,hs,?_,
    J.compact.of_isClosed_subset (isClosed_tsupport _) hdiff,
    hdiff.trans (J.support_in.trans inter_subset_left),?_⟩⟩
  · intro x
    obtain ⟨h0,h1⟩ := J.values x
    by_cases hχ : J.χ x = 0
    · simp [s,hχ]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1)
        (mul_pos (lt_of_le_of_ne h0 (Ne.symm hχ)) (hq x))
  · intro y hy
    have hyR : ‖y‖ ≤ R := by
      change ‖y‖ < r at hy
      linarith
    have hyold : ‖y‖ < d.r₀ := hy.trans_le hro
    have hyDom : y ∈ d.χ.source := d.hball (by
      rw [Metric.mem_ball,dist_zero_right]
      exact hyR.trans_lt hRR')
    have he' : d.χ y ∈ E := mem_image_of_mem _ (by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hyR)
    have hχ := J.plateau_one (J.inner_in he')
    change mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y)
      (s (d.χ y) • S.V (d.χ y)) = ModelField.modelField d.k r y
    have hratio : s (d.χ y) = originalModelFieldRatio r d.r₀ y := by
      simp only [s,hχ,Pi.one_apply,sub_self,one_mul,zero_add,q,Function.comp_apply,d.χ.left_inv hyDom]
    rw [hratio,map_smul,S.model p hp.1 hp.2 y hyold]
    unfold originalModelFieldRatio ModelField.modelField
    rw [smul_smul,div_mul_cancel₀ _ (ModelField.theta_pos d.hr₀ y).ne']

end Poincare4D.B2S
