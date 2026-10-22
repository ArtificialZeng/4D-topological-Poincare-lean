import CornerGermPoints

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCornerCollarGerms
open ActualMatchedWhitneyCollar SmoothSignedWhitneyBoundaries PrescribedLocalCornerPatch
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
open OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Genuine two-dimensional source inverse identity on a neighborhood. -/
theorem lower_zero_source_germ {eta t : ℝ} (hp : 0<eta) (hsmall : eta≤1/12)
    (ht : 0<t) (hs : t<eta/8) :
    (fun z:Plane=>sourceCornerHomeoZero.symm (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)] lowerJoinParameters false := by
  have hc : Continuous (lowerJoinParameters false) := by
    have ht' := (corner_time_smooth false).continuous
    unfold lowerJoinParameters
    exact ((ht'.comp continuous_snd).sub continuous_fst).prodMk continuous_fst
  have hsq : lowerJoinParameters false (0,t)∈openSquare (eta/16) :=
    (zero_parameters_in_square hp ht hs).1
  have hnear : ∀ᶠz:Plane in 𝓝 (0,t),lowerJoinParameters false z∈openSquare (eta/16) :=
    hc.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq)
  have hsource : ContinuousAt (fun z:Plane=>z.2) (0,t) := continuous_snd.continuousAt
  have htime : ∀ᶠz:Plane in 𝓝 (0,t),z.2<1/3 :=
    hsource.eventually (isOpen_Iio.mem_nhds (show t<(1/3:ℝ) from by linarith))
  filter_upwards [hnear,htime] with z hz hzt
  have he : lowerRibbonSource z=sourceCornerHomeoZero (lowerJoinParameters false z) := by
    rw [sourceCornerHomeoZero_eq (by linarith : eta/16≤1/8) hz]
    exact (ribbon_sources_zero z.1 z.2 hzt.le).1
  rw [he,sourceCornerHomeoZero.symm_apply_apply]

/-- Genuine two-dimensional source inverse identity on a neighborhood. -/
theorem upper_zero_source_germ {eta t : ℝ} (hp : 0<eta) (hsmall : eta≤1/12)
    (ht : 0<t) (hs : t<eta/8) :
    (fun z:Plane=>sourceCornerHomeoZero.symm (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)] upperJoinParameters false := by
  have hc : Continuous (upperJoinParameters false) := by
    have ht' := (corner_time_smooth false).continuous
    unfold upperJoinParameters
    exact continuous_fst.prodMk ((ht'.comp continuous_snd).sub continuous_fst)
  have hsq : upperJoinParameters false (0,t)∈openSquare (eta/16) :=
    (zero_parameters_in_square hp ht hs).2
  have hnear : ∀ᶠz:Plane in 𝓝 (0,t),upperJoinParameters false z∈openSquare (eta/16) :=
    hc.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq)
  have hsource : ContinuousAt (fun z:Plane=>z.2) (0,t) := continuous_snd.continuousAt
  have htime : ∀ᶠz:Plane in 𝓝 (0,t),z.2<1/3 :=
    hsource.eventually (isOpen_Iio.mem_nhds (show t<(1/3:ℝ) from by linarith))
  filter_upwards [hnear,htime] with z hz hzt
  have he : upperRibbonSource z=sourceCornerHomeoZero (upperJoinParameters false z) := by
    rw [sourceCornerHomeoZero_eq (by linarith : eta/16≤1/8) hz]
    exact (ribbon_sources_zero z.1 z.2 hzt.le).2
  rw [he,sourceCornerHomeoZero.symm_apply_apply]

/-- Genuine two-dimensional source inverse identity on a neighborhood. -/
theorem lower_one_source_germ {eta t : ℝ} (hp : 0<eta) (hsmall : eta≤1/12)
    (ht : 0<1-t) (hs : 1-t<eta/8) :
    (fun z:Plane=>sourceCornerHomeoOne.symm (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)] lowerJoinParameters true := by
  have hc : Continuous (lowerJoinParameters true) := by
    have ht' := (corner_time_smooth true).continuous
    unfold lowerJoinParameters
    exact ((ht'.comp continuous_snd).sub continuous_fst).prodMk continuous_fst
  have hsq : lowerJoinParameters true (0,t)∈openSquare (eta/16) :=
    (one_parameters_in_square hp ht hs).1
  have hnear : ∀ᶠz:Plane in 𝓝 (0,t),lowerJoinParameters true z∈openSquare (eta/16) :=
    hc.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq)
  have hsource : ContinuousAt (fun z:Plane=>z.2) (0,t) := continuous_snd.continuousAt
  have htime : ∀ᶠz:Plane in 𝓝 (0,t),2/3<z.2 :=
    hsource.eventually (isOpen_Ioi.mem_nhds (show (2/3:ℝ)<t from by linarith))
  filter_upwards [hnear,htime] with z hz hzt
  have he : lowerRibbonSource z=sourceCornerHomeoOne (lowerJoinParameters true z) := by
    rw [sourceCornerHomeoOne_eq (by linarith : eta/16≤1/8) hz]
    exact (ribbon_sources_one z.1 z.2 hzt.le).1
  rw [he,sourceCornerHomeoOne.symm_apply_apply]

/-- Genuine two-dimensional source inverse identity on a neighborhood. -/
theorem upper_one_source_germ {eta t : ℝ} (hp : 0<eta) (hsmall : eta≤1/12)
    (ht : 0<1-t) (hs : 1-t<eta/8) :
    (fun z:Plane=>sourceCornerHomeoOne.symm (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)] upperJoinParameters true := by
  have hc : Continuous (upperJoinParameters true) := by
    have ht' := (corner_time_smooth true).continuous
    unfold upperJoinParameters
    exact continuous_fst.prodMk ((ht'.comp continuous_snd).sub continuous_fst)
  have hsq : upperJoinParameters true (0,t)∈openSquare (eta/16) :=
    (one_parameters_in_square hp ht hs).2
  have hnear : ∀ᶠz:Plane in 𝓝 (0,t),upperJoinParameters true z∈openSquare (eta/16) :=
    hc.continuousAt.eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsq)
  have hsource : ContinuousAt (fun z:Plane=>z.2) (0,t) := continuous_snd.continuousAt
  have htime : ∀ᶠz:Plane in 𝓝 (0,t),2/3<z.2 :=
    hsource.eventually (isOpen_Ioi.mem_nhds (show (2/3:ℝ)<t from by linarith))
  filter_upwards [hnear,htime] with z hz hzt
  have he : upperRibbonSource z=sourceCornerHomeoOne (upperJoinParameters true z) := by
    rw [sourceCornerHomeoOne_eq (by linarith : eta/16≤1/8) hz]
    exact (ribbon_sources_one z.1 z.2 hzt.le).2
  rw [he,sourceCornerHomeoOne.symm_apply_apply]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r : ℝ} {last : Bool} {eta : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {gamma : ℝ→CellBoundary 3} {u v : E2}
  {P : IntervalBridgeRibbon O T a gamma u v} {hw : eta≤P.width}
  {K : Plane→X} {params : Plane→Plane} {f : ℝ→E2} {nu : E2}

/-- The actual full-map corner plateau is stable on a FULL source neighborhood.
The original join domain is obtained from axis_in and its genuine openness. -/
theorem actual_join_corner_germ
    (J : ActualTubeJoin last eta O T a gamma P hw K params f nu) (d : X)
    {t : ℝ} (ht : cornerTime last t∈Ioo (-eta) eta) (hs : cornerTime last t<eta/4) :
    joinExtension J d =ᶠ[𝓝 ((0,t):Plane)] (K ∘ params) := by
  have hJ : ∀ᶠz:Plane in 𝓝 (0,t),z∈joinOpen J :=
    (joinOpen J).isOpen.mem_nhds (join_axis_in J ht)
  have hc : Continuous (fun z:Plane=>cornerTime last z.2) :=
    (corner_time_smooth last).continuous.comp continuous_snd
  have hcat : ContinuousAt (fun z:Plane=>cornerTime last z.2) (0,t) := hc.continuousAt
  have htime : ∀ᶠz:Plane in 𝓝 (0,t),cornerTime last z.2<eta/4 :=
    hcat.eventually (isOpen_Iio.mem_nhds hs)
  filter_upwards [hJ,htime] with z hz hzt
  obtain ⟨q,hq,hqval⟩ := hz
  let x : J.domain := ⟨q,hq⟩
  change joinExtension J d z=K (params z)
  rw [←hqval,join_extension_apply J d x]
  exact J.corner x (by simpa only [x,hqval] using hzt.le)

end Poincare4D.ActualCornerCollarGerms
